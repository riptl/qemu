/*
 * PowerPC AS ("tags active", MSR[TA]) extensions used by PowerVM.
 *
 * Semantics were measured on POWER9 DD2.2 hardware (KVM guest in POWER8
 * compatibility mode); see model/ppcas.py for the executable reference and
 * litmus/ for the tests this file is checked against.
 *
 * SPDX-License-Identifier: GPL-2.0-or-later
 */

#include "qemu/osdep.h"
#include "cpu.h"
#include "exec/target_page.h"
#include "exec/cpu-common.h"
#include "system/memory.h"
#include "exec/helper-proto.h"
#include "accel/tcg/cpu-ldst.h"
#include "accel/tcg/probe.h"
#include "qemu/bitops.h"
#include "qemu/thread.h"
#include "internal.h"
#ifndef CONFIG_USER_ONLY
#include "hw/boards.h"
#include "exec/cputlb.h"
#include "system/ram_addr.h"
#include "system/ram-quad-tags.h"
#endif

/* XER fields that exist only in tags-active mode (as masks) */
#define AS_XER_DC_SHIFT 32
#define AS_XER_DC       (0xffffULL << AS_XER_DC_SHIFT)
#define AS_XER_SEGC     (1ULL << 28)
#define AS_XER_CMP      (0xfULL << 24)
#define AS_XER_DCANY    (1ULL << 23)
#define AS_XER_PTM      (1ULL << 22)
#define AS_XER_PTX      (1ULL << 21)
#define AS_XER_TAG      (1ULL << 20)

/*
 * Memory tags: one bit per 16 bytes of guest RAM, indexed by ram_addr so
 * that every mapping of a page sees the same tags.  A per-page summary bit
 * keeps the common "store to an untagged page" path short.
 */
static unsigned long *as_tag_bits;
static unsigned long *as_tag_page;
static uint64_t as_tag_quads;           /* number of quadwords covered */
static uint64_t as_tag_count;           /* tags ever set (0 = fast path) */
static QemuMutex as_tag_lock;

static void __attribute__((constructor)) as_tag_init(void)
{
    qemu_mutex_init(&as_tag_lock);
}

static bool as_tag_alloc(ram_addr_t addr)
{
    if (likely(as_tag_bits) && (addr >> 4) < as_tag_quads) {
        return true;
    }
    qemu_mutex_lock(&as_tag_lock);
    if (!as_tag_bits) {
        /* cover every RAM block that exists now, rounded up to 1 GiB */
        uint64_t top = ROUND_UP((uint64_t)addr + (16ULL << 30), 1ULL << 30);
        as_tag_bits = bitmap_new(top >> 4);
        as_tag_page = bitmap_new(top >> TARGET_PAGE_BITS);
        as_tag_quads = top >> 4;
    }
    qemu_mutex_unlock(&as_tag_lock);
    return (addr >> 4) < as_tag_quads;
}

/* Guest EA -> ram_addr for an access wholly inside one page. */
static bool as_ram_addr(CPUPPCState *env, target_ulong ea, int size,
                        MMUAccessType type, uintptr_t ra, ram_addr_t *out)
{
    void *host = probe_access(env, ea, size, type,
                              ppc_env_mmu_index(env, false), ra);
    if (!host) {
        return false;
    }
    *out = qemu_ram_addr_from_host(host);
    return *out != RAM_ADDR_INVALID;
}

static bool as_tag_get(CPUPPCState *env, target_ulong ea, uintptr_t ra)
{
    ram_addr_t addr;

#ifndef CONFIG_USER_ONLY
    if (env_archcpu(env)->powervm_media_segments &&
        current_machine && current_machine->ram &&
        current_machine->ram->ram_block &&
        current_machine->ram->ram_block->quad_tags) {
        RamQuadTags *tags = current_machine->ram->ram_block->quad_tags;
        CPUTLBEntryFull *full;
        void *host;
        probe_access_full(env, ea, 16, MMU_DATA_LOAD,
                          ppc_env_mmu_index(env, false), false,
                          &host, &full, ra);
        hwaddr pa = full->phys_addr | (ea & ~TARGET_PAGE_MASK);
        return pa < current_machine->ram_size && ram_quad_tags_get(tags, pa);
    }
#endif
    if (!as_tag_count ||
        !as_ram_addr(env, ea, 16, MMU_DATA_LOAD, ra, &addr) ||
        (addr >> 4) >= as_tag_quads) {
        return false;
    }
    return test_bit(addr >> 4, as_tag_bits);
}

static void as_tag_set(CPUPPCState *env, target_ulong ea, uintptr_t ra)
{
    ram_addr_t addr;

    if (!as_ram_addr(env, ea, 16, MMU_DATA_STORE, ra, &addr) ||
        !as_tag_alloc(addr)) {
        return;
    }
    set_bit_atomic(addr >> 4, as_tag_bits);
    set_bit_atomic(addr >> TARGET_PAGE_BITS, as_tag_page);
    qatomic_inc(&as_tag_count);
}

/* Every store clears the tag of each quadword it touches. */
static void as_tag_clear(CPUPPCState *env, target_ulong ea, uint64_t size,
                         uintptr_t ra)
{
    if (likely(!as_tag_count) || !size) {
        return;
    }
    while (size) {
        uint64_t n = MIN(size, -(ea | TARGET_PAGE_MASK));
        ram_addr_t addr;

        if (as_ram_addr(env, ea, n, MMU_DATA_STORE, ra, &addr) &&
            (addr >> 4) < as_tag_quads &&
            test_bit(addr >> TARGET_PAGE_BITS, as_tag_page)) {
            ram_addr_t q, last = (addr + n - 1) >> 4;

            for (q = addr >> 4; q <= last; q++) {
                clear_bit_atomic(q, as_tag_bits);
            }
        }
        ea += n;
        size -= n;
    }
}

/*
 * Called before an ordinary store executes in tags-active mode.
 * size == -1: dcbz (one data cache block, ea is rounded down).
 */
void helper_as_store_clear(CPUPPCState *env, target_ulong ea, target_ulong sz)
{
    if (likely(!as_tag_count)) {
        return;
    }
    if ((target_long)sz < 0) {
        sz = env->dcache_line_size;
        ea &= ~(sz - 1);
    }
    as_tag_clear(env, ea, sz, GETPC());
}

/* Bits addc/subfc/addic/subfic/addg6s leave in XER; pure function. */
target_ulong helper_as_carry(target_ulong ra, target_ulong b, uint32_t kind)
{
    bool sub = kind & 1, dc = kind & 2, segc = kind & 4;
    uint64_t x1 = sub ? ~ra : ra, cin = sub;
    uint64_t r = 0;

    if (dc) {
        uint64_t d = 0;
        int i;

        for (i = 0; i < 16; i++) {
            int sh = 4 * (i + 1);
            uint64_t c;

            if (sh == 64) {
                c = ((unsigned __int128)x1 + b + cin) >> 64;
            } else {
                uint64_t m = (1ULL << sh) - 1;
                c = ((x1 & m) + (b & m) + cin) >> sh;
            }
            d |= (c & 1) << i;
        }
        r |= d << AS_XER_DC_SHIFT;
        if (d) {
            r |= AS_XER_DCANY;
        }
    }
    if (segc) {
        int k = (ra >> 48) ? 24 : 48;
        uint64_t m = (1ULL << k) - 1;

        if (((x1 & m) + (b & m) + cin) >> k) {
            r |= AS_XER_SEGC;
        }
    }
    return r;
}

void helper_as_txer(CPUPPCState *env, target_ulong bit, uint32_t want)
{
    if ((bit & 1) == want) {
        raise_exception_err_ra(env, POWERPC_EXCP_PROGRAM, POWERPC_EXCP_TRAP,
                               GETPC());
    }
}

static void as_set_cmp(CPUPPCState *env, int bf, bool lt, bool gt, bool eq,
                       bool uo, bool so)
{
    uint32_t f = (lt << 3) | (gt << 2) | (eq << 1) | (uo ? 1 : so);

    env->crf[bf] = f;
    env->xer = (env->xer & ~AS_XER_CMP) | ((uint64_t)(f & 0xe) << 24) |
               ((uint64_t)uo << 24);
}

static inline uint64_t as_seg(uint64_t v)
{
    return (v >> 48) ? v >> 24 : 0;
}

static bool as_ptr_type_match(uint8_t b0, int mask)
{
    return !(b0 & 0x20) && ((mask >> (3 - (b0 >> 6))) & 1);
}

static G_NORETURN void as_align(CPUPPCState *env, target_ulong ea,
                                uint32_t insn, uintptr_t ra)
{
    /* a translation fault on the address takes priority over alignment */
    probe_access(env, ea, 1, (insn >> 26) == 62 ? MMU_DATA_STORE : MMU_DATA_LOAD,
                 ppc_env_mmu_index(env, false), ra);
    env->spr[SPR_DAR] = ea;
    raise_exception_err_ra(env, POWERPC_EXCP_ALIGN, insn & 0x03FF0000, ra);
}

/*
 * With data translation on, an access through a base register (RA field
 * nonzero) must stay in the 16 MiB segment the base register points into,
 * unless both the base and the address have zero top 16 bits; and an access
 * at an address with nonzero top 16 bits must not straddle a segment
 * boundary.  Otherwise: data storage interrupt, DSISR = 1 (| 0x02000000 for
 * stores), DAR = the address.
 */
static void as_segchk(CPUPPCState *env, target_ulong ea, target_ulong base,
                      bool has_base, uint64_t size, bool store, uintptr_t ra)
{
    target_ulong dar;

    if (!FIELD_EX64(env->msr, MSR, DR)) {
        return;
    }
    if (has_base && ((base ^ ea) >> 24) && ((base >> 48) || (ea >> 48))) {
        dar = ea;
    } else if (size && (ea >> 48) && ((ea ^ (ea + size - 1)) >> 24)) {
        dar = (ea + size - 1) & ~0xffffffULL;
    } else {
        return;
    }
    env->spr[SPR_DAR] = dar;
    env->spr[SPR_DSISR] = 1 | (store ? 0x02000000 : 0);
    raise_exception_err_ra(env, POWERPC_EXCP_DSI, 0, ra);
}

void helper_as_segchk(CPUPPCState *env, target_ulong ea, target_ulong base,
                      target_ulong has_base, target_ulong sz, uint32_t store)
{
    if ((target_long)sz < 0) {
        sz = env->dcache_line_size;
        ea &= ~(sz - 1);
    }
    as_segchk(env, ea, base, has_base, sz, store, GETPC());
}

/* Probe a whole multi-page store before any byte is written. */
static void as_probe_store(CPUPPCState *env, target_ulong ea, uint64_t size,
                           uintptr_t ra)
{
    int mmu_idx = ppc_env_mmu_index(env, false);

    while (size) {
        uint64_t n = MIN(size, -(ea | TARGET_PAGE_MASK));

        probe_write(env, ea, n, mmu_idx, ra);
        ea += n;
        size -= n;
    }
}

/* The PowerPC AS instructions that are not open-coded in the translator. */
void helper_as_insn(CPUPPCState *env, uint32_t insn)
{
    uintptr_t ra_ = GETPC();
    int op = insn >> 26, rt = (insn >> 21) & 31, ra = (insn >> 16) & 31;
    int rb = (insn >> 11) & 31, xo = (insn >> 1) & 0x3ff;
    target_ulong *g = env->gpr;
    target_ulong base = ra ? g[ra] : 0, ea;
    int i, r, n;

    if (op == 31) {
        switch (xo) {
        case 544:                               /* mcrxrt BF */
            env->crf[rt >> 2] = (env->xer >> 20) & 7;
            return;
        case 61: {                              /* dsixes RA */
            uint64_t dc = (env->xer >> AS_XER_DC_SHIFT) & 0xffff, v = 0;

            for (i = 0; i < 16; i++) {
                if (!((dc >> i) & 1)) {
                    v |= 6ULL << (4 * i);
                }
            }
            g[ra] = v;
            return;
        }
        case 93: {                              /* xsign RA,RS */
            int nib = g[rt] & 15;
            bool neg = nib == 0xb || nib == 0xd;

            g[ra] = g[rt] & ~15ULL;
            env->ca = env->ca32 = 0;
            as_set_cmp(env, 0, neg, !neg, false, false, env->so);
            return;
        }
        case 64: {                              /* cmpla BF,RA,RB */
            uint64_t a = g[ra], b = g[rb];

            if (as_seg(a) != as_seg(b) || !(a >> 48) != !(b >> 48)) {
                as_set_cmp(env, rt >> 2, false, false, false, true, false);
            } else {
                as_set_cmp(env, rt >> 2, a < b, a > b, a == b, false, false);
            }
            return;
        }
        case 565:                               /* lsdx RT,RA,RB */
        case 629:                               /* lsdi RT,RA,NB */
            if (xo == 565) {
                n = env->xer & 0x7f;
                ea = base + g[rb];
            } else {
                n = rb ? rb : 32;
                ea = base;
            }
            as_segchk(env, ea, base, ra != 0, n, false, ra_);
            for (i = 0, r = rt; i < n; i += 8, r = (r + 1) & 31) {
                uint64_t v = 0;
                int k;

                /* the load stops at a register that forms the address */
                if ((r == ra && ra) || (xo == 565 && r == rb)) {
                    break;
                }
                for (k = 0; k < 8 && i + k < n; k++) {
                    v |= (uint64_t)cpu_ldub_data_ra(env, ea + i + k, ra_)
                         << (56 - 8 * k);
                }
                g[r] = v;
            }
            return;
        case 693:                               /* stsdx RS,RA,RB */
        case 757:                               /* stsdi RS,RA,NB */
            if (xo == 693) {
                n = env->xer & 0x7f;
                ea = base + g[rb];
            } else {
                n = rb ? rb : 32;
                ea = base;
            }
            if (!n) {
                return;
            }
            as_segchk(env, ea, base, ra != 0, n, true, ra_);
            as_probe_store(env, ea, n, ra_);
            as_tag_clear(env, ea, n, ra_);
            for (i = 0, r = rt; i < n; i++) {
                cpu_stb_data_ra(env, ea + i, g[r] >> (56 - 8 * (i & 7)), ra_);
                if ((i & 7) == 7) {
                    r = (r + 1) & 31;
                }
            }
            return;
        }
        g_assert_not_reached();
    }

    switch (op) {
    case 58:                                    /* lmd RT,DS(RA) */
        ea = base + (int16_t)(insn & 0xfffc);
        as_segchk(env, ea, base, ra != 0, 8 * (32 - rt), false, ra_);
        for (r = rt; r < 32; r++, ea += 8) {
            if (r == ra && ra) {
                break;
            }
            g[r] = cpu_ldq_be_data_ra(env, ea, ra_);
        }
        return;
    case 62:
        if ((insn & 3) == 3) {                  /* stmd RS,DS(RA) */
            ea = base + (int16_t)(insn & 0xfffc);
            n = 8 * (32 - rt);
            as_segchk(env, ea, base, ra != 0, n, true, ra_);
            as_probe_store(env, ea, n, ra_);
            as_tag_clear(env, ea, n, ra_);
            for (r = rt; r < 32; r++, ea += 8) {
                cpu_stq_be_data_ra(env, ea, g[r], ra_);
            }
        } else {                                /* stq RS,DS(RA) */
            ea = base + (int16_t)(insn & 0xfffc);
            as_segchk(env, ea, base, ra != 0, 16, true, ra_);
            if (ea & 15) {
                as_align(env, ea, insn, ra_);
            }
            as_probe_store(env, ea, 16, ra_);
            as_tag_clear(env, ea, 16, ra_);
            cpu_stq_be_data_ra(env, ea, g[rt & ~1], ra_);
            cpu_stq_be_data_ra(env, ea + 8, g[rt | 1], ra_);
            if (env->xer & AS_XER_TAG) {
                as_tag_set(env, ea, ra_);
            }
        }
        return;
    case 56: {                                  /* lq RT,DQ(RA),PT */
        uint64_t hi, lo;
        int pt = insn & 15;

        ea = base + (int16_t)(insn & 0xfff0);
        as_segchk(env, ea, base, ra != 0, 16, false, ra_);
        if (ea & 15) {
            as_align(env, ea, insn, ra_);
        }
        hi = cpu_ldq_be_data_ra(env, ea, ra_);
        lo = cpu_ldq_be_data_ra(env, ea + 8, ra_);
        env->xer &= ~(AS_XER_PTM | AS_XER_PTX | AS_XER_TAG);
        if (as_tag_get(env, ea, ra_)) {
            uint8_t b0 = hi >> 56;

            env->xer |= AS_XER_TAG;
            if (as_ptr_type_match(b0, pt)) {
                env->xer |= AS_XER_PTM;
            }
            if (b0 == (0xa0 | pt)) {
                env->xer |= AS_XER_PTX;
            }
        }
        g[rt] = hi;
        g[rt + 1] = lo;
        return;
    }
    case 57: {                                  /* ltptr RT,DQ(RA),EPT */
        static const uint8_t mask[4] = { 2, 4, 6, 8 };
        uint64_t hi, lo;

        ea = base + (int16_t)(insn & 0xfff0);
        as_segchk(env, ea, base, ra != 0, 16, false, ra_);
        if (ea & 15) {
            as_align(env, ea, insn, ra_);
        }
        hi = cpu_ldq_be_data_ra(env, ea, ra_);
        lo = cpu_ldq_be_data_ra(env, ea + 8, ra_);
        bool tagged = as_tag_get(env, ea, ra_);
        bool matched = as_ptr_type_match(hi >> 56, mask[(insn >> 2) & 3]);
        g[rt] = (tagged && matched) ? lo : 0;
        return;
    }
    }
    g_assert_not_reached();
}
