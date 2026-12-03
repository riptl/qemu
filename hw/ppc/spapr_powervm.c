/*
 * PowerVM IMD1 media IPL loader for pseries.
 *
 * Reads the IMD1 load-source directory and resident LIDs, initializes the
 * PowerVM firmware handoff structures (NACA, LpNa, ItVA, VPD, ItLpQueue,
 * ItDS, bootstrap stack), populates the initial VRMA and resident 4 KiB
 * HPTEs, and arms the primary vCPU at the reset entry point.
 *
 * SPDX-License-Identifier: GPL-2.0-or-later
 */
#include "qemu/osdep.h"
#include "qemu/units.h"
#include "qemu/cutils.h"
#include "qemu/error-report.h"
#include "qemu/log.h"
#include "exec/cpu-common.h"
#include "system/block-backend-io.h"
#include "system/tcg.h"
#include "hw/ppc/spapr.h"
#include "hw/ppc/spapr_cpu_core.h"
#include "hw/boards.h"
#include "target/ppc/helper_regs.h"
#include "mmu-hash64.h"

#define POWERVM_DEBUG(...) \
    do { \
        if (qemu_loglevel_mask(LOG_POWERVM)) { \
            qemu_log("POWERVM: " __VA_ARGS__); \
        } \
    } while (0)

/* PowerVM framed IMD1 media, observed POWER8 LP5 profile. Disk structures
 * and verification: PowerVM media IPL documentation.
 * This is descriptor-driven loading, not TBTB scanning or dump replay. */
#define IM_PAGE 4096u
#define IM_FRAME 4608u
#define IM_B_SIDE 0x8000u
#define IM_BOOT_KEY 0x8a908702u /* LP5 variant of the requested 8f900702 */

static G_NORETURN void im_bad(const char *why)
{
    error_report("powervm-load-source: %s", why);
    exit(1);
}

static const uint8_t *im_frame(const uint8_t *img, size_t size, uint64_t base,
                               uint32_t page, uint32_t label)
{
    uint64_t off = base + (uint64_t)page * IM_FRAME;
    if (size < IM_FRAME || off > size - IM_FRAME ||
        ldl_be_p(img + off + IM_PAGE + 12) != label + page * IM_PAGE + 0xf10) {
        im_bad("missing, truncated or mislabeled 4 KiB frame");
    }
    return img + off;
}

/* The Directory. header has a BE record count; records are 32 bytes of
 * payload. Never walk the interleaved sector trailers as directory entries. */
static const uint8_t *im_directory(const uint8_t *img, size_t size,
                                   uint32_t *count, uint32_t *label)
{
    static const uint8_t name[] = {0xc4,0x89,0x99,0x85,0x83,0xa3,0x96,0x99,0xa8,0x4b};
    const uint8_t *dir = NULL;
    size_t limit = MIN(size, 64 * MiB);

    for (size_t off = 0; off + IM_FRAME <= limit; off += IM_FRAME) {
        const uint8_t *p = img + off;
        if (!memcmp(p + 4, name, sizeof(name)) && lduw_be_p(p) == 0x8000) {
            if (dir) {
                im_bad("ambiguous Directory. in metadata search region");
            }
            dir = p;
            *count = lduw_be_p(p + 2);
            *label = ldl_be_p(p + IM_PAGE + 12) & ~0xfffu;
        }
    }
    if (!dir || !*count) {
        im_bad("no supported LID directory in first 64 MiB");
    }
    for (unsigned i = 0; i <= (*count + 1) / 128; i++) {
        im_frame(img, size, dir - img, i, *label);
    }
    unsigned end = *count + 1;
    if (ldl_be_p(dir + end / 128 * IM_FRAME + end % 128 * 32) != 0xc5d5c440) {
        im_bad("directory count does not lead to END");
    }
    return dir;
}

/* LBA/length count 512-byte logical sectors. Each 8 sectors = 1 frame.
 * The label is in a media namespace, not a guest physical address. */
static uint8_t *im_payload(BlockBackend *blk, uint64_t size, const uint8_t *dir,
                           unsigned count, uint32_t id, uint32_t *length)
{
    const uint8_t *r = NULL;
    for (unsigned i = 1; i <= count; i++) {
        const uint8_t *p = dir + i / 128 * IM_FRAME + i % 128 * 32;
        if (ldl_be_p(p) == id) {
            if (r) {
                im_bad("ambiguous LID key");
            }
            r = p;
        }
    }
    if (!r) {
        error_report("powervm-load-source: no directory entry for %08x", id);
        exit(1);
    }
    uint32_t lba = ldl_be_p(r + 4), sectors = ldl_be_p(r + 8);
    uint32_t label = ldl_be_p(r + 20);
    uint64_t base = (uint64_t)(lba / 8) * IM_FRAME;
    if (((lba | sectors) % 8) || !sectors || sectors > (64 * MiB / 512) ||
        (label % IM_PAGE) || (uint64_t)label + (uint64_t)sectors * 512 > 1ull << 32 ||
        (*length && *length != sectors * 512)) {
        im_bad("unsupported LID extent or descriptor length mismatch");
    }
    uint32_t pages = sectors / 8;
    uint64_t extent = (uint64_t)pages * IM_FRAME;
    if (base > size || extent > size - base) {
        im_bad("missing or truncated LID extent");
    }
    *length = sectors * 512;
    uint8_t *bytes = g_malloc(*length);
    /* Read bounded runs of frames from the same block node the disk uses. */
    const uint32_t batch = 256;
    g_autofree uint8_t *frames = g_malloc(MIN(batch, pages) * IM_FRAME);
    for (uint32_t i = 0; i < pages; i += batch) {
        uint32_t n = MIN(batch, pages - i);

        if (blk_pread(blk, base + (uint64_t)i * IM_FRAME,
                      n * IM_FRAME, frames, 0) < 0) {
            im_bad("cannot read LID extent");
        }
        for (uint32_t j = 0; j < n; j++) {
            memcpy(bytes + (i + j) * IM_PAGE,
                   im_frame(frames, n * IM_FRAME, 0, j, label + i * IM_PAGE),
                   IM_PAGE);
        }
    }
    POWERVM_DEBUG("media LID %08x at disk 0x%" PRIx64 " length 0x%x\n", id, base, *length);
    return bytes;
}

/* Recognize the stock LL segment descriptors in the reset LID. Validate the
 * whole sequence before consuming it. First row describes real low core;
 * other rows cover ordered physical ranges (which may have unmapped gaps). */
static unsigned im_rows(const uint8_t *p, uint32_t remaining, uint64_t loaded)
{
    uint64_t end = 0;
    for (unsigned n = 0; remaining >= 16 && n < 128; n++, remaining -= 16, p += 16) {
        uint32_t attr = ldl_be_p(p), real = ldl_be_p(p + 4);
        uint32_t ea = ldl_be_p(p + 8), len = ldl_be_p(p + 12);
        if (!attr && !real && !ea && !len) {
            return n >= 2 ? n : 0;
        }
        if ((attr & 0xffff00ff) != 0x0f000080 || !len || real < end ||
            (ea | real | len) % IM_PAGE || (n ? !(ea >> 31) : !!(ea | real)) ||
            (uint64_t)ea + len > (1ull << 32) ||
            (end = (uint64_t)real + len) > loaded) {
            return 0;
        }
    }
    return 0;
}

#include "powervm-media-hpt.h"
#include "system/ramblock.h"
#include "system/ram-quad-tags.h"
#include "spapr_powervm_vrma.h"

static void im_hpte(PowerPCCPU *cpu, uint64_t ea, uint32_t real, bool noexec)
{
    uint64_t hash = (ea >> 28) ^ ((ea >> 12) & 0xffff);
    SpaprMachineState *spapr = SPAPR_MACHINE(current_machine);
    uint64_t mask = ((1ull << spapr->htab_shift) /
                     HASH_PTEG_SIZE_64) - 1;
    if (powervm_media_page(cpu, ea)) {
        im_bad("duplicate bootstrap effective page");
    }
    /* Bounded 4K bootstrap approximation. LP5 Find/Get observed AVPN, RA
     * and M/PP=0x12. Use actual QEMU HPT slots, not a direct EA bypass. */
    for (int h = 0; h <= 1; h++) {
        uint64_t group = ((h ? ~hash : hash) & mask) * HPTES_PER_GROUP;
        const ppc_hash_pte64_t *pt = ppc_hash64_map_hptes(cpu, group, HPTES_PER_GROUP);
        int i;
        for (i = 0; i < HPTES_PER_GROUP; i++) {
            if (!(ppc_hash64_hpte0(cpu, pt, i) & HPTE64_V_VALID)) {
                break;
            }
        }
        ppc_hash64_unmap_hptes(cpu, pt, group, HPTES_PER_GROUP);
        if (i < HPTES_PER_GROUP) {
            /* LP5 Find/Get reports software bit 3 on resident boot entries. */
            uint64_t v = ((ea >> 16) & HPTE64_V_AVPN) | (noexec ? 0 : 8) | HPTE64_V_VALID;
            spapr_store_hpte(cpu, group + i, v | (h ? HPTE64_V_SECONDARY : 0) |
                             HPTE64_V_HPTE_DIRTY, real | HPTE64_R_M | 2 |
                             (noexec ? HPTE64_R_N : 0));
            powervm_media_bind(cpu, ea, real, group + i, false, 0);
            /* Charge each actual ordinary bootstrap HPTE once, just like
             * an ordinary runtime insertion. VRMA is a separate class. */
            spapr->powervm_binding.mapped_pages[real >> 28]++;
            return;
        }
    }
    im_bad("bootstrap HPT collision overflow");
}

/* Resolve a complete firmware-owned field via the media LL descriptors. */
static uint64_t im_ll_real(const uint8_t *desc, unsigned rows, uint64_t va, uint32_t size)
{
    for (unsigned i = 1; i < rows; i++) {
        const uint8_t *row = desc + 16 * i;
        uint32_t len = ldl_be_p(row + 12);
        uint64_t ea = UINT64_C(0xffffffff00000000) | ldl_be_p(row + 8);
        if (len >= size && va - ea <= len - size) {
            return ldl_be_p(row + 4) + (va - ea);
        }
    }
    im_bad("platform field outside LL segments");
    return 0;
}

/* POWERVMtVpdAreas.h: directory declares array offsets, entry size/address. */
static uint64_t im_vpd_entry(const uint8_t *desc, unsigned rows, uint64_t dir_va,
                            unsigned index, uint32_t need)
{
    uint8_t hdr[32], ptr[8], word[4];
    uint64_t base = im_ll_real(desc, rows, dir_va, sizeof(hdr));
    cpu_physical_memory_read(base, hdr, sizeof(hdr));
    uint32_t size = lduw_be_p(hdr + 4);
    uint32_t a = lduw_be_p(hdr + 0x12) + index * 8;
    uint32_t l = lduw_be_p(hdr + 0x16) + index * 4;
    if (ldl_be_p(hdr) != 0xc9a3e5c1 || index >= lduw_be_p(hdr + 8) ||
        size < sizeof(hdr) || a > size - 8 || l > size - 4) {
        im_bad("invalid ItVA directory");
    }
    base = im_ll_real(desc, rows, dir_va, size);
    cpu_physical_memory_read(base + a, ptr, 8);
    cpu_physical_memory_read(base + l, word, 4);
    if (ldl_be_p(word) < need) {
        im_bad("short ItVA area");
    }
    return ldq_be_p(ptr);
}

static uint64_t im_vpd_area(const uint8_t *desc, unsigned rows, uint64_t dir_va,
                            unsigned index, uint32_t need)
{
    return im_ll_real(desc, rows, im_vpd_entry(desc, rows, dir_va, index, need),
                      need);
}

static void im_queue_headers(SpaprMachineState *spapr, const uint8_t *desc,
                             unsigned rows, uint64_t itva)
{
    uint8_t nbuf[2], bank[8 * 128];
    uint64_t dir = im_ll_real(desc, rows, itva, 32);
    uint64_t queue_va = im_vpd_entry(desc, rows, itva, 23, 128);

    cpu_physical_memory_read(dir + 0x1a, nbuf, sizeof(nbuf));
    unsigned n = lduw_be_p(nbuf);
    if (!n || n > ARRAY_SIZE(spapr->powervm_event_stack)) {
        im_bad("invalid ItVA queue count");
    }
    /* Slot 23 gives one ItLpQueue's extent; the separate count describes
     * the contiguous bank (FW860 315fa4..316218). Firmware sets status
     * Shared at header+1 and the XISR at header+4 before the guest can
     * assign a processor and register storage. FW860 5ea7dc..5ea80c
     * defines the per-queue virtual XISR namespace (0x90000 + index).
     * Naming a source is not making it pending or installing a stack. */
    uint64_t pa = im_ll_real(desc, rows, queue_va, n * 128);
    cpu_physical_memory_read(pa, bank, n * 128);
    for (unsigned i = 0; i < n; i++) {
        uint8_t *h = bank + i * 128;
        if (h[1] || ldl_be_p(h + 4)) {
            im_bad("nonempty ItLpQueue status or XISR in reset template");
        }
        h[1] = 3;
        stl_be_p(h + 4, POWERVM_LPEVENT_XISR_BASE + i);
        cpu_physical_memory_write(pa + i * 128 + 1, h + 1, 1);
        cpu_physical_memory_write(pa + i * 128 + 4, h + 4, 4);
    }
    spapr->powervm_queue_bank = pa;
    spapr->powervm_media_queue_count = n;
}

void spapr_powervm_media_reset(SpaprMachineState *spapr)
{
    PowerPCCPU *cpu = POWERPC_CPU(first_cpu);
    CPUPPCState *env = &cpu->env;
    BlockBackend *blk = spapr->powervm_media_blk;
    uint32_t count = 0, label = 0, boot_len = 0, rows = 0, pages = 0;
    uint64_t map_va, paca_va, paca_real = UINT64_MAX, loaded = 0;
    const uint8_t *desc = NULL;
    uint64_t itds_real = UINT64_MAX, itds_va;
    if (env->spr[SPR_PVR] != 0x004b0201 || cpu->vcpu_id != 0 ||
        cpu->tags_active ||
        MACHINE(spapr)->smp.cpus != 1 || MACHINE(spapr)->smp.max_cpus != 1 ||
        MACHINE(spapr)->ram_size != 4 * GiB || !tcg_enabled() ||
        !spapr->htab || spapr->htab_shift != 26) {
        im_bad("expected POWER8E v2.1 LP5 TCG profile, no diagnostic modes");
    }
    int64_t size = blk ? blk_getlength(blk) : -1;
    if (size < IM_FRAME || size % 512) {
        im_bad("cannot determine whole-sector read-only media size");
    }
    size_t meta_size = MIN(size, 64 * MiB);
    g_autofree uint8_t *meta = g_malloc(meta_size);
    if (blk_pread(blk, 0, meta_size, meta, 0) < 0 ||
        ldl_be_p(meta) != 0xc9d4c4f1) {
        im_bad("not a readable IMD1 image");
    }
    const uint8_t *dir = im_directory(meta, meta_size, &count, &label);
    g_autofree uint8_t *boot = im_payload(blk, size, dir, count, IM_BOOT_KEY, &boot_len);
    /* NACA in this handoff ABI: +0x10 = PACA effective address, +0x20
     * points to the resident load list in the 0xffffffff80000000 window. */
    if (boot_len < 0x101e8) {
        im_bad("short reset LID");
    }
    itds_va = ldq_be_p(boot + 0x101e0);
    paca_va = ldq_be_p(boot + 0x10010);
    map_va = ldq_be_p(boot + 0x10020);
    uint64_t map = map_va - UINT64_C(0xffffffff80000000);
    if (map > boot_len - 16 || map % 16) {
        im_bad("invalid NACA load list pointer");
    }
    /* LP5 handoff profile: NACA+0x38 names LpNa. The 021 pre-guest
     * observation and stock consumers establish these 7.3 fields (not the
     * older Linux LpNaca layout). No page from the capture is loaded. */
    uint64_t lpna = ldq_be_p(boot + 0x10038) - UINT64_C(0xffffffff80000000);
    if (lpna > boot_len - 0x400 || ldl_be_p(boot + lpna) != 0xd397d581 ||
        lduw_be_p(boot + lpna + 4) != 0x400) {
        im_bad("invalid LpNa template");
    }
    boot[lpna + 0x1c] = 0xef; /* observed flags byte; individual meanings not modeled */
    /* 7.3 reserveLidRanges (fffbbd50..60) tests bit 0x40 to consume
     * the resident LID descriptors directly. LP5 021 LpNa+1d is c0.
     * POWERVMtLpNaca.h: +28 xLoadAreaAddr, +30 xLoadAreaChunks. LP5 has
     * one chunk starting at partition-real zero, in tagged form. */
    boot[lpna + 0x1d] = 0xc0;
    stq_be_p(boot + lpna + 0x28, UINT64_C(1) << 63);
    stl_be_p(boot + lpna + 0x30, 1);
    /* Observed LP5 geometry byte consumed by 82386468 when building HvLC. */
    boot[lpna + 0x40] = 8;
    stw_be_p(boot + lpna + 0x46, 5); /* partition index */
    /* Native POWER8E (PVR 0x004b0201) processor feature mask and compat fields
     * from LP5 021 LpNa (+0x68..+0x7f). Required by AiPgmChecker::CheckSrvPgm
     * so ILE service programs (e.g. QC2UTIL1) match the emulated POWER8 CPU
     * instead of failing conversion with MCH42B5. */
    stl_be_p(boot + lpna + 0x68, 0xf63fc7c0U);
    stl_be_p(boot + lpna + 0x6c, 0x80f08000U);
    stl_be_p(boot + lpna + 0x70, 0xa0000000U);
    stl_be_p(boot + lpna + 0x78, env->spr[SPR_PVR]); /* physical processor PVR */
    stw_be_p(boot + lpna + 0x7c, 5); /* processor compatibility mode (5 = POWER8) */
    boot[lpna + 0x7e] = 0x02;
    boot[lpna + 0x7f] = 0x03;
    /* PHYP 0701's LpNa initializer populates the DRC classification array
     * described by the template's count (+0xc) and offset (+0xe). Its third
     * entry describes virtual I/O: mask fff00000, type 30000000. This is a
     * platform type classification, not a device or captured address. */
    if (spapr->powervm_media_vscsi) {
        unsigned drc_count = lduw_be_p(boot + lpna + 0xc);
        unsigned offset = lduw_be_p(boot + lpna + 0xe);
        if (drc_count < 3 || offset > 0x400 - 24 ||
            ldq_be_p(boot + lpna + offset + 16) != 0) {
            im_bad("unsupported LpNa DRC classification template");
        }
        stl_be_p(boot + lpna + offset + 16, 0xfff00000U);
        stl_be_p(boot + lpna + offset + 20,
                 POWERVM_LOAD_SOURCE_DRC & 0xfff00000U);
    }
    unsigned components = 0;
    for (unsigned off = map; ; off += 16) {
        if (off > boot_len - 16 || components >= 128) {
            im_bad("unterminated NACA load list");
        }
        uint32_t id = ldl_be_p(boot + off), len = ldl_be_p(boot + off + 4);
        uint32_t flag = ldl_be_p(boot + off + 8), real = ldl_be_p(boot + off + 12);
        if (!id && !len && !flag && !real && components) {
            break;
        }
        if (!len || real != loaded || flag != 0x80000000 ||
            loaded + len > MACHINE(spapr)->ram_size) {
            im_bad("invalid or overlapping resident load list");
        }
        if (!components) {
            if (id != 0x8f900702 || len != boot_len) {
                im_bad("reset LID does not describe itself");
            }
            cpu_physical_memory_write(real, boot, len);
        } else {
            g_autofree uint8_t *bytes = im_payload(blk, size, dir, count, id | IM_B_SIDE, &len);
            cpu_physical_memory_write(real, bytes, len);
        }
        components++;
        loaded += len;
    }
    g_clear_pointer(&meta, g_free);
    for (unsigned off = 0; off <= boot_len - 16; off += 16) {
        unsigned n = im_rows(boot + off, boot_len - off, loaded);
        if (n) {
            if (desc) {
                im_bad("ambiguous LL segment list");
            }
            desc = boot + off;
            rows = n;
        }
    }
    if (!desc) {
        im_bad("missing LL segment list");
    }
    if (!spapr->powervm_media_migration_blocker ||
        MACHINE(spapr)->maxram_size != MACHINE(spapr)->ram_size) {
        im_bad("media tag metadata requires fixed, non-migrating RAM");
    }
    RAMBlock *rb = MACHINE(spapr)->ram->ram_block;
    ram_quad_tags_free(rb->quad_tags);
    rb->quad_tags = ram_quad_tags_new(MACHINE(spapr)->ram_size);
    g_clear_pointer(&cpu->powervm_media_pages, g_hash_table_destroy);
    cpu->powervm_media_pages = g_hash_table_new_full(g_int64_hash, g_int64_equal, NULL, g_free);
    g_clear_pointer(&cpu->powervm_media_released, g_hash_table_destroy);
    cpu->powervm_media_released = g_hash_table_new_full(g_int64_hash, g_int64_equal, NULL, g_free);
    /* Install the virtual-real map before LL mappings. R/C start clear;
     * real-mode references use the CPU walker, not a native snapshot. */
    bool vrma_ps = false;
    for (unsigned i = 0; i < PPC_PAGE_SIZES_MAX_SZ; ++i) {
        const PPCHash64SegmentPageSizes *sps = &cpu->hash64_opts->sps[i];
        vrma_ps |= sps->page_shift == POWERVM_VRMA_SHIFT && sps->slb_enc == SLB_VSID_16M;
    }
    if (!vrma_ps) {
        im_bad("media VRMA requires 16 MiB base pages");
    }
    uint64_t aperture = powervm_vrma_extent(spapr);
    if (!aperture || (aperture & (POWERVM_VRMA_PAGE - 1)) ||
        aperture > MACHINE(spapr)->ram_size) {
        im_bad("invalid VRMA aperture");
    }
    for (uint64_t pa = 0; pa < aperture; pa += POWERVM_VRMA_PAGE) {
        uint64_t slot = powervm_vrma_slot(spapr, pa);
        const uint8_t *pte = spapr->htab + slot * HASH_PTE_SIZE_64;
        if ((ldq_be_p(pte) & ~HPTE64_V_HPTE_DIRTY) || ldq_be_p(pte + 8)) {
            im_bad("VRMA bootstrap collision");
        }
        spapr_store_hpte(cpu, slot, powervm_vrma_v(pa) | 8 | HPTE64_V_HPTE_DIRTY,
                         pa | HPTE64_R_M | 2);
    }
    for (unsigned i = 1; i < rows; i++) {
        const uint8_t *row = desc + i * 16;
        uint32_t real = ldl_be_p(row + 4), len = ldl_be_p(row + 12);
        uint64_t ea = UINT64_C(0xffffffff00000000) | ldl_be_p(row + 8);
        for (unsigned j = 1; j < i; j++) {
            uint64_t prev = ldl_be_p(desc + j * 16 + 8);
            if ((uint32_t)ea < prev + ldl_be_p(desc + j * 16 + 12) &&
                prev < (uint64_t)(uint32_t)ea + len) {
                im_bad("overlapping LL effective ranges");
            }
        }
        if (paca_va - ea < len && !(paca_va % IM_PAGE)) {
            paca_real = real + (paca_va - ea);
        }
        if (itds_va - ea <= len - 24) {
            itds_real = real + (itds_va - ea);
        }
        for (uint32_t j = 0; j < len; j += IM_PAGE) {
            im_hpte(cpu, ea + j, real + j, false);
            pages++;
        }
    }
    if (paca_real == UINT64_MAX) {
        im_bad("PACA not present in LL segment list");
    }
    /* LpPa cache line 0 is owned by the partition manager on dispatch.
     * Follow the PACA's LpPa pointer, don't set guest rendezvous/lock flags.
     * Linux v2.6.12 PowerVM lppaca.h x0a; LP5 021: current CPU 0,
     * disk template 2. This profile dispatches a single logical CPU. */
    uint8_t link[8], lppa[16];
    cpu_physical_memory_read(paca_real, link, sizeof(link));
    uint64_t lppa_off = ldq_be_p(link) - paca_va;
    if (lppa_off > IM_PAGE - 0x400) {
        im_bad("invalid boot CPU LpPa pointer");
    }
    cpu_physical_memory_read(paca_real + lppa_off, lppa, sizeof(lppa));
    if (ldl_be_p(lppa) != 0xd397d781 || lduw_be_p(lppa + 4) != 0x400 || lppa[10] != 2) {
        im_bad("missing boot CPU LpPa template");
    }
    lppa[10] = 0;
    /* This media profile exposes one logical CPU and no secondary threads.
     * Do not inherit the native LP5 SMT8 topology when only one vCPU is
     * supplied to the guest. */
    lppa[11] = 0;
    cpu_physical_memory_write(paca_real + lppa_off + 10, &lppa[10], 2);
    /* ItDS+8/+10: stack pages/EA (824fe908). The stock reservation
     * consumer cf16c110..12c reads the real base from +4 and page count
     * from +c. Do not place a second stack in the gap before this area. */
    uint8_t itds[24];
    if (itds_real == UINT64_MAX) {
        im_bad("ItDS outside resident LL ranges");
    }
    cpu_physical_memory_read(itds_real, itds, sizeof(itds));
    uint64_t stack = ldq_be_p(itds + 16), stack_pa = ldl_be_p(itds + 4);
    uint32_t stack_pages = lduw_be_p(itds + 8);
    if (ldl_be_p(itds) != 0xc9a3c4e2 || !stack_pages || stack_pages > 256 ||
        (stack >> 60) != 0xb || stack % IM_PAGE ||
        stack_pa < loaded || stack_pa % IM_PAGE ||
        stack_pa + stack_pages * IM_PAGE > aperture) {
        im_bad("invalid bootstrap stack descriptor");
    }
    /* ItDS+100 contains the IPL parameter area (+28/+30 = size/base).
     * Reserve the actual buffer in partition RAM. */
    /* The LP5 profile supplies capacity, not a mandated address. Place
     * the buffer after the stack extent described by the loaded media. */
    const uint64_t buf_len = 20 * MiB;
    uint64_t buf_base = stack_pa + stack_pages * IM_PAGE;
    uint64_t itva = ldq_be_p(boot + 0x10008);
    spapr->powervm_boot_lppa[0] = paca_real + lppa_off;
    im_queue_headers(spapr, desc, rows, itva);
    uint64_t parms = im_vpd_area(desc, rows, itva, 6, 0x38);
    uint64_t proc_vpd = im_vpd_area(desc, rows, itva, 16, 0x68);
    /* Populate ItSysVpd (area 0) and ItExtVpdPanel (areas 2 & 3) with LP5's
     * EBCDIC machine type/model/feature and system serial ("78-0BD61") matching
     * the native 021 VPD layout so C6004504 serial verification succeeds. */
    {
        uint64_t sys_vpd = im_vpd_area(desc, rows, itva, 0, 0x20);
        uint64_t ext_vpd2 = im_vpd_area(desc, rows, itva, 2, 0x30);
        uint64_t ext_vpd3 = im_vpd_area(desc, rows, itva, 3, 0x30);
        uint8_t sv[0x20] = { 0 };
        uint8_t ev[0x30] = { 0 };
        /* Area 0: +0x00=1, +0x10="022A", +0x14="EPXD", +0x18="8284" (EBCDIC). */
        sv[0x00] = 0x01;
        static const uint8_t sv_id[12] = {
            0xf0, 0xf2, 0xf2, 0xc1, /* "022A" */
            0xc5, 0xd7, 0xe7, 0xc4, /* "EPXD" */
            0xf8, 0xf2, 0xf8, 0xf4, /* "8284" */
        };
        memcpy(sv + 0x10, sv_id, sizeof(sv_id));
        cpu_physical_memory_write(sys_vpd, sv, sizeof(sv));
        /* Areas 2 & 3: +0x01="0BD61  ", +0x0a="78", +0x24="8284", +0x28=6-byte
         * System Unique ID (must be non-zero and non-0xffff... for C6004504). */
        static const uint8_t ser[7] = {
            0xf0, 0xc2, 0xc4, 0xf6, 0xf1, 0x40, 0x40, /* "0BD61  " */
        };
        static const uint8_t pfx[2] = { 0xf7, 0xf8 }; /* "78" */
        static const uint8_t mtype[4] = { 0xf8, 0xf2, 0xf8, 0xf4 }; /* "8284" */
        static const uint8_t suid[6] = {
            0x00, 0x04, 0xac, 0x1b, 0x37, 0xd8, /* valid non-zero SUID (021) */
        };
        memcpy(ev + 0x01, ser, sizeof(ser));
        memcpy(ev + 0x0a, pfx, sizeof(pfx));
        memcpy(ev + 0x24, mtype, sizeof(mtype));
        memcpy(ev + 0x28, suid, sizeof(suid));
        cpu_physical_memory_write(ext_vpd2, ev, sizeof(ev));
        cpu_physical_memory_write(ext_vpd3, ev, sizeof(ev));
    }
    uint8_t pair[16], line[4], ipl_mode;
    /* The fixed resident-bank selection above is the B-family profile.
     * ItIplParms +0x15 bits 4..7 encode keylock (2 = Normal, 0/1 = Manual),
     * and +0x16 bits 6..7 encode A/B/C/D as 0/1/2/3: guest's HriYellowPgs
     * consumers test these values. Media provides a zeroed parameter
     * template, not the platform's IPL choice. Set B-Normal (matching 021). */
    uint8_t keylock = 0x02;
    cpu_physical_memory_write(parms + 0x15, &keylock, 1);
    cpu_physical_memory_read(parms + 0x16, &ipl_mode, 1);
    if ((ipl_mode & 3) > 1) {
        im_bad("unsupported IPL mode in media template");
    }
    ipl_mode = (ipl_mode & ~3u) | 1u;
    cpu_physical_memory_write(parms + 0x16, &ipl_mode, 1);
    cpu_physical_memory_read(parms + 0x28, pair, sizeof(pair));
    if (ldq_be_p(pair) || ldq_be_p(pair + 8) ||
        buf_base + buf_len > aperture) {
        im_bad("unsupported IPL parameter area or overlapping IPL buffer");
    }
    stq_be_p(pair, buf_len);
    stq_be_p(pair + 8, buf_base);
    cpu_physical_memory_write(parms + 0x28, pair, sizeof(pair));
    /* An unset selector means the configured read-only virtual endpoint.
     * The fallback bus/slot gets guest to the adapter; the extended selector
     * identifies the actual LUN to VioClientBus::pGetLoadSourceLun. The stock
     * virtual DASD constructor identifies its type as 4, and its table-entry
     * producer supplies the type-4 offsets and descriptor format. The unit
     * address comes from the same target/LUN constants used by the device;
     * this endpoint has no configured SCSI serial, so its serial is empty. */
    if (spapr->powervm_media_vscsi) {
        uint8_t source[3], flags, entry[0x280];
        uint64_t table = im_vpd_area(desc, rows, itva, 30, 0x30 + sizeof(entry));
        cpu_physical_memory_read(parms + 0x0c, source, sizeof(source));
        cpu_physical_memory_read(parms + 1, &flags, 1);
        cpu_physical_memory_read(table + 0x30, entry, sizeof(entry));
        if (lduw_be_p(source) == 0 && source[2] == 0 && !(flags & 0x20) &&
            buffer_is_zero(entry, sizeof(entry))) {
            stw_be_p(source, 0xff);
            source[2] = POWERVM_LOAD_SOURCE_SLOT;
            entry[0] = 4; /* stock IoHwDevCtorVirtual source type */
            stl_be_p(entry + 2, POWERVM_LOAD_SOURCE_DRC);
            stl_be_p(entry + 6, POWERVM_LOAD_SOURCE_DRC);
            stw_be_p(entry + 0xa, 0xe);
            stl_be_p(entry + 0x12, (POWERVM_LOAD_SOURCE_TARGET << 16) |
                                      POWERVM_LOAD_SOURCE_LUN);
            stw_be_p(entry + 0x16, 0x60);
            stw_be_p(entry + 0x1a, 0xe);
            cpu_physical_memory_write(table + 0x30, entry, sizeof(entry));
            flags |= 0x20;
            cpu_physical_memory_write(parms + 1, &flags, 1);
            cpu_physical_memory_write(parms + 0x0c, source, sizeof(source));
        }
    }
    /* guest publishes processor VPD +0x40 (PVR) and +0x5c/+0x64 (I/D cache
     * line sizes) to NACA. Use the realized CPU PVR and cache strides. */
    stl_be_p(line, env->spr[SPR_PVR]);
    cpu_physical_memory_write(proc_vpd + 0x40, line, sizeof(line));
    stl_be_p(line, env->icache_line_size);
    cpu_physical_memory_write(proc_vpd + 0x5c, line, sizeof(line));
    stl_be_p(line, env->dcache_line_size);
    cpu_physical_memory_write(proc_vpd + 0x64, line, sizeof(line));
    for (unsigned j = 0; j < stack_pages; j++) {
        im_hpte(cpu, stack + j * IM_PAGE, stack_pa + j * IM_PAGE, true);
    }
    POWERVM_DEBUG("media bootstrap stack 0x%" PRIx64 " => 0x%" PRIx64 " (%u NX pages)\n",
               stack, stack_pa, stack_pages);
    cpu->powervm_media_segments = true;
    spapr_cpu_set_entry_state(cpu, 0x100, 0, 0, 0);
    /* LP primary dispatch: 3121ec/f0 -> 311a08 (mode zero), then
     * 311ad0..af8 enlists the primary VP and enables its thread. */
    spapr->powervm_media_active_vps = UINT64_C(1) << (63 - cpu->vcpu_id);
    uint64_t lpcr = env->spr[SPR_LPCR] & ~(LPCR_ISL | LPCR_VRMASD);
    ppc_store_lpcr(cpu, lpcr | LPCR_VPM0 |
                   ((SLB_VSID_16M >> SLB_VSID_LP_SHIFT) << LPCR_VRMASD_SHIFT));
    memset(env->gpr, 0, sizeof(env->gpr));
    env->spr[SPR_SPRG0] = (1ull << 63) | paca_real;
    env->spr[SPR_SPRG3] = paca_va;
    env->spr[SPR_PIR] = 0x30;
    env->spr[SPR_SRR0] = 0x100;
    env->msr_mask |= (1ull << MSR_TAG) | (1ull << MSR_AS_US);
    env->spr[SPR_SRR1] = (1ull << MSR_SF) | (1ull << MSR_TAG) | (1ull << MSR_ME);
    ppc_store_msr(env, env->spr[SPR_SRR1]);
    POWERVM_DEBUG("media reset: %u LIDs, 0x%" PRIx64 " guest bytes, %u LL rows, %u HPTEs; "
               "PC=0x100 PACA=0x%" PRIx64 ":0x%" PRIx64 "\n",
               components, loaded, rows, pages, paca_va, paca_real);
}
