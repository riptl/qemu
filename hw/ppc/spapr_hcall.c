#include "qemu/osdep.h"
#include "qemu/cutils.h"
#include "qapi/error.h"
#include "qapi/qapi-events-machine.h"
#include "system/hw_accel.h"
#include "system/runstate.h"
#include "system/ramblock.h"
#include "system/ram-quad-tags.h"
#include "system/tcg.h"
#include "qemu/log.h"
#include "qemu/main-loop.h"
#include "qemu/module.h"
#include "qemu/error-report.h"
#include "exec/tb-flush.h"
#include "exec/cputlb.h"
#include "exec/page-protection.h"
#include "exec/target_page.h"
#include "helper_regs.h"
#include "hw/ppc/ppc.h"
#include "hw/ppc/spapr.h"
#include "hw/ppc/spapr_cpu_core.h"
#include "hw/ppc/spapr_nested.h"
#include "hw/ppc/spapr_vio.h"
#include "mmu-hash64.h"
#include "powervm-media-hpt.h"
#include "spapr_powervm_vrma.h"
#include "cpu-models.h"
#include "trace.h"
#include "kvm_ppc.h"
#include "hw/ppc/fdt.h"
#include "hw/ppc/spapr_ovec.h"
#include "hw/ppc/spapr_numa.h"
#include "mmu-book3s-v3.h"
#include "hw/mem/memory-device.h"

#define POWERVM_RPN_MASK UINT64_C(0x01fffffffffff000)
#define POWERVM_RC_BITS (HPTE64_R_R | HPTE64_R_C)

static uint64_t powervm_avpn4k(uint64_t ea)
{
    return (ea >> 16) & ~UINT64_C(0x7f);
}

static bool powervm_ordinary_extent(SpaprMachineState *s)
{
    MachineState *m = MACHINE(s);
    hwaddr len = m->ram_size;
    MemoryRegionSection sec = memory_region_find(address_space_memory.root, 0, len);
    bool ok = sec.mr && sec.mr == m->ram && !sec.readonly && !sec.nonvolatile &&
              int128_eq(sec.size, int128_make64(len)) &&
              !sec.offset_within_region && !sec.offset_within_address_space &&
              qemu_ram_get_used_length(m->ram->ram_block) == len &&
              qemu_ram_get_max_length(m->ram->ram_block) == len &&
              !qemu_ram_is_shared(m->ram->ram_block) &&
              !memory_region_has_ram_discard_manager(m->ram);
    if (sec.mr) {
        memory_region_unref(sec.mr);
    }
    return ok;
}

/* Base+3e, 3af984 -> partition vtable+e8. Only reaffirm the active
 * primary on the fixed, non-nested media machine. 31153c and the
 * already-assigned manager path do not enlist an existing member twice.
 * 384630 still enables/rechecks the thread. This backend has one assigned
 * TCG vCPU and its XICS presenter, not a PHYP scheduler or another LP.
 * Do not model moving work, disabling a VP, or enrolling a new member. */
static ICPState *powervm_media_idle_member(SpaprMachineState *s, PowerPCCPU *cpu)
{
    SpaprCpuState *sc = spapr_cpu_state(cpu);
    ICPState *icp = sc->icp;
    ICSState *ics = s->ics;
    CPUState *cs = CPU(cpu);

    if (MACHINE(s)->smp.cpus != 1 || MACHINE(s)->smp.max_cpus != 1 ||
        cpu->vcpu_id != 0 || s->powervm_media_active_vps != (UINT64_C(1) << 63) ||
        !s->powervm_boot_lppa[0] || cs != first_cpu || cs->halted ||
        cpu->env.quiesced || !cpu->powervm_media_segments || sc->in_nested ||
        sc->prod || (cpu->env.pending_interrupts & PPC_INTERRUPT_EXT) ||
        !ics || !ics->irqs || !icp || icp->cs != cs || icp->xirr_owner ||
        (icp->xirr & 0xffffff) || icp->pending_priority != 0xff ||
        icp->mfrr != 0xff || s->powervm_event_stack[0].cursor) {
        return NULL;
    }
    for (unsigned i = 0; i < ics->nr_irqs; i++) {
        if (ics->irqs[i].status) {
            return NULL; /* pending work/redistribution not measured */
        }
    }
    return icp;
}

/* Reconstruct the 64-bit VPN (up to 48-bit VSID || 16-bit page index) for an
 * ordinary 4K / 256 MiB-segment HPTE. The 256 MiB/4K hash encodes the eleven
 * omitted VPN bits in the PTEG. For 36-bit identity VSIDs (vpn >> 52 == 0),
 * vpn == ea >> 12. */
static uint64_t powervm_media_vpn4k(uint64_t slot, uint64_t v)
{
    uint64_t vsid = (v & HPTE64_V_AVPN) >> 12;
    uint64_t api = (v >> 7) & 0x1f;
    uint64_t hash = (v & HPTE64_V_SECONDARY) ? ~(slot >> 3) : (slot >> 3);
    uint64_t pidx = (api << 11) | ((hash ^ vsid) & 0x7ff);
    return (vsid << 16) | pidx;
}

static void powervm_hpt_tlb_flush_vpn(PowerPCCPU *cpu, uint64_t vpn)
{
    uint64_t vsid = vpn >> 16;
    uint64_t page_off = (vpn & 0xffff) << 12;
    if (!(vpn >> 52)) {
        tlb_flush_page(CPU(cpu), vpn << 12);
    }
    for (int i = 0; i < cpu->hash64_opts->slb_size; i++) {
        const ppc_slb_t *slb = &cpu->env.slb[i];
        if ((slb->esid & SLB_ESID_V) && !(slb->vsid & SLB_VSID_B) &&
            ((slb->vsid & SLB_VSID_VSID) >> SLB_VSID_SHIFT) == vsid) {
            uint64_t slb_ea = (slb->esid & SEGMENT_MASK_256M) | page_off;
            if ((vpn >> 52) || slb_ea != (vpn << 12)) {
                tlb_flush_page(CPU(cpu), slb_ea);
            }
        }
    }
}

typedef struct PowerVMReleasedLane {
    uint64_t slot, v, r;
} PowerVMReleasedLane;

static bool powervm_media_free_lane(PowerPCCPU *cpu, uint64_t slot, uint64_t v, uint64_t r)
{
    PowerVMReleasedLane *p = g_hash_table_lookup(cpu->powervm_media_released, &slot);
    return !(v & HPTE64_V_VALID) && (p ? p->v == v && p->r == r : !v && !r);
}

/* FW860 445170(key, lp_index): 0xa... is special ONLY for lp_index == 0 (LP0).
 * For client partitions (lp_index != 0, e.g. LP5=5), 0xa... is ordinary virtual
 * memory and only the 0x1ffffe000000 special-AVPN subranges (4451a4..445214)
 * are non-ordinary. */
static bool powervm_media_ordinary_av(uint64_t v)
{
    uint64_t key = (v & HPTE64_V_AVPN) >> HPTE64_V_AVPN_SHIFT;
    if ((key & UINT64_C(0x1ffffe000000)) != UINT64_C(0x1ffffe000000)) {
        return true;
    }
    uint32_t low = (uint32_t)key & 0x0001ffe0U;
    if (low != 0x0001ffe0U) {
        return true;
    }
    uint32_t hi = (uint32_t)key & 0x01fe0000U;
    return !((hi >= 0x01a20000U && hi <= 0x01be0000U) ||
             (hi >= 0x01c20000U && hi <= 0x01de0000U) ||
             (hi >= 0x01e00000U && hi <= 0x01fc0000U));
}

/* Ownership of a QEMU partition-real page, NOT PowerVM logical-map translation.
 * A size-only test would accept holes, aliases and readonly overlays. */
static bool powervm_fixed_ram_page(SpaprMachineState *spapr, hwaddr pa)
{
    MachineState *ms = MACHINE(spapr);
    MemoryRegionSection s;
    bool ok;

    if (!spapr->powervm_load_source ||
        !ms->ram || (pa & 4095) ||
        ms->ram_size < 4096 || pa > ms->ram_size - 4096) {
        return false;
    }
    s = memory_region_find(address_space_memory.root, pa, 4096);
    ok = s.mr == ms->ram && !s.readonly && !s.nonvolatile &&
         int128_eq(s.size, int128_make64(4096)) &&
         s.offset_within_address_space == pa && s.offset_within_region == pa &&
         memory_region_is_ram(s.mr) && !memory_region_is_ram_device(s.mr);
    if (s.mr) {
        memory_region_unref(s.mr);
    }
    return ok;
}

/* FW860 Base+09 copy-in (3ad5bc) reads 0x48 bytes regardless of r5.
 * Export the raw first submission for management, not a synthetic panel
 * projection, service-processor ACK, or guest termination. */
static void powervm_media_report_src(SpaprMachineState *s, target_ulong address)
{
    uint8_t record[0x48];
    char hex[sizeof(record) * 2 + 1];
    static const char digits[] = "0123456789abcdef";
    hwaddr pa = address ^ BIT_ULL(63);
    const hwaddr page_mask = ~UINT64_C(4095);

    if (s->powervm_media_src_reported || !(address & BIT_ULL(63)) ||
        !powervm_fixed_ram_page(s, pa & page_mask) ||
        !powervm_fixed_ram_page(s, (pa + sizeof(record) - 1) & page_mask) ||
        address_space_read(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                           record, sizeof(record)) != MEMTX_OK) {
        return;
    }
    for (size_t i = 0; i < sizeof(record); i++) {
        hex[2 * i] = digits[record[i] >> 4];
        hex[2 * i + 1] = digits[record[i] & 15];
    }
    hex[sizeof(hex) - 1] = '\0';
    info_report("POWERVM TERM SRC=%.32s w2=%08x w3=%08x w4=%08x w5=%08x",
                (const char *)(record + 0x28),
                ldl_be_p(record + 0x04), ldl_be_p(record + 0x08),
                ldl_be_p(record + 0x0c), ldl_be_p(record + 0x10));
    s->powervm_media_src_reported = true;
    qapi_event_send_powervm_src(5, hex);
}

/* LP5's configured vSCSI client slot. Keep private DRC/LIOBN namespaces
 * distinct from the realized controller's standard PAPR reg and TCE ID. */
#define POWERVM_LOAD_SOURCE_LIOBN (0x10000000U | POWERVM_LOAD_SOURCE_SLOT)

static bool powervm_media_read_vscsi_slot(SpaprMachineState *s, target_ulong slot,
                                      target_ulong address)
{
    SpaprVioDevice *dev = s->powervm_media_vscsi;
    uint8_t config[0x100] = { 0 };
    static const char location[] = "UQEMU.POWER8-V5-C20";
    uint64_t pa = address ^ BIT_ULL(63);
    const uint64_t page_mask = ~UINT64_C(4095);
    uint64_t version;
    uint64_t window;

    if (!(address & BIT_ULL(63)) || (pa & 7) ||
        !powervm_fixed_ram_page(s, pa & page_mask) ||
        !powervm_fixed_ram_page(s, (pa + sizeof(config) - 1) & page_mask) ||
        address_space_read(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                           &version, sizeof(version)) != MEMTX_OK ||
        be64_to_cpu(version) != 1) {
        return false;
    }

    if (s->powervm_load_source &&
        (slot < POWERVM_VSERIAL_COUNT ||
         ((slot >> 32) == 0 && (slot & 0xffff0000U) == POWERVM_VSERIAL_DRC_BASE &&
          (slot & 0xffffU) < POWERVM_VSERIAL_COUNT))) {
        unsigned vs = slot & 0xffffU;
        uint32_t drc = POWERVM_VSERIAL_DRC_BASE | vs;
        uint32_t irq = SPAPR_IRQ_POWERVM_VSERIAL0 + vs;
        char loc[32];
        snprintf(loc, sizeof(loc), "UQEMU.POWER8-V5-C%u", vs);
        /* FW860 class B+01 60ef2c -> 61d704 + HvVioSerialServerAdapter 659a20. */
        stq_be_p(config, 1);                              /* record version */
        stq_be_p(config + 0x08, 3);                       /* serial adapter type */
        stw_be_p(config + 0x10, vs);
        stl_be_p(config + 0x14, irq);
        stq_be_p(config + 0x28, drc);
        stq_be_p(config + 0x30, drc);
        memcpy(config + 0x68, loc, strlen(loc) + 1);
        stq_be_p(config + 0x98, 0);                       /* SerialServer = 0 */
        qemu_log_mask(LOG_POWERVM, "POWERVM ClassB+01 read VSerial[%u] drc=%#x irq=%#x\n", vs, drc, irq);
        return address_space_write(&address_space_memory, pa,
                                   MEMTXATTRS_UNSPECIFIED,
                                   config, sizeof(config)) == MEMTX_OK;
    }

    if (!dev || !dev->tcet || !dev->tcet->nb_table ||
        (slot != POWERVM_LOAD_SOURCE_SLOT && slot != POWERVM_LOAD_SOURCE_DRC)) {
        return false;
    }

    /* FW860 class B+01 60ef2c -> 61d704 and SCSI client specialization
     * 6552a8/622478. Describe our adapter, not a captured remote partition. */
    window = (uint64_t)dev->tcet->nb_table << dev->tcet->page_shift;
    stq_be_p(config, 1);                                  /* record version */
    stq_be_p(config + 0x08, 1);                           /* client type */
    stw_be_p(config + 0x10, POWERVM_LOAD_SOURCE_SLOT);
    stl_be_p(config + 0x14, dev->irq);
    stq_be_p(config + 0x28, POWERVM_LOAD_SOURCE_DRC);
    stq_be_p(config + 0x30, POWERVM_LOAD_SOURCE_DRC);
    stq_be_p(config + 0x38, POWERVM_LOAD_SOURCE_LIOBN);
    stq_be_p(config + 0x40, dev->tcet->bus_offset);
    stq_be_p(config + 0x48, dev->tcet->bus_offset + window - 1);
    memcpy(config + 0x68, location, sizeof(location));
    stq_be_p(config + 0x98, 1);  /* SCSI client extension as in 6552a8 */
    return address_space_write(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                               config, sizeof(config)) == MEMTX_OK;
}


/* Pinned pages and bootstrap LpPa pages cannot be reused for either
 * service. LP5 has separate shared records even on non-running threads. */
static bool powervm_shared_page_busy(SpaprMachineState *s, hwaddr pa)
{
    for (unsigned i = 0; i < ARRAY_SIZE(s->powervm_boot_lppa); ++i) {
        if ((s->powervm_boot_lppa[i] && s->powervm_boot_lppa[i] >> 12 == pa >> 12) ||
            (s->powervm_boot_dtl[i].backing && s->powervm_boot_dtl[i].pa == pa) ||
            (s->powervm_event_stack[i].backing && s->powervm_event_stack[i].pa == pa)) {
            return true;
        }
    }
    return false;
}


/* Map the registered LP event stack alias in the HPT. */
static bool powervm_media_event_alias(SpaprMachineState *s, PowerPCCPU *cpu,
                                   uint64_t ea, hwaddr pa)
{
    uint64_t hash = (ea >> 28) ^ ((ea >> 12) & 0xffff);
    uint64_t mask = ((1ULL << s->htab_shift) / HASH_PTEG_SIZE_64) - 1;
    uint64_t avpn = powervm_avpn4k(ea), slot = UINT64_MAX;

    if (!s->htab || !cpu->powervm_media_pages || powervm_media_page(cpu, ea)) {
        return false;
    }
    for (unsigned h = 0; h < 2; h++) {
        uint64_t first = ((h ? ~hash : hash) & mask) * HPTES_PER_GROUP;
        for (int i = HPTES_PER_GROUP - 1; i >= 0; i--) {
            const uint8_t *hp = s->htab + (first + i) * HASH_PTE_SIZE_64;
            uint64_t v = ldq_be_p(hp) & ~HPTE64_V_HPTE_DIRTY;
            uint64_t r = ldq_be_p(hp + 8);
            if ((v & HPTE64_V_VALID) && (v & HPTE64_V_AVPN) == avpn) {
                return false;
            }
            if (!h && slot == UINT64_MAX && !v && !r) {
                slot = first + i;
            }
        }
    }
    if (slot == UINT64_MAX) {
        return false;
    }
    spapr_store_hpte(cpu, slot, avpn | 8 | HPTE64_V_VALID | HPTE64_V_HPTE_DIRTY,
                     pa | HPTE64_R_M | HPTE64_R_N | HPTE64_R_PP0 | 1);
    s->powervm_binding.mapped_pages[pa >> 28]++;
    powervm_media_bind(cpu, ea, pa, slot, true, 5);
    tlb_flush_page(CPU(cpu), ea);
    return true;
}

/* First Event+0a registration, FW860 5e8e24 -> 5f21dc -> 5f20c0.
 * The shared header is a boot-time association (ItVA slot 23), not an SC
 * operand. Registration pins the receive stack, but publishes no event. */
static bool powervm_event_stack(SpaprMachineState *s, PowerPCCPU *cpu,
                                 uint64_t index, uint64_t addr, uint64_t len)
{
    hwaddr pa, header;
    uint64_t bank = s->powervm_queue_bank;
    uint8_t flag;
    if (!bank || index >= ARRAY_SIZE(s->powervm_event_stack) ||
        s->powervm_event_stack[index].backing) {
        return false;
    }
    pa = addr ^ (UINT64_C(1) << 63);
    if (!s->powervm_media_migration_blocker ||
        index >= s->powervm_media_queue_count ||
        len != 4096 || !powervm_fixed_ram_page(s, pa)) {
        return false;
    }
    header = bank + 128 * index;
    if (powervm_shared_page_busy(s, pa) ||
        (pa < bank + 8 * 128 && bank < pa + len) ||
        !powervm_fixed_ram_page(s, header & ~UINT64_C(4095))) {
        return false;
    }
    /* No hotplug/discard, no migration and one vCPU. Hold the verified
     * region for the registered page's lifetime (no cached host pointer). */
    MemoryRegion *ram = MACHINE(s)->ram;
    memory_region_ref(ram);
    if (address_space_read(&address_space_memory, header, MEMTXATTRS_UNSPECIFIED,
                           &flag, 1) != MEMTX_OK ||
        (s->powervm_load_source && !powervm_media_event_alias(s, cpu, addr, pa))) {
        memory_region_unref(ram);
        return false;
    }
    if (!flag) {
        uint8_t one = 1;
        if (address_space_write(&address_space_memory, header, MEMTXATTRS_UNSPECIFIED,
                                &one, 1) != MEMTX_OK) {
            memory_region_unref(ram);
            return false;
        }
    }
    s->powervm_event_stack[index].address = addr;
    s->powervm_event_stack[index].pa = pa;
    s->powervm_event_stack[index].capacity = (len - 256) / 64;
    s->powervm_event_stack[index].cursor = 0;
    s->powervm_event_stack[index].backing = ram;
    info_report("LP5 SetLpEventStack commit: queue=%" PRIu64 " absolute=%#" PRIx64
                " pa=%#" PRIx64 " header=%#" PRIx64 " slots=%u cursor=0 previous-flag=%u",
                index, addr, pa, header, s->powervm_event_stack[index].capacity, flag);
    return true;
}

#include "spapr_powervm_mf.inc"
#include "spapr_powervm_vio.inc"

/* Private Base+46 mode 2. FW860 311d04/35b644 supply the bootstrap
 * LpPa; 2f6ce0/35d4d4 check CPU, backing and header then retain this
 * per-thread association. Registration is not a dispatch or a log write.
 * Only an initial disabled DTL on a configured thread, fixed ordinary RAM. */
static bool powervm_register_dtl(SpaprMachineState *s, PowerPCCPU *cpu,
                                  uint64_t mode, uint64_t index, uint64_t addr)
{
    hwaddr lppa, bank = s->powervm_queue_bank, pa;
    uint8_t shared[0x220], first[8];
    uint32_t size;
    if (mode != 2 || index >= ARRAY_SIZE(s->powervm_boot_lppa)) {
        return false;
    }
    lppa = s->powervm_boot_lppa[index];
    pa = addr ^ (UINT64_C(1) << 63);
    if (!powervm_fixed_ram_page(s, pa)) {
        return false;
    }
    if (!lppa || !bank || s->powervm_boot_dtl[index].backing ||
        !powervm_fixed_ram_page(s, lppa & ~UINT64_C(4095)) ||
        powervm_shared_page_busy(s, pa) || (pa < bank + 1024 && bank < pa + 4096)) {
        return false;
    }
    if (address_space_read(&address_space_memory, lppa, MEMTXATTRS_UNSPECIFIED,
                           shared, sizeof(shared)) != MEMTX_OK ||
        ldl_be_p(shared) != 0xd397d781 || lduw_be_p(shared + 4) != 1024 ||
        shared[0xb8] || ldq_be_p(shared + 0x218) ||
        address_space_read(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                           first, sizeof(first)) != MEMTX_OK) {
        return false;
    }
    size = ldl_be_p(first + 4);
    if (size < 48 || size > 4096) {
        return false;
    }
    memory_region_ref(MACHINE(s)->ram);
    s->powervm_boot_dtl[index].backing = MACHINE(s)->ram;
    s->powervm_boot_dtl[index].pa = pa;
    s->powervm_boot_dtl[index].address = addr;
    s->powervm_boot_dtl[index].records = size / 48;
    info_report("LP5 Base+46 DTL commit: cpu=%" PRIu64 " lppa=%#" PRIx64
                " pa=%#" PRIx64 " absolute=%#" PRIx64 " size=%u records=%u",
                index, lppa, pa, addr, size, s->powervm_boot_dtl[index].records);
    return true;
}



bool is_ram_address(SpaprMachineState *spapr, hwaddr addr)
{
    MachineState *machine = MACHINE(spapr);
    DeviceMemoryState *dms = machine->device_memory;

    if (addr < machine->ram_size) {
        return true;
    }
    if (dms && (addr >= dms->base)
        && ((addr - dms->base) < memory_region_size(&dms->mr))) {
        return true;
    }

    return false;
}

/* Convert a return code from the KVM ioctl()s implementing resize HPT
 * into a PAPR hypercall return code */
static target_ulong resize_hpt_convert_rc(int ret)
{
    if (ret >= 100000) {
        return H_LONG_BUSY_ORDER_100_SEC;
    } else if (ret >= 10000) {
        return H_LONG_BUSY_ORDER_10_SEC;
    } else if (ret >= 1000) {
        return H_LONG_BUSY_ORDER_1_SEC;
    } else if (ret >= 100) {
        return H_LONG_BUSY_ORDER_100_MSEC;
    } else if (ret >= 10) {
        return H_LONG_BUSY_ORDER_10_MSEC;
    } else if (ret > 0) {
        return H_LONG_BUSY_ORDER_1_MSEC;
    }

    switch (ret) {
    case 0:
        return H_SUCCESS;
    case -EPERM:
        return H_AUTHORITY;
    case -EINVAL:
        return H_PARAMETER;
    case -ENXIO:
        return H_CLOSED;
    case -ENOSPC:
        return H_PTEG_FULL;
    case -EBUSY:
        return H_BUSY;
    case -ENOMEM:
        return H_NO_MEM;
    default:
        return H_HARDWARE;
    }
}

static target_ulong h_resize_hpt_prepare(PowerPCCPU *cpu,
                                         SpaprMachineState *spapr,
                                         target_ulong opcode,
                                         target_ulong *args)
{
    target_ulong flags = args[0];
    int shift = args[1];
    uint64_t current_ram_size;
    int rc;

    if (spapr->resize_hpt == SPAPR_RESIZE_HPT_DISABLED) {
        return H_AUTHORITY;
    }

    if (!spapr->htab_shift) {
        /* Radix guest, no HPT */
        return H_NOT_AVAILABLE;
    }

    trace_spapr_h_resize_hpt_prepare(flags, shift);

    if (flags != 0) {
        return H_PARAMETER;
    }

    if (shift && ((shift < 18) || (shift > 46))) {
        return H_PARAMETER;
    }

    current_ram_size = MACHINE(spapr)->ram_size + get_plugged_memory_size();

    /* We only allow the guest to allocate an HPT one order above what
     * we'd normally give them (to stop a small guest claiming a huge
     * chunk of resources in the HPT */
    if (shift > (spapr_hpt_shift_for_ramsize(current_ram_size) + 1)) {
        return H_RESOURCE;
    }

    rc = kvmppc_resize_hpt_prepare(cpu, flags, shift);
    if (rc != -ENOSYS) {
        return resize_hpt_convert_rc(rc);
    }

    if (kvm_enabled()) {
        return H_HARDWARE;
    } else if (tcg_enabled()) {
        return vhyp_mmu_resize_hpt_prepare(cpu, spapr, shift);
    } else {
        g_assert_not_reached();
    }
}

static void do_push_sregs_to_kvm_pr(CPUState *cs, run_on_cpu_data data)
{
    int ret;

    cpu_synchronize_state(cs);

    ret = kvmppc_put_books_sregs(POWERPC_CPU(cs));
    if (ret < 0) {
        error_report("failed to push sregs to KVM: %s", strerror(-ret));
        exit(1);
    }
}

void push_sregs_to_kvm_pr(SpaprMachineState *spapr)
{
    CPUState *cs;

    /*
     * This is a hack for the benefit of KVM PR - it abuses the SDR1
     * slot in kvm_sregs to communicate the userspace address of the
     * HPT
     */
    if (!kvm_enabled() || !spapr->htab) {
        return;
    }

    CPU_FOREACH(cs) {
        run_on_cpu(cs, do_push_sregs_to_kvm_pr, RUN_ON_CPU_NULL);
    }
}

static target_ulong h_resize_hpt_commit(PowerPCCPU *cpu,
                                        SpaprMachineState *spapr,
                                        target_ulong opcode,
                                        target_ulong *args)
{
    target_ulong flags = args[0];
    target_ulong shift = args[1];
    int rc;

    if (spapr->resize_hpt == SPAPR_RESIZE_HPT_DISABLED) {
        return H_AUTHORITY;
    }

    if (!spapr->htab_shift) {
        /* Radix guest, no HPT */
        return H_NOT_AVAILABLE;
    }

    trace_spapr_h_resize_hpt_commit(flags, shift);

    rc = kvmppc_resize_hpt_commit(cpu, flags, shift);
    if (rc != -ENOSYS) {
        rc = resize_hpt_convert_rc(rc);
        if (rc == H_SUCCESS) {
            /* Need to set the new htab_shift in the machine state */
            spapr->htab_shift = shift;
        }
        return rc;
    }

    if (kvm_enabled()) {
        return H_HARDWARE;
    } else if (tcg_enabled()) {
        return vhyp_mmu_resize_hpt_commit(cpu, spapr, flags, shift);
    } else {
        g_assert_not_reached();
    }
}



static target_ulong h_set_sprg0(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                target_ulong opcode, target_ulong *args)
{
    cpu_synchronize_state(CPU(cpu));
    cpu->env.spr[SPR_SPRG0] = args[0];

    return H_SUCCESS;
}

static target_ulong h_set_dabr(PowerPCCPU *cpu, SpaprMachineState *spapr,
                               target_ulong opcode, target_ulong *args)
{
    if (!ppc_has_spr(cpu, SPR_DABR)) {
        return H_HARDWARE;              /* DABR register not available */
    }
    cpu_synchronize_state(CPU(cpu));

    if (ppc_has_spr(cpu, SPR_DABRX)) {
        cpu->env.spr[SPR_DABRX] = 0x3;  /* Use Problem and Privileged state */
    } else if (!(args[0] & 0x4)) {      /* Breakpoint Translation set? */
        return H_RESERVED_DABR;
    }

    cpu->env.spr[SPR_DABR] = args[0];
    return H_SUCCESS;
}

static target_ulong h_set_xdabr(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                target_ulong opcode, target_ulong *args)
{
    target_ulong dabrx = args[1];

    if (!ppc_has_spr(cpu, SPR_DABR) || !ppc_has_spr(cpu, SPR_DABRX)) {
        return H_HARDWARE;
    }

    if ((dabrx & ~0xfULL) != 0 || (dabrx & H_DABRX_HYPERVISOR) != 0
        || (dabrx & (H_DABRX_KERNEL | H_DABRX_USER)) == 0) {
        return H_PARAMETER;
    }

    cpu_synchronize_state(CPU(cpu));
    cpu->env.spr[SPR_DABRX] = dabrx;
    cpu->env.spr[SPR_DABR] = args[0];

    return H_SUCCESS;
}

static target_ulong h_page_init(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                target_ulong opcode, target_ulong *args)
{
    target_ulong flags = args[0];
    hwaddr dst = args[1];
    hwaddr src = args[2];
    hwaddr len = TARGET_PAGE_SIZE;
    uint8_t *pdst, *psrc;
    target_long ret = H_SUCCESS;

    if (flags & ~(H_ICACHE_SYNCHRONIZE | H_ICACHE_INVALIDATE
                  | H_COPY_PAGE | H_ZERO_PAGE)) {
        qemu_log_mask(LOG_UNIMP, "h_page_init: Bad flags (" TARGET_FMT_lx "\n",
                      flags);
        return H_PARAMETER;
    }

    /* Map-in destination */
    if (!is_ram_address(spapr, dst) || (dst & ~TARGET_PAGE_MASK) != 0) {
        return H_PARAMETER;
    }
    pdst = cpu_physical_memory_map(dst, &len, true);
    if (!pdst || len != TARGET_PAGE_SIZE) {
        return H_PARAMETER;
    }

    if (flags & H_COPY_PAGE) {
        /* Map-in source, copy to destination, and unmap source again */
        if (!is_ram_address(spapr, src) || (src & ~TARGET_PAGE_MASK) != 0) {
            ret = H_PARAMETER;
            goto unmap_out;
        }
        psrc = cpu_physical_memory_map(src, &len, false);
        if (!psrc || len != TARGET_PAGE_SIZE) {
            ret = H_PARAMETER;
            goto unmap_out;
        }
        memcpy(pdst, psrc, len);
        cpu_physical_memory_unmap(psrc, len, 0, len);
    } else if (flags & H_ZERO_PAGE) {
        memset(pdst, 0, len);          /* Just clear the destination page */
    }

    if (kvm_enabled() && (flags & H_ICACHE_SYNCHRONIZE) != 0) {
        kvmppc_dcbst_range(cpu, pdst, len);
    }
    if (flags & (H_ICACHE_SYNCHRONIZE | H_ICACHE_INVALIDATE)) {
        if (kvm_enabled()) {
            kvmppc_icbi_range(cpu, pdst, len);
        } else if (tcg_enabled()) {
            tb_flush(CPU(cpu));
        } else {
            g_assert_not_reached();
        }
    }

unmap_out:
    cpu_physical_memory_unmap(pdst, TARGET_PAGE_SIZE, 1, len);
    return ret;
}

#define FLAGS_REGISTER_VPA         0x0000200000000000ULL
#define FLAGS_REGISTER_DTL         0x0000400000000000ULL
#define FLAGS_REGISTER_SLBSHADOW   0x0000600000000000ULL
#define FLAGS_DEREGISTER_VPA       0x0000a00000000000ULL
#define FLAGS_DEREGISTER_DTL       0x0000c00000000000ULL
#define FLAGS_DEREGISTER_SLBSHADOW 0x0000e00000000000ULL

static target_ulong register_vpa(PowerPCCPU *cpu, target_ulong vpa)
{
    CPUState *cs = CPU(cpu);
    CPUPPCState *env = &cpu->env;
    SpaprCpuState *spapr_cpu = spapr_cpu_state(cpu);
    uint16_t size;
    uint8_t tmp;

    if (vpa == 0) {
        hcall_dprintf("Can't cope with registering a VPA at logical 0\n");
        return H_HARDWARE;
    }

    if (vpa % env->dcache_line_size) {
        return H_PARAMETER;
    }
    /* FIXME: bounds check the address */

    size = lduw_be_phys(cs->as, vpa + 0x4);

    if (size < VPA_MIN_SIZE) {
        return H_PARAMETER;
    }

    /* VPA is not allowed to cross a page boundary */
    if ((vpa / 4096) != ((vpa + size - 1) / 4096)) {
        return H_PARAMETER;
    }

    spapr_cpu->vpa_addr = vpa;

    tmp = ldub_phys(cs->as, spapr_cpu->vpa_addr + VPA_SHARED_PROC_OFFSET);
    tmp |= VPA_SHARED_PROC_VAL;
    stb_phys(cs->as, spapr_cpu->vpa_addr + VPA_SHARED_PROC_OFFSET, tmp);

    return H_SUCCESS;
}

static target_ulong deregister_vpa(PowerPCCPU *cpu, target_ulong vpa)
{
    SpaprCpuState *spapr_cpu = spapr_cpu_state(cpu);

    if (spapr_cpu->slb_shadow_addr) {
        return H_RESOURCE;
    }

    if (spapr_cpu->dtl_addr) {
        return H_RESOURCE;
    }

    spapr_cpu->vpa_addr = 0;
    return H_SUCCESS;
}

static target_ulong register_slb_shadow(PowerPCCPU *cpu, target_ulong addr)
{
    SpaprCpuState *spapr_cpu = spapr_cpu_state(cpu);
    uint32_t size;

    if (addr == 0) {
        hcall_dprintf("Can't cope with SLB shadow at logical 0\n");
        return H_HARDWARE;
    }

    size = ldl_be_phys(CPU(cpu)->as, addr + 0x4);
    if (size < 0x8) {
        return H_PARAMETER;
    }

    if ((addr / 4096) != ((addr + size - 1) / 4096)) {
        return H_PARAMETER;
    }

    if (!spapr_cpu->vpa_addr) {
        return H_RESOURCE;
    }

    spapr_cpu->slb_shadow_addr = addr;
    spapr_cpu->slb_shadow_size = size;

    return H_SUCCESS;
}

static target_ulong deregister_slb_shadow(PowerPCCPU *cpu, target_ulong addr)
{
    SpaprCpuState *spapr_cpu = spapr_cpu_state(cpu);

    spapr_cpu->slb_shadow_addr = 0;
    spapr_cpu->slb_shadow_size = 0;
    return H_SUCCESS;
}

static target_ulong register_dtl(PowerPCCPU *cpu, target_ulong addr)
{
    SpaprCpuState *spapr_cpu = spapr_cpu_state(cpu);
    uint32_t size;

    if (addr == 0) {
        hcall_dprintf("Can't cope with DTL at logical 0\n");
        return H_HARDWARE;
    }

    size = ldl_be_phys(CPU(cpu)->as, addr + 0x4);

    if (size < 48) {
        return H_PARAMETER;
    }

    if (!spapr_cpu->vpa_addr) {
        return H_RESOURCE;
    }

    spapr_cpu->dtl_addr = addr;
    spapr_cpu->dtl_size = size;

    return H_SUCCESS;
}

static target_ulong deregister_dtl(PowerPCCPU *cpu, target_ulong addr)
{
    SpaprCpuState *spapr_cpu = spapr_cpu_state(cpu);

    spapr_cpu->dtl_addr = 0;
    spapr_cpu->dtl_size = 0;

    return H_SUCCESS;
}

static target_ulong h_register_vpa(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                   target_ulong opcode, target_ulong *args)
{
    target_ulong flags = args[0];
    target_ulong procno = args[1];
    target_ulong vpa = args[2];
    target_ulong ret = H_PARAMETER;
    PowerPCCPU *tcpu;

    tcpu = spapr_find_cpu(procno);
    if (!tcpu) {
        return H_PARAMETER;
    }

    switch (flags) {
    case FLAGS_REGISTER_VPA:
        ret = register_vpa(tcpu, vpa);
        break;

    case FLAGS_DEREGISTER_VPA:
        ret = deregister_vpa(tcpu, vpa);
        break;

    case FLAGS_REGISTER_SLBSHADOW:
        ret = register_slb_shadow(tcpu, vpa);
        break;

    case FLAGS_DEREGISTER_SLBSHADOW:
        ret = deregister_slb_shadow(tcpu, vpa);
        break;

    case FLAGS_REGISTER_DTL:
        ret = register_dtl(tcpu, vpa);
        break;

    case FLAGS_DEREGISTER_DTL:
        ret = deregister_dtl(tcpu, vpa);
        break;
    }

    return ret;
}

static target_ulong h_cede(PowerPCCPU *cpu, SpaprMachineState *spapr,
                           target_ulong opcode, target_ulong *args)
{
    CPUPPCState *env = &cpu->env;
    CPUState *cs = CPU(cpu);
    SpaprCpuState *spapr_cpu = spapr_cpu_state(cpu);

    env->msr |= (1ULL << MSR_EE);
    hreg_compute_hflags(env);
    ppc_maybe_interrupt(env);

    if (spapr_cpu->prod) {
        spapr_cpu->prod = false;
        return H_SUCCESS;
    }

    if (!cpu_has_work(cs)) {
        cs->halted = 1;
        cs->exception_index = EXCP_HLT;
        cs->exit_request = 1;
        ppc_maybe_interrupt(env);
    }

    return H_SUCCESS;
}

/*
 * Confer to self, aka join. Cede could use the same pattern as well, if
 * EXCP_HLT can be changed to ECXP_HALTED.
 */
static target_ulong h_confer_self(PowerPCCPU *cpu)
{
    CPUState *cs = CPU(cpu);
    SpaprCpuState *spapr_cpu = spapr_cpu_state(cpu);

    if (spapr_cpu->prod) {
        spapr_cpu->prod = false;
        return H_SUCCESS;
    }
    cs->halted = 1;
    cs->exception_index = EXCP_HALTED;
    cs->exit_request = 1;
    ppc_maybe_interrupt(&cpu->env);

    return H_SUCCESS;
}

static target_ulong h_join(PowerPCCPU *cpu, SpaprMachineState *spapr,
                           target_ulong opcode, target_ulong *args)
{
    CPUPPCState *env = &cpu->env;
    CPUState *cs;
    bool last_unjoined = true;

    if (env->msr & (1ULL << MSR_EE)) {
        return H_BAD_MODE;
    }

    /*
     * Must not join the last CPU running. Interestingly, no such restriction
     * for H_CONFER-to-self, but that is probably not intended to be used
     * when H_JOIN is available.
     */
    CPU_FOREACH(cs) {
        PowerPCCPU *c = POWERPC_CPU(cs);
        CPUPPCState *e = &c->env;
        if (c == cpu) {
            continue;
        }

        /* Don't have a way to indicate joined, so use halted && MSR[EE]=0 */
        if (!cs->halted || (e->msr & (1ULL << MSR_EE))) {
            last_unjoined = false;
            break;
        }
    }
    if (last_unjoined) {
        return H_CONTINUE;
    }

    return h_confer_self(cpu);
}

static target_ulong h_confer(PowerPCCPU *cpu, SpaprMachineState *spapr,
                           target_ulong opcode, target_ulong *args)
{
    target_long target = args[0];
    uint32_t dispatch = args[1];
    CPUState *cs = CPU(cpu);
    SpaprCpuState *spapr_cpu;

    assert(tcg_enabled()); /* KVM will have handled this */

    /*
     * -1 means confer to all other CPUs without dispatch counter check,
     *  otherwise it's a targeted confer.
     */
    if (target != -1) {
        PowerPCCPU *target_cpu = spapr_find_cpu(target);
        uint32_t target_dispatch;

        if (!target_cpu) {
            return H_PARAMETER;
        }

        /*
         * target == self is a special case, we wait until prodded, without
         * dispatch counter check.
         */
        if (cpu == target_cpu) {
            return h_confer_self(cpu);
        }

        spapr_cpu = spapr_cpu_state(target_cpu);
        if (!spapr_cpu->vpa_addr || ((dispatch & 1) == 0)) {
            return H_SUCCESS;
        }

        target_dispatch = ldl_be_phys(cs->as,
                                  spapr_cpu->vpa_addr + VPA_DISPATCH_COUNTER);
        if (target_dispatch != dispatch) {
            return H_SUCCESS;
        }

        /*
         * The targeted confer does not do anything special beyond yielding
         * the current vCPU, but even this should be better than nothing.
         * At least for single-threaded tcg, it gives the target a chance to
         * run before we run again. Multi-threaded tcg does not really do
         * anything with EXCP_YIELD yet.
         */
    }

    cs->exception_index = EXCP_YIELD;
    cs->exit_request = 1;
    cpu_loop_exit(cs);

    return H_SUCCESS;
}

static target_ulong h_prod(PowerPCCPU *cpu, SpaprMachineState *spapr,
                           target_ulong opcode, target_ulong *args)
{
    target_long target = args[0];
    PowerPCCPU *tcpu;
    CPUState *cs;
    SpaprCpuState *spapr_cpu;

    tcpu = spapr_find_cpu(target);
    cs = CPU(tcpu);
    if (!cs) {
        return H_PARAMETER;
    }

    spapr_cpu = spapr_cpu_state(tcpu);
    spapr_cpu->prod = true;
    cs->halted = 0;
    ppc_maybe_interrupt(&cpu->env);
    qemu_cpu_kick(cs);

    return H_SUCCESS;
}

static target_ulong h_rtas(PowerPCCPU *cpu, SpaprMachineState *spapr,
                           target_ulong opcode, target_ulong *args)
{
    target_ulong rtas_r3 = args[0];
    uint32_t token = rtas_ld(rtas_r3, 0);
    uint32_t nargs = rtas_ld(rtas_r3, 1);
    uint32_t nret = rtas_ld(rtas_r3, 2);

    return spapr_rtas_call(cpu, spapr, token, nargs, rtas_r3 + 12,
                           nret, rtas_r3 + 12 + 4*nargs);
}

static target_ulong h_logical_load(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                   target_ulong opcode, target_ulong *args)
{
    CPUState *cs = CPU(cpu);
    target_ulong size = args[0];
    target_ulong addr = args[1];

    switch (size) {
    case 1:
        args[0] = ldub_phys(cs->as, addr);
        return H_SUCCESS;
    case 2:
        args[0] = lduw_phys(cs->as, addr);
        return H_SUCCESS;
    case 4:
        args[0] = ldl_phys(cs->as, addr);
        return H_SUCCESS;
    case 8:
        args[0] = ldq_phys(cs->as, addr);
        return H_SUCCESS;
    }
    return H_PARAMETER;
}

static target_ulong h_logical_store(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                    target_ulong opcode, target_ulong *args)
{
    CPUState *cs = CPU(cpu);

    target_ulong size = args[0];
    target_ulong addr = args[1];
    target_ulong val  = args[2];

    switch (size) {
    case 1:
        stb_phys(cs->as, addr, val);
        return H_SUCCESS;
    case 2:
        stw_phys(cs->as, addr, val);
        return H_SUCCESS;
    case 4:
        stl_phys(cs->as, addr, val);
        return H_SUCCESS;
    case 8:
        stq_phys(cs->as, addr, val);
        return H_SUCCESS;
    }
    return H_PARAMETER;
}

static target_ulong h_logical_memop(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                    target_ulong opcode, target_ulong *args)
{
    CPUState *cs = CPU(cpu);

    target_ulong dst   = args[0]; /* Destination address */
    target_ulong src   = args[1]; /* Source address */
    target_ulong esize = args[2]; /* Element size (0=1,1=2,2=4,3=8) */
    target_ulong count = args[3]; /* Element count */
    target_ulong op    = args[4]; /* 0 = copy, 1 = invert */
    uint64_t tmp;
    unsigned int mask = (1 << esize) - 1;
    int step = 1 << esize;

    if (count > 0x80000000) {
        return H_PARAMETER;
    }

    if ((dst & mask) || (src & mask) || (op > 1)) {
        return H_PARAMETER;
    }

    if (dst >= src && dst < (src + (count << esize))) {
            dst = dst + ((count - 1) << esize);
            src = src + ((count - 1) << esize);
            step = -step;
    }

    while (count--) {
        switch (esize) {
        case 0:
            tmp = ldub_phys(cs->as, src);
            break;
        case 1:
            tmp = lduw_phys(cs->as, src);
            break;
        case 2:
            tmp = ldl_phys(cs->as, src);
            break;
        case 3:
            tmp = ldq_phys(cs->as, src);
            break;
        default:
            return H_PARAMETER;
        }
        if (op == 1) {
            tmp = ~tmp;
        }
        switch (esize) {
        case 0:
            stb_phys(cs->as, dst, tmp);
            break;
        case 1:
            stw_phys(cs->as, dst, tmp);
            break;
        case 2:
            stl_phys(cs->as, dst, tmp);
            break;
        case 3:
            stq_phys(cs->as, dst, tmp);
            break;
        }
        dst = dst + step;
        src = src + step;
    }

    return H_SUCCESS;
}

static target_ulong h_logical_icbi(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                   target_ulong opcode, target_ulong *args)
{
    /* Nothing to do on emulation, KVM will trap this in the kernel */
    return H_SUCCESS;
}

static target_ulong h_logical_dcbf(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                   target_ulong opcode, target_ulong *args)
{
    /* Nothing to do on emulation, KVM will trap this in the kernel */
    return H_SUCCESS;
}

static target_ulong h_set_mode_resource_set_ciabr(PowerPCCPU *cpu,
                                                  SpaprMachineState *spapr,
                                                  target_ulong mflags,
                                                  target_ulong value1,
                                                  target_ulong value2)
{
    CPUPPCState *env = &cpu->env;

    assert(tcg_enabled()); /* KVM will have handled this */

    if (mflags) {
        return H_UNSUPPORTED_FLAG;
    }
    if (value2) {
        return H_P4;
    }
    if ((value1 & PPC_BITMASK(62, 63)) == 0x3) {
        return H_P3;
    }

    ppc_store_ciabr(env, value1);

    return H_SUCCESS;
}

static target_ulong h_set_mode_resource_set_dawr(PowerPCCPU *cpu,
                                                 SpaprMachineState *spapr,
                                                 target_ulong mflags,
                                                 target_ulong resource,
                                                 target_ulong value1,
                                                 target_ulong value2)
{
    CPUPPCState *env = &cpu->env;

    assert(tcg_enabled()); /* KVM will have handled this */

    if (mflags) {
        return H_UNSUPPORTED_FLAG;
    }
    if (value2 & PPC_BIT(61)) {
        return H_P4;
    }

    if (resource == H_SET_MODE_RESOURCE_SET_DAWR0) {
        ppc_store_dawr0(env, value1);
        ppc_store_dawrx0(env, value2);
    } else if (resource == H_SET_MODE_RESOURCE_SET_DAWR1) {
        ppc_store_dawr1(env, value1);
        ppc_store_dawrx1(env, value2);
    } else {
        g_assert_not_reached();
    }

    return H_SUCCESS;
}

static target_ulong h_set_mode_resource_le(PowerPCCPU *cpu,
                                           SpaprMachineState *spapr,
                                           target_ulong mflags,
                                           target_ulong value1,
                                           target_ulong value2)
{
    if (value1) {
        return H_P3;
    }
    if (value2) {
        return H_P4;
    }

    switch (mflags) {
    case H_SET_MODE_ENDIAN_BIG:
        spapr_set_all_lpcrs(0, LPCR_ILE);
        spapr_pci_switch_vga(spapr, true);
        return H_SUCCESS;

    case H_SET_MODE_ENDIAN_LITTLE:
        spapr_set_all_lpcrs(LPCR_ILE, LPCR_ILE);
        spapr_pci_switch_vga(spapr, false);
        return H_SUCCESS;
    }

    return H_UNSUPPORTED_FLAG;
}

static target_ulong h_set_mode_resource_addr_trans_mode(PowerPCCPU *cpu,
                                                        SpaprMachineState *spapr,
                                                        target_ulong mflags,
                                                        target_ulong value1,
                                                        target_ulong value2)
{
    if (value1) {
        return H_P3;
    }

    if (value2) {
        return H_P4;
    }

    /*
     * AIL-1 is not architected, and AIL-2 is not supported by QEMU spapr.
     * It is supported for faithful emulation of bare metal systems, but for
     * compatibility concerns we leave it out of the pseries machine.
     */
    if (mflags != 0 && mflags != 3) {
        return H_UNSUPPORTED_FLAG;
    }

    if (mflags == 3) {
        if (!spapr_get_cap(spapr, SPAPR_CAP_AIL_MODE_3)) {
            return H_UNSUPPORTED_FLAG;
        }
    }

    spapr_set_all_lpcrs(mflags << LPCR_AIL_SHIFT, LPCR_AIL);

    return H_SUCCESS;
}

static target_ulong h_set_mode(PowerPCCPU *cpu, SpaprMachineState *spapr,
                               target_ulong opcode, target_ulong *args)
{
    target_ulong resource = args[1];
    target_ulong ret = H_P2;

    switch (resource) {
    case H_SET_MODE_RESOURCE_SET_CIABR:
        ret = h_set_mode_resource_set_ciabr(cpu, spapr, args[0], args[2],
                                            args[3]);
        break;
    case H_SET_MODE_RESOURCE_SET_DAWR0:
    case H_SET_MODE_RESOURCE_SET_DAWR1:
        ret = h_set_mode_resource_set_dawr(cpu, spapr, args[0], args[1],
                                           args[2], args[3]);
        break;
    case H_SET_MODE_RESOURCE_LE:
        ret = h_set_mode_resource_le(cpu, spapr, args[0], args[2], args[3]);
        break;
    case H_SET_MODE_RESOURCE_ADDR_TRANS_MODE:
        ret = h_set_mode_resource_addr_trans_mode(cpu, spapr, args[0],
                                                  args[2], args[3]);
        break;
    }

    return ret;
}

static target_ulong h_clean_slb(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                target_ulong opcode, target_ulong *args)
{
    qemu_log_mask(LOG_UNIMP, "Unimplemented SPAPR hcall 0x"TARGET_FMT_lx"%s\n",
                  opcode, " (H_CLEAN_SLB)");
    return H_FUNCTION;
}

static target_ulong h_invalidate_pid(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                     target_ulong opcode, target_ulong *args)
{
    qemu_log_mask(LOG_UNIMP, "Unimplemented SPAPR hcall 0x"TARGET_FMT_lx"%s\n",
                  opcode, " (H_INVALIDATE_PID)");
    return H_FUNCTION;
}

static void spapr_check_setup_free_hpt(SpaprMachineState *spapr,
                                       uint64_t patbe_old, uint64_t patbe_new)
{
    /*
     * We have 4 Options:
     * HASH->HASH || RADIX->RADIX || NOTHING->RADIX : Do Nothing
     * HASH->RADIX                                  : Free HPT
     * RADIX->HASH                                  : Allocate HPT
     * NOTHING->HASH                                : Allocate HPT
     * Note: NOTHING implies the case where we said the guest could choose
     *       later and so assumed radix and now it's called H_REG_PROC_TBL
     */

    if ((patbe_old & PATE1_GR) == (patbe_new & PATE1_GR)) {
        /* We assume RADIX, so this catches all the "Do Nothing" cases */
    } else if (!(patbe_old & PATE1_GR)) {
        /* HASH->RADIX : Free HPT */
        spapr_free_hpt(spapr);
    } else if (!(patbe_new & PATE1_GR)) {
        /* RADIX->HASH || NOTHING->HASH : Allocate HPT */
        spapr_setup_hpt(spapr);
    }
}

#define FLAGS_MASK              0x01FULL
#define FLAG_MODIFY             0x10
#define FLAG_REGISTER           0x08
#define FLAG_RADIX              0x04
#define FLAG_HASH_PROC_TBL      0x02
#define FLAG_GTSE               0x01

static target_ulong h_register_process_table(PowerPCCPU *cpu,
                                             SpaprMachineState *spapr,
                                             target_ulong opcode,
                                             target_ulong *args)
{
    target_ulong flags = args[0];
    target_ulong proc_tbl = args[1];
    target_ulong page_size = args[2];
    target_ulong table_size = args[3];
    target_ulong update_lpcr = 0;
    target_ulong table_byte_size;
    uint64_t cproc;

    if (flags & ~FLAGS_MASK) { /* Check no reserved bits are set */
        return H_PARAMETER;
    }
    if (flags & FLAG_MODIFY) {
        if (flags & FLAG_REGISTER) {
            /* Check process table alignment */
            table_byte_size = 1ULL << (table_size + 12);
            if (proc_tbl & (table_byte_size - 1)) {
                qemu_log_mask(LOG_GUEST_ERROR,
                    "%s: process table not properly aligned: proc_tbl 0x"
                    TARGET_FMT_lx" proc_tbl_size 0x"TARGET_FMT_lx"\n",
                    __func__, proc_tbl, table_byte_size);
            }
            if (flags & FLAG_RADIX) { /* Register new RADIX process table */
                if (proc_tbl & 0xfff || proc_tbl >> 60) {
                    return H_P2;
                } else if (page_size) {
                    return H_P3;
                } else if (table_size > 24) {
                    return H_P4;
                }
                cproc = PATE1_GR | proc_tbl | table_size;
            } else { /* Register new HPT process table */
                if (flags & FLAG_HASH_PROC_TBL) { /* Hash with Segment Tables */
                    /* TODO - Not Supported */
                    /* Technically caused by flag bits => H_PARAMETER */
                    return H_PARAMETER;
                } else { /* Hash with SLB */
                    if (proc_tbl >> 38) {
                        return H_P2;
                    } else if (page_size & ~0x7) {
                        return H_P3;
                    } else if (table_size > 24) {
                        return H_P4;
                    }
                }
                cproc = (proc_tbl << 25) | page_size << 5 | table_size;
            }

        } else { /* Deregister current process table */
            /*
             * Set to benign value: (current GR) | 0. This allows
             * deregistration in KVM to succeed even if the radix bit
             * in flags doesn't match the radix bit in the old PATE.
             */
            cproc = spapr->patb_entry & PATE1_GR;
        }
    } else { /* Maintain current registration */
        if (!(flags & FLAG_RADIX) != !(spapr->patb_entry & PATE1_GR)) {
            /* Technically caused by flag bits => H_PARAMETER */
            return H_PARAMETER; /* Existing Process Table Mismatch */
        }
        cproc = spapr->patb_entry;
    }

    /* Check if we need to setup OR free the hpt */
    spapr_check_setup_free_hpt(spapr, spapr->patb_entry, cproc);

    spapr->patb_entry = cproc; /* Save new process table */

    /* Update the UPRT, HR and GTSE bits in the LPCR for all cpus */
    if (flags & FLAG_RADIX)     /* Radix must use process tables, also set HR */
        update_lpcr |= (LPCR_UPRT | LPCR_HR);
    else if (flags & FLAG_HASH_PROC_TBL) /* Hash with process tables */
        update_lpcr |= LPCR_UPRT;
    if (flags & FLAG_GTSE)      /* Guest translation shootdown enable */
        update_lpcr |= LPCR_GTSE;

    spapr_set_all_lpcrs(update_lpcr, LPCR_UPRT | LPCR_HR | LPCR_GTSE);

    if (kvm_enabled()) {
        return kvmppc_configure_v3_mmu(cpu, flags & FLAG_RADIX,
                                       flags & FLAG_GTSE, cproc);
    }
    return H_SUCCESS;
}

#define H_SIGNAL_SYS_RESET_ALL         -1
#define H_SIGNAL_SYS_RESET_ALLBUTSELF  -2

static target_ulong h_signal_sys_reset(PowerPCCPU *cpu,
                                       SpaprMachineState *spapr,
                                       target_ulong opcode, target_ulong *args)
{
    target_long target = args[0];
    CPUState *cs;

    if (target < 0) {
        /* Broadcast */
        if (target < H_SIGNAL_SYS_RESET_ALLBUTSELF) {
            return H_PARAMETER;
        }

        CPU_FOREACH(cs) {
            PowerPCCPU *c = POWERPC_CPU(cs);

            if (target == H_SIGNAL_SYS_RESET_ALLBUTSELF) {
                if (c == cpu) {
                    continue;
                }
            }
            run_on_cpu(cs, spapr_do_system_reset_on_cpu, RUN_ON_CPU_NULL);
        }
        return H_SUCCESS;

    } else {
        /* Unicast */
        cs = CPU(spapr_find_cpu(target));
        if (cs) {
            run_on_cpu(cs, spapr_do_system_reset_on_cpu, RUN_ON_CPU_NULL);
            return H_SUCCESS;
        }
        return H_PARAMETER;
    }
}

/* Returns either a logical PVR or zero if none was found */
static uint32_t cas_check_pvr(PowerPCCPU *cpu, uint32_t max_compat,
                              target_ulong *addr, bool *raw_mode_supported)
{
    bool explicit_match = false; /* Matched the CPU's real PVR */
    uint32_t best_compat = 0;
    int i;

    /*
     * We scan the supplied table of PVRs looking for two things
     *   1. Is our real CPU PVR in the list?
     *   2. What's the "best" listed logical PVR
     */
    for (i = 0; i < 512; ++i) {
        uint32_t pvr, pvr_mask;

        pvr_mask = ldl_be_phys(&address_space_memory, *addr);
        pvr = ldl_be_phys(&address_space_memory, *addr + 4);
        *addr += 8;

        if (~pvr_mask & pvr) {
            break; /* Terminator record */
        }

        if ((cpu->env.spr[SPR_PVR] & pvr_mask) == (pvr & pvr_mask)) {
            explicit_match = true;
        } else {
            if (ppc_check_compat(cpu, pvr, best_compat, max_compat)) {
                best_compat = pvr;
            }
        }
    }

    *raw_mode_supported = explicit_match;

    /* Parsing finished */
    trace_spapr_cas_pvr(cpu->compat_pvr, explicit_match, best_compat);

    return best_compat;
}

static
target_ulong do_client_architecture_support(PowerPCCPU *cpu,
                                            SpaprMachineState *spapr,
                                            target_ulong vec,
                                            target_ulong fdt_bufsize)
{
    target_ulong ov_table; /* Working address in data buffer */
    uint32_t cas_pvr;
    SpaprOptionVector *ov1_guest, *ov5_guest;
    bool guest_radix;
    bool raw_mode_supported = false;
    bool guest_xive;
    CPUState *cs;
    void *fdt;
    uint32_t max_compat = spapr->max_compat_pvr;

    /* CAS is supposed to be called early when only the boot vCPU is active. */
    CPU_FOREACH(cs) {
        if (cs == CPU(cpu)) {
            continue;
        }
        if (!cs->halted) {
            warn_report("guest has multiple active vCPUs at CAS, which is not allowed");
            return H_MULTI_THREADS_ACTIVE;
        }
    }

    cas_pvr = cas_check_pvr(cpu, max_compat, &vec, &raw_mode_supported);
    if (!cas_pvr && (!raw_mode_supported || max_compat)) {
        /*
         * We couldn't find a suitable compatibility mode, and either
         * the guest doesn't support "raw" mode for this CPU, or "raw"
         * mode is disabled because a maximum compat mode is set.
         */
        error_report("Couldn't negotiate a suitable PVR during CAS");
        return H_HARDWARE;
    }

    /* Update CPUs */
    if (cpu->compat_pvr != cas_pvr) {
        Error *local_err = NULL;

        if (ppc_set_compat_all(cas_pvr, &local_err) < 0) {
            /* We fail to set compat mode (likely because running with KVM PR),
             * but maybe we can fallback to raw mode if the guest supports it.
             */
            if (!raw_mode_supported) {
                error_report_err(local_err);
                return H_HARDWARE;
            }
            error_free(local_err);
        }
    }

    /* For the future use: here @ov_table points to the first option vector */
    ov_table = vec;

    ov1_guest = spapr_ovec_parse_vector(ov_table, 1);
    if (!ov1_guest) {
        warn_report("guest didn't provide option vector 1");
        return H_PARAMETER;
    }
    ov5_guest = spapr_ovec_parse_vector(ov_table, 5);
    if (!ov5_guest) {
        spapr_ovec_cleanup(ov1_guest);
        warn_report("guest didn't provide option vector 5");
        return H_PARAMETER;
    }
    if (spapr_ovec_test(ov5_guest, OV5_MMU_BOTH)) {
        error_report("guest requested hash and radix MMU, which is invalid.");
        exit(EXIT_FAILURE);
    }
    if (spapr_ovec_test(ov5_guest, OV5_XIVE_BOTH)) {
        error_report("guest requested an invalid interrupt mode");
        exit(EXIT_FAILURE);
    }

    guest_radix = spapr_ovec_test(ov5_guest, OV5_MMU_RADIX_300);

    guest_xive = spapr_ovec_test(ov5_guest, OV5_XIVE_EXPLOIT);

    /*
     * HPT resizing is a bit of a special case, because when enabled
     * we assume an HPT guest will support it until it says it
     * doesn't, instead of assuming it won't support it until it says
     * it does.  Strictly speaking that approach could break for
     * guests which don't make a CAS call, but those are so old we
     * don't care about them.  Without that assumption we'd have to
     * make at least a temporary allocation of an HPT sized for max
     * memory, which could be impossibly difficult under KVM HV if
     * maxram is large.
     */
    if (!guest_radix && !spapr_ovec_test(ov5_guest, OV5_HPT_RESIZE)) {
        int maxshift = spapr_hpt_shift_for_ramsize(MACHINE(spapr)->maxram_size);

        if (spapr->resize_hpt == SPAPR_RESIZE_HPT_REQUIRED) {
            error_report(
                "h_client_architecture_support: Guest doesn't support HPT resizing, but resize-hpt=required");
            exit(1);
        }

        if (spapr->htab_shift < maxshift) {
            /* Guest doesn't know about HPT resizing, so we
             * pre-emptively resize for the maximum permitted RAM.  At
             * the point this is called, nothing should have been
             * entered into the existing HPT */
            spapr_reallocate_hpt(spapr, maxshift, &error_fatal);
            push_sregs_to_kvm_pr(spapr);
        }
    }

    /* NOTE: there are actually a number of ov5 bits where input from the
     * guest is always zero, and the platform/QEMU enables them independently
     * of guest input. To model these properly we'd want some sort of mask,
     * but since they only currently apply to memory migration as defined
     * by LoPAPR 1.1, 14.5.4.8, which QEMU doesn't implement, we don't need
     * to worry about this for now.
     */

    /* full range of negotiated ov5 capabilities */
    spapr_ovec_intersect(spapr->ov5_cas, spapr->ov5, ov5_guest);
    spapr_ovec_cleanup(ov5_guest);

    spapr_check_mmu_mode(guest_radix);

    spapr->cas_pre_isa3_guest = !spapr_ovec_test(ov1_guest, OV1_PPC_3_00);
    spapr_ovec_cleanup(ov1_guest);

    /*
     * Check for NUMA affinity conditions now that we know which NUMA
     * affinity the guest will use.
     */
    spapr_numa_associativity_check(spapr);

    /*
     * Ensure the guest asks for an interrupt mode we support;
     * otherwise terminate the boot.
     */
    if (guest_xive) {
        if (!spapr->irq->xive) {
            error_report(
"Guest requested unavailable interrupt mode (XIVE), try the ic-mode=xive or ic-mode=dual machine property");
            exit(EXIT_FAILURE);
        }
    } else {
        if (!spapr->irq->xics) {
            error_report(
"Guest requested unavailable interrupt mode (XICS), either don't set the ic-mode machine property or try ic-mode=xics or ic-mode=dual");
            exit(EXIT_FAILURE);
        }
    }

    spapr_irq_update_active_intc(spapr);

    /*
     * Process all pending hot-plug/unplug requests now. An updated full
     * rendered FDT will be returned to the guest.
     */
    spapr_drc_reset_all(spapr);
    spapr_clear_pending_hotplug_events(spapr);

    /*
     * If spapr_machine_reset() did not set up a HPT but one is necessary
     * (because the guest isn't going to use radix) then set it up here.
     */
    if ((spapr->patb_entry & PATE1_GR) && !guest_radix) {
        /* legacy hash or new hash: */
        spapr_setup_hpt(spapr);
    }

    fdt = spapr_build_fdt(spapr, spapr->vof != NULL, fdt_bufsize);
    g_free(spapr->fdt_blob);
    spapr->fdt_size = fdt_totalsize(fdt);
    spapr->fdt_initial_size = spapr->fdt_size;
    spapr->fdt_blob = fdt;

    /*
     * Set the machine->fdt pointer again since we just freed
     * it above (by freeing spapr->fdt_blob). We set this
     * pointer to enable support for the 'dumpdtb' QMP/HMP
     * command.
     */
    MACHINE(spapr)->fdt = fdt;

    return H_SUCCESS;
}

static target_ulong h_client_architecture_support(PowerPCCPU *cpu,
                                                  SpaprMachineState *spapr,
                                                  target_ulong opcode,
                                                  target_ulong *args)
{
    target_ulong vec = ppc64_phys_to_real(args[0]);
    target_ulong fdt_buf = args[1];
    target_ulong fdt_bufsize = args[2];
    target_ulong ret;
    SpaprDeviceTreeUpdateHeader hdr = { .version_id = 1 };

    if (fdt_bufsize < sizeof(hdr)) {
        error_report("SLOF provided insufficient CAS buffer "
                     TARGET_FMT_lu " (min: %zu)", fdt_bufsize, sizeof(hdr));
        exit(EXIT_FAILURE);
    }

    fdt_bufsize -= sizeof(hdr);

    ret = do_client_architecture_support(cpu, spapr, vec, fdt_bufsize);
    if (ret == H_SUCCESS) {
        _FDT((fdt_pack(spapr->fdt_blob)));
        spapr->fdt_size = fdt_totalsize(spapr->fdt_blob);
        spapr->fdt_initial_size = spapr->fdt_size;

        cpu_physical_memory_write(fdt_buf, &hdr, sizeof(hdr));
        cpu_physical_memory_write(fdt_buf + sizeof(hdr), spapr->fdt_blob,
                                  spapr->fdt_size);
        trace_spapr_cas_continue(spapr->fdt_size + sizeof(hdr));
    }

    return ret;
}

target_ulong spapr_vof_client_architecture_support(MachineState *ms,
                                                   CPUState *cs,
                                                   target_ulong ovec_addr)
{
    SpaprMachineState *spapr = SPAPR_MACHINE(ms);

    target_ulong ret = do_client_architecture_support(POWERPC_CPU(cs), spapr,
                                                      ovec_addr, FDT_MAX_SIZE);

    /*
     * This adds stdout and generates phandles for boottime and CAS FDTs.
     * It is alright to update the FDT here as do_client_architecture_support()
     * does not pack it.
     */
    spapr_vof_client_dt_finalize(spapr, spapr->fdt_blob);

    return ret;
}

static target_ulong h_get_cpu_characteristics(PowerPCCPU *cpu,
                                              SpaprMachineState *spapr,
                                              target_ulong opcode,
                                              target_ulong *args)
{
    uint64_t characteristics = H_CPU_CHAR_HON_BRANCH_HINTS &
                               ~H_CPU_CHAR_THR_RECONF_TRIG;
    uint64_t behaviour = H_CPU_BEHAV_FAVOUR_SECURITY;
    uint8_t safe_cache = spapr_get_cap(spapr, SPAPR_CAP_CFPC);
    uint8_t safe_bounds_check = spapr_get_cap(spapr, SPAPR_CAP_SBBC);
    uint8_t safe_indirect_branch = spapr_get_cap(spapr, SPAPR_CAP_IBS);
    uint8_t count_cache_flush_assist = spapr_get_cap(spapr,
                                                     SPAPR_CAP_CCF_ASSIST);

    switch (safe_cache) {
    case SPAPR_CAP_WORKAROUND:
        characteristics |= H_CPU_CHAR_L1D_FLUSH_ORI30;
        characteristics |= H_CPU_CHAR_L1D_FLUSH_TRIG2;
        characteristics |= H_CPU_CHAR_L1D_THREAD_PRIV;
        behaviour |= H_CPU_BEHAV_L1D_FLUSH_PR;
        break;
    case SPAPR_CAP_FIXED:
        behaviour |= H_CPU_BEHAV_NO_L1D_FLUSH_ENTRY;
        behaviour |= H_CPU_BEHAV_NO_L1D_FLUSH_UACCESS;
        break;
    default: /* broken */
        assert(safe_cache == SPAPR_CAP_BROKEN);
        behaviour |= H_CPU_BEHAV_L1D_FLUSH_PR;
        break;
    }

    switch (safe_bounds_check) {
    case SPAPR_CAP_WORKAROUND:
        characteristics |= H_CPU_CHAR_SPEC_BAR_ORI31;
        behaviour |= H_CPU_BEHAV_BNDS_CHK_SPEC_BAR;
        break;
    case SPAPR_CAP_FIXED:
        break;
    default: /* broken */
        assert(safe_bounds_check == SPAPR_CAP_BROKEN);
        behaviour |= H_CPU_BEHAV_BNDS_CHK_SPEC_BAR;
        break;
    }

    switch (safe_indirect_branch) {
    case SPAPR_CAP_FIXED_NA:
        break;
    case SPAPR_CAP_FIXED_CCD:
        characteristics |= H_CPU_CHAR_CACHE_COUNT_DIS;
        break;
    case SPAPR_CAP_FIXED_IBS:
        characteristics |= H_CPU_CHAR_BCCTRL_SERIALISED;
        break;
    case SPAPR_CAP_WORKAROUND:
        behaviour |= H_CPU_BEHAV_FLUSH_COUNT_CACHE;
        if (count_cache_flush_assist) {
            characteristics |= H_CPU_CHAR_BCCTR_FLUSH_ASSIST;
        }
        break;
    default: /* broken */
        assert(safe_indirect_branch == SPAPR_CAP_BROKEN);
        break;
    }

    args[0] = characteristics;
    args[1] = behaviour;
    return H_SUCCESS;
}

static target_ulong h_update_dt(PowerPCCPU *cpu, SpaprMachineState *spapr,
                                target_ulong opcode, target_ulong *args)
{
    target_ulong dt = ppc64_phys_to_real(args[0]);
    struct fdt_header hdr = { 0 };
    unsigned cb;
    SpaprMachineClass *smc = SPAPR_MACHINE_GET_CLASS(spapr);
    void *fdt;

    cpu_physical_memory_read(dt, &hdr, sizeof(hdr));
    cb = fdt32_to_cpu(hdr.totalsize);

    if (!smc->update_dt_enabled) {
        return H_SUCCESS;
    }

    /* Check that the fdt did not grow out of proportion */
    if (cb > spapr->fdt_initial_size * 2) {
        trace_spapr_update_dt_failed_size(spapr->fdt_initial_size, cb,
                                          fdt32_to_cpu(hdr.magic));
        return H_PARAMETER;
    }

    fdt = g_malloc0(cb);
    cpu_physical_memory_read(dt, fdt, cb);

    /* Check the fdt consistency */
    if (fdt_check_full(fdt, cb)) {
        trace_spapr_update_dt_failed_check(spapr->fdt_initial_size, cb,
                                           fdt32_to_cpu(hdr.magic));
        return H_PARAMETER;
    }

    g_free(spapr->fdt_blob);
    spapr->fdt_size = cb;
    spapr->fdt_blob = fdt;
    trace_spapr_update_dt(cb);

    return H_SUCCESS;
}

static spapr_hcall_fn papr_hypercall_table[(MAX_HCALL_OPCODE / 4) + 1];
static spapr_hcall_fn kvmppc_hypercall_table[KVMPPC_HCALL_MAX - KVMPPC_HCALL_BASE + 1];
static spapr_hcall_fn svm_hypercall_table[(SVM_HCALL_MAX - SVM_HCALL_BASE) / 4 + 1];

void spapr_register_hypercall(target_ulong opcode, spapr_hcall_fn fn)
{
    spapr_hcall_fn *slot;

    if (opcode <= MAX_HCALL_OPCODE) {
        assert((opcode & 0x3) == 0);

        slot = &papr_hypercall_table[opcode / 4];
    } else if (opcode >= SVM_HCALL_BASE && opcode <= SVM_HCALL_MAX) {
        /* we only have SVM-related hcall numbers assigned in multiples of 4 */
        assert((opcode & 0x3) == 0);

        slot = &svm_hypercall_table[(opcode - SVM_HCALL_BASE) / 4];
    } else {
        assert((opcode >= KVMPPC_HCALL_BASE) && (opcode <= KVMPPC_HCALL_MAX));

        slot = &kvmppc_hypercall_table[opcode - KVMPPC_HCALL_BASE];
    }

    assert(!(*slot));
    *slot = fn;
}

void spapr_unregister_hypercall(target_ulong opcode)
{
    spapr_hcall_fn *slot;

    if (opcode <= MAX_HCALL_OPCODE) {
        assert((opcode & 0x3) == 0);

        slot = &papr_hypercall_table[opcode / 4];
    } else if (opcode >= SVM_HCALL_BASE && opcode <= SVM_HCALL_MAX) {
        /* we only have SVM-related hcall numbers assigned in multiples of 4 */
        assert((opcode & 0x3) == 0);

        slot = &svm_hypercall_table[(opcode - SVM_HCALL_BASE) / 4];
    } else {
        assert((opcode >= KVMPPC_HCALL_BASE) && (opcode <= KVMPPC_HCALL_MAX));

        slot = &kvmppc_hypercall_table[opcode - KVMPPC_HCALL_BASE];
    }

    *slot = NULL;
}

/* FW860 429f80/429f2c/42a14c all resolve dst (page, mode 0) and src
 * (page, mode 4) and then copy whole pages with 6ef3e0/6ef144/6ef514.
 * Restrict to disjoint, page-aligned private ordinary RAM. Tagged pages are
 * supported only for the whole-page TA-mode Sm+10 LQ/STQ path below. */
static bool powervm_sm_page_copy(SpaprMachineState *spapr, PowerPCCPU *cpu,
                              uint64_t dst, uint64_t src, uint64_t len,
                              const char *what, bool tagged_quad_copy)
{
    RamQuadTags *tags = MACHINE(spapr)->ram->ram_block->quad_tags;
    uint8_t bytes[4096];
    unsigned stags = 0, dtags = 0;
    const char *refused = !tags ? "no-tags" :
        !len || len > sizeof(bytes) ? "bad-len" :
        ((dst | src) & 4095) ? "unaligned" :
        dst == src ? "same-page" :
        !powervm_fixed_ram_page(spapr, dst) ? "dst-not-ram" :
        !powervm_fixed_ram_page(spapr, src) ? "src-not-ram" :
        powervm_shared_page_busy(spapr, dst) ? "dst-shared" :
        powervm_shared_page_busy(spapr, src) ? "src-shared" : NULL;

    if (refused) {
        qemu_log_mask(LOG_POWERVM, "POWERVM %s refused reason=%s nip=%" PRIx64
                      " src=%" PRIx64 " dst=%" PRIx64 " len=%" PRIu64 "\n",
                      what, refused, (uint64_t)cpu->env.nip, src, dst, len);
        return false;
    }
    for (unsigned off = 0; off < 4096; off += 16) {
        stags += ram_quad_tags_get(tags, src + off);
        dtags += ram_quad_tags_get(tags, dst + off);
    }
    qemu_log_mask(LOG_POWERVM, "POWERVM %s nip=%" PRIx64 " src=%" PRIx64
                  " dst=%" PRIx64 " source_tags=%u dest_tags=%u\n",
                  what, (uint64_t)cpu->env.nip, src, dst, stags, dtags);
    /* For the whole-page Sm+10 path, FW860's PowerVM dispatch requires
     * saved TA (0702:c74), and 6ef568/56c executes adjacent LQ/STQ pairs.
     * In TA mode LQ takes the source tag into XER and STQ stores that tag.
     * Do not infer the tag behavior of the other services or partial copies. */
    bool copy_tags = tagged_quad_copy && len == 4096 &&
                     (cpu->env.msr & (UINT64_C(1) << MSR_TAG));
    if ((stags || dtags) && !copy_tags) {
        qemu_log_mask(LOG_POWERVM, "POWERVM %s refused reason=tagged-page\n", what);
        return false;
    }
    if (address_space_read(&address_space_memory, src, MEMTXATTRS_UNSPECIFIED,
                           bytes, len) != MEMTX_OK ||
        address_space_write(&address_space_memory, dst, MEMTXATTRS_UNSPECIFIED,
                            bytes, len) != MEMTX_OK) {
        return false;
    }
    if (copy_tags && stags) {
        /* Only one vCPU is admitted by the media model. Tracking a new page
         * requires invalidating all fast writable aliases before setting tags. */
        if (ram_quad_tags_track(tags, dst)) {
            tlb_flush(CPU(cpu));
        }
        ram_quad_tags_copy(tags, dst, src, len);
        qemu_log_mask(LOG_POWERVM, "POWERVM %s copied-quad-tags=%u\n", what, stags);
    }
    return true;
}

/* FW860 6ef1d8/1dc: whole aligned quads use LQ/STQ. Limit to one
 * disjoint private page per operand and the single-vCPU TA-mode model. */
static bool powervm_sm_quad_copy(SpaprMachineState *spapr, PowerPCCPU *cpu,
                              uint64_t dst, uint64_t src, uint64_t len)
{
    RamQuadTags *tags = MACHINE(spapr)->ram->ram_block->quad_tags;
    uint64_t dp = dst & ~UINT64_C(4095), sp = src & ~UINT64_C(4095);
    uint8_t bytes[4096];
    if (!tags || !(cpu->env.msr & (UINT64_C(1) << MSR_TAG)) ||
        MACHINE(spapr)->smp.max_cpus != 1 || !len || ((dst | src | len) & 15) ||
        len > 4096 - (dst & 4095) || len > 4096 - (src & 4095) || dp == sp ||
        !powervm_fixed_ram_page(spapr, dp) || !powervm_fixed_ram_page(spapr, sp) ||
        powervm_shared_page_busy(spapr, dp) || powervm_shared_page_busy(spapr, sp)) {
        return false;
    }
    unsigned tagged = 0;
    for (uint64_t off = 0; off < len; off += 16) {
        tagged += ram_quad_tags_get(tags, src + off);
    }
    if (address_space_read(&address_space_memory, src, MEMTXATTRS_UNSPECIFIED,
                           bytes, len) != MEMTX_OK ||
        address_space_write(&address_space_memory, dst, MEMTXATTRS_UNSPECIFIED,
                            bytes, len) != MEMTX_OK) {
        return false;
    }
    if (tagged) {
        if (ram_quad_tags_track(tags, dst)) {
            tlb_flush(CPU(cpu));
        }
        ram_quad_tags_copy(tags, dst, src, len);
    }
    qemu_log_mask(LOG_POWERVM, "POWERVM sm-quad-copy src=%" PRIx64 " dst=%" PRIx64
                  " len=%" PRIu64 " copied-quad-tags=%u\n", src, dst, len, tagged);
    return true;
}

/* FW860 4a9cc8: extract the page's eight 32-bit MSB-first tag masks into
 * record bytes +3..+6 and OR 8 into byte +7 for nonzero masks. Callers must
 * validate private, disjoint RAM and TA context first. */
static bool powervm_sm_extract_records(RamQuadTags *tags, uint64_t dst,
                                    uint64_t src, unsigned *nonzero)
{
    *nonzero = 0;
    for (unsigned i = 0; i < 8; ++i) {
        uint32_t bitmap = ram_quad_tags_read32(tags, src + 512 * i);
        if (bitmap) {
            uint8_t bytes[4], flag;
            uint64_t record = dst + 8 * i;
            stl_be_p(bytes, bitmap);
            if (address_space_read(&address_space_memory, record + 7,
                                   MEMTXATTRS_UNSPECIFIED, &flag, 1) != MEMTX_OK ||
                address_space_write(&address_space_memory, record + 3,
                                    MEMTXATTRS_UNSPECIFIED, bytes, 4) != MEMTX_OK) {
                return false;
            }
            flag |= 8;
            if (address_space_write(&address_space_memory, record + 7,
                                    MEMTXATTRS_UNSPECIFIED, &flag, 1) != MEMTX_OK) {
                return false;
            }
            ++*nonzero;
        }
    }
    return true;
}

/* FW860 Sm+1f (42b838 -> 450b14) and Sm+20 (42b95c -> 450dc8):
 * Translates result (512B), records (64B), page (4096B) — result and records
 * need not be 4K-aligned.
 * Sm+1f flags: bit 0 copies records & sector tails to result (with bit 1 also
 * extracting page quad tags via 4a9dec first); bit 2 stamps page tails and
 * result[0]/result[0x1f8] with nonzero stamp (450adc). Bits 0 and 2 may be
 * combined (e.g. flags 5 or 7).
 * Sm+20 flags: restores records & sector tails from result; bit 1 saves
 * replaced tails to result+0x88; bit 0 restores quad tags from flagged record
 * bitmaps (450ff0 -> 4a9bf8). */
static bool powervm_sm_swizzle_scoped(SpaprMachineState *spapr, PowerPCCPU *cpu,
                                     uint64_t result, uint64_t records,
                                     uint64_t page, uint64_t stamp, uint64_t flags,
                                     bool restore)
{
    RamQuadTags *tags = MACHINE(spapr)->ram->ram_block->quad_tags;
    const uint64_t p[3] = { result, records, page };
    const uint64_t len[3] = { 512, 64, 4096 };
    uint8_t r[64], tails[8][8];
    unsigned extracted = 0;

    if (!tags || !(cpu->env.msr & (UINT64_C(1) << MSR_TAG)) ||
        MACHINE(spapr)->smp.max_cpus != 1 ||
        (restore ? (flags & ~UINT64_C(3)) : (flags & ~UINT64_C(7))) ||
        (!restore && (flags & 4) && !stamp) ||
        (result & 7) || (records & 7) || (page & 4095)) {
        return false;
    }
    for (unsigned i = 0; i < 3; i++) {
        uint64_t first = p[i] & ~UINT64_C(4095);
        uint64_t last = (p[i] + len[i] - 1) & ~UINT64_C(4095);
        if (!powervm_fixed_ram_page(spapr, first) ||
            powervm_shared_page_busy(spapr, first) ||
            (last != first && (!powervm_fixed_ram_page(spapr, last) ||
                               powervm_shared_page_busy(spapr, last)))) {
            return false;
        }
        for (unsigned j = i + 1; j < 3; j++) {
            if (p[i] < p[j] + len[j] && p[j] < p[i] + len[i]) {
                return false;
            }
        }
    }
    if (restore) {
        uint8_t saved[128];
        if (address_space_read(&address_space_memory, result + 8,
                               MEMTXATTRS_UNSPECIFIED, saved, sizeof(saved)) != MEMTX_OK) {
            return false;
        }
        if (flags & 2) {
            for (unsigned i = 0; i < 8; i++) {
                if (address_space_read(&address_space_memory, page + 0x1f8 + 0x200 * i,
                                       MEMTXATTRS_UNSPECIFIED, tails[i], 8) != MEMTX_OK ||
                    address_space_write(&address_space_memory, result + 0x88 + 8 * i,
                                        MEMTXATTRS_UNSPECIFIED, tails[i], 8) != MEMTX_OK) {
                    return false;
                }
            }
        }
        for (unsigned i = 0; i < 8; i++) {
            if (address_space_write(&address_space_memory, page + 0x1f8 + 0x200 * i,
                                    MEMTXATTRS_UNSPECIFIED, saved + 64 + 8 * i, 8) != MEMTX_OK ||
                address_space_write(&address_space_memory, records + 8 * i,
                                    MEMTXATTRS_UNSPECIFIED, saved + 8 * i, 8) != MEMTX_OK) {
                return false;
            }
        }
        /* 450ff0 -> 4a9bf8: for each flagged record, set its MSB-first
         * bitmap's selected quads, preserving quad data and other tags. */
        if (flags & 1) {
            for (unsigned i = 0; i < 8; i++) {
                uint32_t mask = (saved[8 * i + 7] & 8) ?
                                ldl_be_p(saved + 8 * i + 3) : 0;
                if (mask && ram_quad_tags_track(tags, page)) {
                    tlb_flush(CPU(cpu));
                }
                for (unsigned q = 0; q < 32; q++) {
                    if (mask & (UINT32_C(1) << (31 - q))) {
                        uint8_t quad[16];
                        uint64_t pa = page + 512 * i + 16 * q;
                        if (address_space_read(&address_space_memory, pa,
                                               MEMTXATTRS_UNSPECIFIED, quad, 16) != MEMTX_OK ||
                            address_space_write(&address_space_memory, pa,
                                                MEMTXATTRS_UNSPECIFIED, quad, 16) != MEMTX_OK) {
                            return false;
                        }
                        ram_quad_tags_set(tags, pa);
                    }
                }
            }
        }
        return true;
    }
    if (flags & 1) {
        if (((flags & 2) && !powervm_sm_extract_records(tags, records, page, &extracted)) ||
            address_space_read(&address_space_memory, records, MEMTXATTRS_UNSPECIFIED,
                               r, sizeof(r)) != MEMTX_OK) {
            return false;
        }
        for (unsigned i = 0; i < 8; i++) {
            if (address_space_read(&address_space_memory, page + 0x1f8 + 0x200 * i,
                                   MEMTXATTRS_UNSPECIFIED, tails[i], 8) != MEMTX_OK) {
                return false;
            }
        }
        for (unsigned i = 0; i < 8; i++) {
            if (address_space_write(&address_space_memory, result + 8 + 8 * i,
                                    MEMTXATTRS_UNSPECIFIED, r + 8 * i, 8) != MEMTX_OK ||
                address_space_write(&address_space_memory, result + 0x48 + 8 * i,
                                    MEMTXATTRS_UNSPECIFIED, tails[i], 8) != MEMTX_OK) {
                return false;
            }
        }
    }
    if (flags & 4) {
        uint8_t value[8];
        stq_be_p(value, stamp);
        for (unsigned i = 0; i < 8; i++) {
            if (address_space_write(&address_space_memory, page + 0x1f8 + 0x200 * i,
                                    MEMTXATTRS_UNSPECIFIED, value, 8) != MEMTX_OK) {
                return false;
            }
        }
        if (address_space_write(&address_space_memory, result,
                                MEMTXATTRS_UNSPECIFIED, value, 8) != MEMTX_OK ||
            address_space_write(&address_space_memory, result + 0x1f8,
                                MEMTXATTRS_UNSPECIFIED, value, 8) != MEMTX_OK) {
            return false;
        }
    }
    qemu_log_mask(LOG_POWERVM, "POWERVM sm-swizzle result=%" PRIx64
                  " records=%" PRIx64 " page=%" PRIx64 " flags=%" PRIx64
                  " extracted=%u\n", result, records, page, flags, extracted);
    return true;
}

/* FW860 426f54 -> HvPageTable 4a9edc: scoped clear-reference, control
 * nibble 3 (no callback). Dynamic ownership must match the live raw HPTE;
 * do not infer a valid owner from the index or a previous free-lane receipt. */
static bool powervm_hpt_clear_reference(SpaprMachineState *spapr, PowerPCCPU *cpu,
                                      uint64_t slot, uint64_t value, uint64_t ctl)
{
    if (value || (ctl != UINT64_C(0x0000030000000000) &&
                  ctl != UINT64_C(0x0000030040000000)) ||
        slot >= (UINT64_C(1) << spapr->htab_shift) / HASH_PTE_SIZE_64) {
        return false;
    }
    const uint8_t *hp = spapr->htab + slot * HASH_PTE_SIZE_64;
    uint64_t v = ldq_be_p(hp) & ~HPTE64_V_HPTE_DIRTY;
    uint64_t r = ldq_be_p(hp + 8), vpn = powervm_media_vpn4k(slot, v);
    const PowerVMMediaPage *owner = powervm_media_page_vpn(cpu, vpn);
    if (!owner || !owner->dynamic || owner->slot != slot ||
        !powervm_media_page_domain(cpu, owner) ||
        !(v & HPTE64_V_VALID) || (v & (HPTE64_V_SSIZE | HPTE64_V_LARGE)) ||
        (v >> 60) ||
        (v & ~(HPTE64_V_AVPN | HPTE64_V_VALID | HPTE64_V_SECONDARY |
               UINT64_C(0x08))) ||
        !powervm_media_ordinary_av(v) ||
        !powervm_fixed_ram_page(spapr, owner->real) ||
        powervm_shared_page_busy(spapr, owner->real)) {
        return false;
    }
    if ((r & POWERVM_RPN_MASK) != owner->real) {
        return false;
    }
    if (r & HPTE64_R_R) {
        spapr_store_hpte(cpu, slot, v | HPTE64_V_HPTE_DIRTY, r & ~HPTE64_R_R);
        /* Control 3 skips the FW860 callback. Leave cached translations
         * intact; an independently justified invalidation is not implied. */
    }
    qemu_log_mask(LOG_POWERVM, "POWERVM hpt-reference slot=%" PRIx64 " vpn=%" PRIx64
                  " old-r=%" PRIx64 " new-r=%" PRIx64 "\n",
                  slot, vpn, r, (uint64_t)(r & ~HPTE64_R_R));
    return true;
}

/* FW860 6ef144: equal quad offsets and a length below 16 use LSWX/STSWX,
 * not LQ/STQ. Admit the observed eight-byte in-page private-RAM form; tagged
 * operands remain refused pending a separate string-load/store tag check. */
static bool powervm_sm_short_copy(SpaprMachineState *spapr, uint64_t dst,
                               uint64_t src, uint64_t len)
{
    RamQuadTags *tags = MACHINE(spapr)->ram->ram_block->quad_tags;
    uint64_t dp = dst & ~UINT64_C(4095), sp = src & ~UINT64_C(4095);
    uint8_t bytes[8];
    if (!tags || len != sizeof(bytes) || ((dst | src) & 7) ||
        ((dst ^ src) & 15) || dp == sp ||
        !powervm_fixed_ram_page(spapr, dp) || !powervm_fixed_ram_page(spapr, sp) ||
        powervm_shared_page_busy(spapr, dp) || powervm_shared_page_busy(spapr, sp) ||
        ram_quad_tags_get(tags, dst & ~UINT64_C(15)) ||
        ram_quad_tags_get(tags, src & ~UINT64_C(15))) {
        return false;
    }
    if (address_space_read(&address_space_memory, src, MEMTXATTRS_UNSPECIFIED,
                           bytes, len) != MEMTX_OK ||
        address_space_write(&address_space_memory, dst, MEMTXATTRS_UNSPECIFIED,
                            bytes, len) != MEMTX_OK) {
        return false;
    }
    qemu_log_mask(LOG_POWERVM, "POWERVM sm-short-copy src=%" PRIx64 " dst=%" PRIx64
                  " len=%" PRIu64 "\n", src, dst, len);
    return true;
}


static target_ulong spapr_hypercall_impl(PowerPCCPU *cpu, target_ulong opcode,
                                        target_ulong *args);

target_ulong spapr_hypercall(PowerPCCPU *cpu, target_ulong opcode,
                             target_ulong *args)
{
    target_ulong ret;

    /* PowerVM research: full hcall logging (token + 8 args + ret).
     * Enable with: -d powervm  (with -D file to capture) */
    if (qemu_loglevel_mask(LOG_POWERVM)) {
        qemu_log("POWERVM hcall in  token=0x%016"PRIx64" r0=0x%016"PRIx64
                 " args: %016"PRIx64" %016"PRIx64" %016"PRIx64" %016"PRIx64
                 " %016"PRIx64" %016"PRIx64" %016"PRIx64" %016"PRIx64" nip=%016"PRIx64"\n",
                 (uint64_t)opcode, (uint64_t)cpu->env.gpr[0],
                 (uint64_t)args[0], (uint64_t)args[1],
                 (uint64_t)args[2], (uint64_t)args[3],
                 (uint64_t)args[4], (uint64_t)args[5],
                 (uint64_t)args[6], (uint64_t)args[7], (uint64_t)cpu->env.nip);
    }

    ret = spapr_hypercall_impl(cpu, opcode, args);

    if (qemu_loglevel_mask(LOG_POWERVM)) {
        qemu_log("POWERVM hcall out token=0x%016"PRIx64" ret=0x%016"PRIx64
                 " (%lld)\n",
                 (uint64_t)opcode, (uint64_t)ret, (long long)ret);
    }
    return ret;
}

static target_ulong spapr_hypercall_impl(PowerPCCPU *cpu, target_ulong opcode,
                                        target_ulong *args)
{
    SpaprMachineState *spapr = SPAPR_MACHINE(qdev_get_machine());

    if ((opcode <= MAX_HCALL_OPCODE)
        && ((opcode & 0x3) == 0)) {
        spapr_hcall_fn fn = papr_hypercall_table[opcode / 4];

        if (fn) {
            return fn(cpu, spapr, opcode, args);
        }
    } else if ((opcode >= SVM_HCALL_BASE) &&
               (opcode <= SVM_HCALL_MAX)) {
        spapr_hcall_fn fn = svm_hypercall_table[(opcode - SVM_HCALL_BASE) / 4];

        if (fn) {
            return fn(cpu, spapr, opcode, args);
        }
    } else if ((opcode >= KVMPPC_HCALL_BASE) &&
               (opcode <= KVMPPC_HCALL_MAX)) {
        spapr_hcall_fn fn = kvmppc_hypercall_table[opcode - KVMPPC_HCALL_BASE];

        if (fn) {
            return fn(cpu, spapr, opcode, args);
        }
    }

    /* PowerVM private class-7 function 0x27, exact token 0x8007000000000027.
     * FW860's class-7 bound byte (0x27 at 0x4487) defines selectors
     * 0x00..0x26 only; the out-of-range branch 0x6b5494 computes r3 with
     * `orc r3,r3,r3` and stores nothing.  This is that branch's answer, not
     * a service result: no argument register is read, no guest memory is
     * written, and only the architectural syscall return register changes.
     * The LP5 media profile models this same FW860 rejection: native POWER8
     * returned UINT64_MAX with r4=1 for both recorded argument vectors.
     * Do not extend this to other firmware profiles or other selectors. */
    if (spapr->powervm_load_source) {
        MachineState *ms = MACHINE(spapr);
        uint64_t chunks = ms->ram_size >> 28;
        switch (opcode) {
        case UINT64_C(0x8007000000000027): /* FW860 class-7 out-of-range selector */
            return (target_ulong)-1;
        case UINT64_C(0x8000000000000050): /* affinity descriptor qword count */
            args[0] = 5;
            return 0;
        case UINT64_C(0x800300000000000f): /* event router slot assignment */
            if (args[0] < 8 && args[1] == 0) {
                spapr->powervm_event_routes[args[0]] = args[1];
                return 0;
            }
            break;
        case UINT64_C(0x8002000000000007): /* physical processors, Cur/Init/Max */
            if (args[0] == 5 && args[1] <= 2) {
                return ms->smp.cpus; /* fixed one-processor profile */
            }
            break;
        case UINT64_C(0x8002000000000009): /* partition memory chunks */
            if (args[0] == 5 && args[1] <= 3) {
                return chunks;
            }
            break;
        case UINT64_C(0x800200000000001c): /* min runtime chunks */
            if (args[0] == 5) {
                return spapr->powervm_binding.runtime_set ?
                    spapr->powervm_binding.min_runtime_chunks : chunks;
            }
            break;
        case UINT64_C(0x800200000000001d): /* FW860 2fe73c: clamp to min/current */
            /* Dedicated memory, fixed allocation: both ends equal chunks. */
            spapr->powervm_binding.min_runtime_chunks = chunks;
            spapr->powervm_binding.runtime_set = true;
            return chunks;
        case UINT64_C(0x800200000000002b): /* FW860 3aef58: returns 0 */
            return 0;
        case UINT64_C(0x8002000000000037): { /* FW860 283b78 -> 2ff6e8: HvSplparDials */
            uint64_t len = args[1];
            uint64_t pa = args[0] ^ (UINT64_C(1) << 63);
            uint8_t buf[68];
            uint32_t ver, words;
            if (len < 4) {
                return UINT64_C(0xfffffffd00000101);
            }
            if (!(args[0] & (UINT64_C(1) << 63)) || pa > ms->ram_size ||
                len > ms->ram_size - pa ||
                address_space_read(&address_space_memory, pa,
                                   MEMTXATTRS_UNSPECIFIED, buf, 4) != MEMTX_OK) {
                return UINT64_C(0xfffffffd00000100);
            }
            ver = ldl_be_p(buf);
            if (ver == 1) {
                if (len < 48) {
                    return UINT64_C(0xfffffffd00000101);
                }
                words = 12;
            } else if (ver == 2) {
                if (len < 64) {
                    return UINT64_C(0xfffffffd00000101);
                }
                words = 16;
            } else if (ver == 3) {
                if (len < 68) {
                    return UINT64_C(0xfffffffd00000101);
                }
                words = 17;
            } else {
                return UINT64_C(0xfffffffc00000001);
            }
            uint32_t cpus = ms->smp.cpus;
            uint32_t cap = cpus * 100;
            uint32_t mem_mb = ms->ram_size >> 20;
            memset(buf, 0, sizeof(buf));
            stl_be_p(buf + 0x00, ver);
            stl_be_p(buf + 0x04, 1);
            stl_be_p(buf + 0x08, 100);   /* dedicated capacity increment */
            stl_be_p(buf + 0x0c, 1);     /* partition count */
            stl_be_p(buf + 0x10, cap);   /* min capacity */
            stl_be_p(buf + 0x14, 100);   /* min capacity per VP */
            stl_be_p(buf + 0x18, mem_mb);/* min memory (MiB) */
            stl_be_p(buf + 0x1c, cpus);  /* min VPs */
            stl_be_p(buf + 0x20, cap);   /* max capacity */
            stl_be_p(buf + 0x24, cpus);  /* max system/pool procs */
            stl_be_p(buf + 0x28, 1);     /* SMT threads per core */
            if (ver >= 2) {
                stl_be_p(buf + 0x2c, cap);    /* cur capacity */
                stl_be_p(buf + 0x30, mem_mb); /* cur memory (MiB) */
                stl_be_p(buf + 0x34, cpus);   /* cur VPs */
                stl_be_p(buf + 0x38, 0);      /* dedicated: 0 */
            }
            if (ver >= 3) {
                stl_be_p(buf + 0x3c, 0);      /* donation disabled */
                stl_be_p(buf + 0x40, 0);
            }
            if (address_space_write(&address_space_memory, pa,
                                    MEMTXATTRS_UNSPECIFIED, buf,
                                    words * 4) != MEMTX_OK) {
                return UINT64_C(0xfffffffd00000100);
            }
            return 0;
        }
        case UINT64_C(0x800700000000000b): /* first 64 bits of LP access map */
            if (args[0] == 5 && !args[1] && chunks && chunks <= 64 && powervm_ordinary_extent(spapr)) {
                return UINT64_MAX << (64 - chunks);
            }
            break;
        case UINT64_C(0x8004000000000013): /* FW860 4426f0: current partition size query */
            if (args[0] == ms->ram_size >> 12) {
                return (1ULL << spapr->htab_shift) >> 12;
            }
            break;
        case UINT64_C(0x8000000000000009): /* SRC telemetry only */
            powervm_media_report_src(spapr, args[0]);
            break; /* Preserve unsupported return for the rest of Base+09. */
        case UINT64_C(0x8000000000000039): /* FW860 3add2c: cede VP */
            /* The firmware wrapper discards the guest arguments and invokes
             * its scheduler with mode 2, enabling external interrupts in
             * the saved MSR. Use the existing pSeries cede path: pending
             * work continues immediately; otherwise TCG sleeps until a real
             * interrupt or prod. No synthetic wakeup is generated. */
            return h_cede(cpu, spapr, opcode, args);
        case UINT64_C(0x800000000000003f): { /* FW860 3af09c: get SP TOD */
            if (args[0] == 5) {
                int64_t usec = g_get_real_time() - INT64_C(946684800000000);
                uint64_t tod = UINT64_C(0x8000000000000000) +
                               ((uint64_t)(usec > 0 ? usec : 0) << 12);
                args[0] = 0; /* r4 = status 0, r3 = 64-bit PowerVM TOD */
                return tod;
            }
            break;
        }
        case UINT64_C(0x8000000000000040): { /* FW860 3af164: set system TOD */
            if (args[0] == 5) {
                if (args[1] > UINT64_C(0xfd92466940000000)) {
                    return (target_ulong)-186;
                }
                return 0;
            }
            break;
        }
        case UINT64_C(0x800000000000003e): { /* reaffirm current VP */
            ICPState *icp = powervm_media_idle_member(spapr, cpu);
            if (args[0] == 0x232d && args[1] == 1 && icp) {
                /* BQL held. Recheck eligibility, do not inject an event. */
                icp_resend(icp);
                ppc_maybe_interrupt(&cpu->env);
                qemu_log_mask(LOG_POWERVM, "POWERVM vp-reaffirm vcpu=%d members=%016" PRIx64
                              " sources=%u xirr=%08x mfrr=%02x\n", cpu->vcpu_id,
                              spapr->powervm_media_active_vps, spapr->ics->nr_irqs,
                              icp->xirr, icp->mfrr);
                return 0;
            }
            break;
        }
        case UINT64_C(0x8000000000000030): { /* FW860 38748c: priority */
            ICPState *icp = powervm_media_idle_member(spapr, cpu);
            if ((spapr->powervm_mf.continued ||
                 spapr->powervm_event_stack[POWERVM_MF_QUEUE].irq_configured) &&
                (args[0] < 12 || args[0] == 0xff) &&
                (icp = powervm_mf_icp(spapr, cpu))) {
                icp_set_cppr(icp, args[0]);
                return 0;
            }
            if (args[0] == 0xff && icp) {
                uint8_t old_cppr = icp->xirr >> 24;
                /* No source to present; xics_pnv.c implements the byte
                 * store at ICP+4 (387f14) by setting actual CPPR. */
                icp_set_cppr(icp, args[0]);
                qemu_log_mask(LOG_POWERVM, "POWERVM vp-priority old=%02x new=%02x"
                              " xisr=%06x mfrr=%02x\n", old_cppr, icp->xirr >> 24,
                              icp->xirr & 0xffffff, icp->mfrr);
                return 0;
            }
            break;
        }
        case UINT64_C(0x800000000000002f): /* EOI private XIRR */
            if (powervm_vio_irq_eoi(spapr, cpu, args[0]) ||
                powervm_mf_eoi(spapr, cpu, args[0])) {
                return 0;
            }
            break;
        case UINT64_C(0x8000000000000033): /* accept private XIRR, returned in r4 */
            if (args[0] == 0xff &&
                (powervm_vio_irq_accept(spapr, cpu, &args[0]) ||
                 powervm_mf_xirr(spapr, cpu, &args[0]))) {
                return 0;
            }
            break;
        case UINT64_C(0x8000000000000035): { /* route a virtual XISR */
            uint64_t i = args[0] - POWERVM_LPEVENT_XISR_BASE;
            if (powervm_vio_route(spapr, cpu, args[0], args[1], args[2])) {
                return 0;
            }
            /* FW860 3af6c4 -> 3277c0 -> 5f30d0, stores VP and priority
             * in the queue's interrupt route. Only the local primary
             * VP and the early priority range; no presentation yet. */
            if (i < spapr->powervm_media_queue_count && !args[1] &&
                (spapr->powervm_media_active_vps >> 63) && args[2] < 12) {
                spapr->powervm_event_stack[i].irq_priority = args[2];
                spapr->powervm_event_stack[i].irq_configured = true;
                qemu_log_mask(LOG_POWERVM, "POWERVM queue IRQ route queue=%" PRIu64
                              " priority=%" PRIu64 " server=0\n", i, args[2]);
                return 0;
            }
            break;
        }
        case UINT64_C(0x800300000000000a): /* SetLpEventStack */
            if (powervm_event_stack(spapr, cpu, args[0], args[1], args[2])) {
                return 0;
            }
            break;
        case UINT64_C(0x8003000000000007): /* source event-path instance */
        case UINT64_C(0x8003000000000008): /* target event-path instance */
            if (args[0] == POWERVM_MF_VSP &&
                (args[1] == POWERVM_MF_TYPE || args[1] == POWERVM_SESSION_TYPE)) {
                return spapr->powervm_mf.instance;
            }
            break;
        case UINT64_C(0x8003000000000014): /* FW860 5e94a0: allocateLpEvents */
            if (args[0] == POWERVM_MF_VSP && args[1] == POWERVM_SESSION_TYPE &&
                args[2] >= 56 && args[2] <= 288) {
                return 0;
            }
            break;
        case UINT64_C(0x8003000000000015): /* FW860 5e962c: deallocateLpEvents */
            if (args[0] == POWERVM_MF_VSP && args[1] == POWERVM_SESSION_TYPE) {
                return 0;
            }
            break;
        case UINT64_C(0x8003000000000005): { /* FW860 5e89f0 -> 5f2af0: dmaToSP */
            static uint8_t sp_dma[14][4096];
            uint64_t addr = args[0];
            uint32_t buf_id = (args[1] >> 16) & 0xffff;
            uint32_t off = args[1] & 0xffff;
            uint32_t len = args[2] & 0xffffffff;
            uint64_t dir = args[3]; /* 0 = LP->SP, 1 = SP->LP */
            hwaddr pa;
            if (buf_id >= 14 || len == 0 || off + len > 4096 || dir > 1 ||
                !powervm_mf_xlate(cpu, addr, &pa) ||
                !powervm_fixed_ram_page(spapr, pa & ~UINT64_C(4095))) {
                break;
            }
            if (dir == 0) {
                if (address_space_read(&address_space_memory, pa,
                        MEMTXATTRS_UNSPECIFIED, sp_dma[buf_id] + off, len) != MEMTX_OK) {
                    break;
                }
                char hex[97];
                unsigned show = MIN(len, 48u);
                for (unsigned i = 0; i < show; i++) {
                    snprintf(hex + i * 2, 3, "%02x", sp_dma[buf_id][off + i]);
                }
                hex[show * 2] = '\0';
                info_report("POWERVM dmaToSP LP->SP buf=%u off=%#x len=%#x data=%s",
                            buf_id, off, len, hex);
            } else {
                if (address_space_write(&address_space_memory, pa,
                        MEMTXATTRS_UNSPECIFIED, sp_dma[buf_id] + off, len) != MEMTX_OK) {
                    break;
                }
            }
            return 0;
        }
        case UINT64_C(0x8003000000000006): { /* GetOverflowLpEvents */
            uint8_t no_overflow = 0;
            if (args[0] < spapr->powervm_media_queue_count &&
                spapr->powervm_event_stack[args[0]].backing) {
                /* FW860 5f1768 clears the shared overflow byte when the
                 * backlog is empty. This device reserves before accepting
                 * and never puts an event on a separate backlog. */
                hwaddr header = spapr->powervm_queue_bank + 128 * args[0];
                if (address_space_write(&address_space_memory, header,
                        MEMTXATTRS_UNSPECIFIED, &no_overflow, 1) == MEMTX_OK) {
                    return 0;
                }
            }
            break;
        }
        case UINT64_C(0x800300000000000b): /* SignalLpEvent */
            if (powervm_mf_send(spapr, cpu, args[0], args[1])) {
                return 0;
            }
            break;
        case UINT64_C(0x8003000000000000): /* AckLpEvent */
            if (powervm_mf_reply_ack(spapr, cpu, args[0], args[1])) {
                return 0;
            }
            break;
        case UINT64_C(0x8000000000000046): /* register DTL; no delivery */
            if (powervm_register_dtl(spapr, cpu, args[0], args[1], args[2])) {
                return 0;
            }
            break;
        case UINT64_C(0x8000000000000036): /* mask/unmask vSCSI notification */
            if (powervm_vio_irq_mask(spapr, cpu, args[0], args[1])) {
                return 0;
            }
            break;
        case UINT64_C(0x8009000000000000): /* local vSCSI TCE pool geometry */
            if (powervm_vio_query_pool(spapr, args[0])) {
                return 0;
            }
            break;
        case UINT64_C(0x800900000000000c): /* class 9 bulk TCE update */
            if (spapr->powervm_media_vscsi && powervm_vio_put_bulk(spapr, cpu, args[0])) {
                args[0] = 0; /* no change to the partition's pinned-memory quota */
                return 0;
            }
            break;
        case UINT64_C(0x8009000000000025): /* class 9 invalidate TCEs */
            if (spapr->powervm_media_vscsi && !(args[1] & SPAPR_TCE_PAGE_MASK) &&
                powervm_vio_update_tces(spapr, cpu, args[0],
                                     args[1] >> SPAPR_TCE_PAGE_SHIFT,
                                     args[2], NULL)) {
                args[0] = 0;
                return 0;
            }
            break;
        case UINT64_C(0x800b000000000010): /* CRQ register */
        case UINT64_C(0x800b000000000011): /* CRQ send */
        case UINT64_C(0x800b000000000012): /* CRQ free */
            if (args[0] == POWERVM_LOAD_SOURCE_DRC && spapr->powervm_media_vscsi) {
                return powervm_vio_crq(spapr, cpu, opcode, args);
            }
            break;
        case UINT64_C(0x800b000000000003): /* FW860 610ee0: DRC -> VIO slot */
            if ((args[0] >> 32) == 0 && ((args[0] >> 28) & 0xf) == 3) {
                return args[0] & 0xffff;
            }
            return 0xffff;
        case UINT64_C(0x800b000000000017): /* FW860 60fea0: VSerial registerVTerm */
            if (spapr->powervm_load_source &&
                (args[0] >> 32) == 0 &&
                (args[0] & 0xffff0000U) == POWERVM_VSERIAL_DRC_BASE &&
                (args[0] & 0xffffU) < POWERVM_VSERIAL_COUNT) {
                unsigned vs = args[0] & 0xffffU;
                spapr->powervm_vserial[vs].registered = true;
                info_report("POWERVM VSerial[%u] register drc=%#" PRIx64
                            " partner_lp=%#" PRIx64 " partner_drc=%#" PRIx64,
                            vs, args[0], args[1] & 0xffff, args[2]);
                return 0;
            }
            break;
        case UINT64_C(0x800b000000000018): /* FW860 60ffa0: VSerial freeVTerm */
            if (spapr->powervm_load_source &&
                (args[0] >> 32) == 0 &&
                (args[0] & 0xffff0000U) == POWERVM_VSERIAL_DRC_BASE &&
                (args[0] & 0xffffU) < POWERVM_VSERIAL_COUNT) {
                unsigned vs = args[0] & 0xffffU;
                spapr->powervm_vserial[vs].registered = false;
                info_report("POWERVM VSerial[%u] free drc=%#" PRIx64, vs, args[0]);
                return 0;
            }
            break;
        case UINT64_C(0x800b000000000019): { /* FW860 610068: VSerial write */
            uint64_t drc = args[0], addr = args[1], len = args[2];
            hwaddr pa;
            uint8_t buf[4096];
            if (!spapr->powervm_load_source || (drc >> 32) != 0 ||
                (drc & 0xffff0000U) != POWERVM_VSERIAL_DRC_BASE ||
                (drc & 0xffffU) >= POWERVM_VSERIAL_COUNT || len > 4096) {
                break;
            }
            unsigned vs = drc & 0xffffU;
            if (len == 0) {
                return 0;
            }
            if (!powervm_mf_xlate(cpu, addr, &pa) ||
                (pa & 4095) + len > 4096 ||
                !powervm_fixed_ram_page(spapr, pa & ~UINT64_C(4095)) ||
                address_space_read(&address_space_memory, pa,
                                   MEMTXATTRS_UNSPECIFIED, buf, len) != MEMTX_OK) {
                break;
            }
            if (spapr->powervm_vserial[vs].chr_inited) {
                qemu_chr_fe_write_all(&spapr->powervm_vserial[vs].chr, buf, len);
            }
            char hex[129], txt[65];
            unsigned show = MIN((unsigned)len, 64u);
            for (unsigned i = 0; i < show; i++) {
                snprintf(hex + i * 2, 3, "%02x", buf[i]);
                txt[i] = (buf[i] >= 0x20 && buf[i] < 0x7f) ? (char)buf[i] : '.';
            }
            hex[show * 2] = '\0';
            txt[show] = '\0';
            info_report("POWERVM VSerial[%u] TX len=%" PRIu64 " hex=%s txt=\"%s\"",
                        vs, len, hex, txt);
            return len;
        }
        case UINT64_C(0x800b00000000001b): { /* FW860 610288: VSerial read */
            uint64_t drc = args[0], addr = args[1], len = args[2];
            hwaddr pa;
            uint8_t buf[4096];
            if (!spapr->powervm_load_source || (drc >> 32) != 0 ||
                (drc & 0xffff0000U) != POWERVM_VSERIAL_DRC_BASE ||
                (drc & 0xffffU) >= POWERVM_VSERIAL_COUNT || len > 4096) {
                break;
            }
            unsigned vs = drc & 0xffffU;
            if (len == 0) {
                return 0;
            }
            if (!powervm_mf_xlate(cpu, addr, &pa) ||
                (pa & 4095) + len > 4096 ||
                !powervm_fixed_ram_page(spapr, pa & ~UINT64_C(4095))) {
                break;
            }
            uint64_t got = 0;
            while (got < len &&
                   spapr->powervm_vserial[vs].rx_tail != spapr->powervm_vserial[vs].rx_head) {
                buf[got++] = spapr->powervm_vserial[vs].rx_buf[spapr->powervm_vserial[vs].rx_tail];
                spapr->powervm_vserial[vs].rx_tail = (spapr->powervm_vserial[vs].rx_tail + 1) & 4095;
            }
            if (got && address_space_write(&address_space_memory, pa,
                                           MEMTXATTRS_UNSPECIFIED, buf, got) != MEMTX_OK) {
                break;
            }
            if (got && spapr->powervm_vserial[vs].chr_inited) {
                qemu_chr_fe_accept_input(&spapr->powervm_vserial[vs].chr);
            }
            if (got) {
                info_report("POWERVM VSerial[%u] RX len=%" PRIu64, vs, got);
            }
            return got;
        }
        case UINT64_C(0x800b00000000001d): /* FW860 610164: VSerial TX free space */
            if (spapr->powervm_load_source && (args[0] >> 32) == 0 &&
                (args[0] & 0xffff0000U) == POWERVM_VSERIAL_DRC_BASE &&
                (args[0] & 0xffffU) < POWERVM_VSERIAL_COUNT) {
                return 4096;
            }
            break;
        case UINT64_C(0x800b000000000001): /* read vSCSI/VSerial slot config */
            if (powervm_media_read_vscsi_slot(spapr, args[0], args[1])) {
                return 0;
            }
            /* FW860 6507b0..7cc: empty valid VIO slot returns 0xfffffffc000b0006. */
            if (spapr->powervm_load_source &&
                (args[0] < 0x20 ||
                 ((args[0] >> 32) == 0 && ((args[0] >> 28) & 0xf) == 3 &&
                  (args[0] & 0xffff) < 0x20))) {
                return UINT64_C(0xfffffffc000b0006);
            }
            break;
        case UINT64_C(0x800b000000000000): /* LP5 bank zero, 617198 / classb0/native.out */
            return 0x20;
        case UINT64_C(0x8002000000000000): /* FW860 281ba0, nonzero partition */
            return 5;
        case UINT64_C(0x8000000000000055): /* FW860 3b097c: six LP profile words */
            args[0] = UINT64_C(0x00ff000000ff00ff); /* LP5 base55 native receipt */
            memset(args + 1, 0, 5 * sizeof(*args));
            return 0;
        case UINT64_C(0x800000000000005b): /* FW860 3b1004, LP5 cpu0/8 */
            if (args[0] == 1 && (args[1] == 0 || args[1] == 8)) {
                bool present = !args[1];
                args[0] = args[1] = present ? 0 : UINT64_MAX;
                args[2] = args[3] = UINT64_MAX;
                return present ? 0 : UINT64_C(0xfffffffc00000002);
            }
            break;
        case UINT64_C(0x800700000000001e): { /* LP5 primary map, 42b668 */
            uint64_t pa = args[0] ^ (UINT64_C(1) << 63);
            if (!(pa & 4095) && pa < ms->ram_size) {
                return UINT64_C(0x80000000) | (pa >> 28);
            }
            break;
        }
        case UINT64_C(0x8000000000000052): { /* chunk token -> node record */
            const uint8_t b[20] = {[16]=255,[17]=255,[18]=255,[19]=255};
            uint64_t pa = args[1] ^ (UINT64_C(1) << 63);
            if ((args[0] & UINT64_C(0xfffffff0ffffffff)) == (UINT64_C(1) << 63) &&
                args[2] == sizeof(b) && !(pa & 3) && pa <= ms->ram_size - sizeof(b) &&
                address_space_write(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                                    b, sizeof(b)) == MEMTX_OK) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8000000000000051): { /* LP5 fixed affinity descriptor */
            const uint8_t b[40] = {0,0,0,1,255,255,255,255, 0,0,0,8,0,0,0,1,
                0,0,0,32,255,255,255,255, 0,0,0,32,0,0,0,0, 0,0,1,0,0,0,0,3};
            uint64_t pa = args[0] ^ (UINT64_C(1) << 63);
            /* power8_base51_write_extent_a5.out: five BE words, sixth unchanged. */
            if (args[1] == sizeof(b) && !(pa & 7) && pa <= ms->ram_size - sizeof(b) &&
                address_space_write(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                                    b, sizeof(b)) == MEMTX_OK) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8000000000000016): /* FW860 3adf70, LP5 configured pair */
            args[0] = args[1] = 0;
            return 0;
        case UINT64_C(0x800700000000000e): { /* FW860 42ab04, BE qword store */
            uint64_t pa = args[0] ^ (UINT64_C(1) << 63);
            uint8_t word[8];
            if ((pa & 7) || !powervm_fixed_ram_page(spapr, pa & ~UINT64_C(4095))) {
                break;
            }
            stq_be_p(word, args[1]);
            if (address_space_write(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                                    word, sizeof(word)) == MEMTX_OK) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8007000000000002): {
            /* FW860 429870: same-page resolve(mode 5), 4eec18 validates
             * accessible RAM and issues dcbf over its lines, then sync.
             * Like gen_dcbf(), use a load per line on coherent TCG RAM. */
            uint64_t ra = args[0] ^ (UINT64_C(1) << 63), len = args[1];
            uint32_t line = cpu->env.dcache_line_size;
            uint8_t val;
            if (!len || len > 4096 - (ra & 4095) || !line || (line & (line - 1)) || line > 4096 ||
                !powervm_fixed_ram_page(spapr, ra & ~UINT64_C(4095)) ||
                powervm_shared_page_busy(spapr, ra & ~UINT64_C(4095))) {
                break;
            }
            for (uint64_t p = ra & ~((uint64_t)line - 1); p < ra + len; p += line) {
                if (address_space_read(&address_space_memory, p, MEMTXATTRS_UNSPECIFIED, &val, 1) != MEMTX_OK) {
                    return H_FUNCTION;
                }
            }
            smp_mb();
            return 0;
        }
        case UINT64_C(0x800700000000000f): {
            /* FW860 429f80: one whole page, dst mode 0 / src mode 4,
             * copied by 6ef3e0. Tagged-page effects are not admitted here. */
            if (!(args[0] & args[1] & (UINT64_C(1) << 63))) {
                break;
            }
            if (powervm_sm_page_copy(spapr, cpu, args[0] ^ (UINT64_C(1) << 63),
                                  args[1] ^ (UINT64_C(1) << 63), 4096,
                                  "sm-page-copy-0f", false)) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8007000000000010): {
            /* FW860 42a14c: resolve dst/page/mode 0, src/page/mode 4;
             * 6ef514 uses 256 LQ/STQ pairs, not the Sm+06 scalar loop. */
            if (powervm_sm_page_copy(spapr, cpu, args[0] ^ (UINT64_C(1) << 63),
                                  args[1] ^ (UINT64_C(1) << 63), 4096,
                                  "sm-page-copy", true)) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8007000000000011): {
            /* FW860 429f2c -> 429cc0 with r7=1: accepts both 0x800... and
             * 0x000... (top 12 bits 0x800 or 0) logical-real addresses. */
            if (((args[0] >> 52) != 0 && (args[0] >> 52) != 0x800) ||
                ((args[1] >> 52) != 0 && (args[1] >> 52) != 0x800)) {
                break;
            }
            uint64_t dst = args[0] & ~BIT_ULL(63);
            uint64_t src = args[1] & ~BIT_ULL(63);
            if (powervm_sm_short_copy(spapr, dst, src, args[2]) ||
                powervm_sm_quad_copy(spapr, cpu, dst, src, args[2]) ||
                powervm_sm_page_copy(spapr, cpu, dst, src, args[2],
                                  "sm-byte-copy", false)) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x800700000000001f): {
            if (args[0] >> 52 == 0x800 && args[1] >> 52 == 0x800 &&
                args[2] >> 52 == 0x800 &&
                powervm_sm_swizzle_scoped(spapr, cpu,
                    args[0] ^ (UINT64_C(1) << 63),
                    args[1] ^ (UINT64_C(1) << 63),
                    args[2] ^ (UINT64_C(1) << 63), args[3], args[4], false)) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8007000000000020): {
            if (args[0] >> 52 == 0x800 && args[1] >> 52 == 0x800 &&
                args[2] >> 52 == 0x800 &&
                powervm_sm_swizzle_scoped(spapr, cpu,
                    args[0] ^ (UINT64_C(1) << 63),
                    args[1] ^ (UINT64_C(1) << 63),
                    args[2] ^ (UINT64_C(1) << 63), 0, args[3], true)) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8007000000000008): {
            /* FW860 42a544 -> 4a9cc8 translates a 64-byte output and the
             * source page. Eight groups of 32 LQ/TAG selects are accumulated
             * MSB-first. Only nonzero records are touched: store the mask
             * at +3 and OR 8 into the existing byte at +7. Restrict this
             * implementation to disjoint fixed private pages, one CPU and
             * TA mode; translation/fault behavior outside this scope is not
             * established. */
            RamQuadTags *tags = ms->ram->ram_block->quad_tags;
            if (!tags || !(cpu->env.msr & (UINT64_C(1) << MSR_TAG)) ||
                MACHINE(spapr)->smp.max_cpus != 1 ||
                args[0] >> 52 != 0x800 || args[1] >> 52 != 0x800) {
                break;
            }
            uint64_t dst = args[0] ^ (UINT64_C(1) << 63);
            uint64_t src = (args[1] ^ (UINT64_C(1) << 63)) & ~UINT64_C(4095);
            uint64_t dp = dst & ~UINT64_C(4095);
            if ((dst & 7) || (dst & 4095) > 4096 - 64 || dp == src ||
                !powervm_fixed_ram_page(spapr, dp) || !powervm_fixed_ram_page(spapr, src) ||
                powervm_shared_page_busy(spapr, dp) ||
                powervm_shared_page_busy(spapr, src)) {
                break;
            }
            unsigned nonzero;
            if (!powervm_sm_extract_records(tags, dst, src, &nonzero)) {
                break;
            }
            qemu_log_mask(LOG_POWERVM, "POWERVM sm-extract-tags src=%" PRIx64
                          " dst=%" PRIx64 " records=%u\n", src, dst, nonzero);
            return 0;
        }
        case UINT64_C(0x8007000000000009): {
            /* FW860 42a6a4 -> 4a96f0: four MSB-first 64-bit masks select
             * quads of one translated 4K page. Each selected LQ, SETTAG,
             * STQ writes back the original bytes with its tag set. Scope to
             * the single-vCPU, TA-mode, private fixed-RAM media partition. */
            RamQuadTags *tags = ms->ram->ram_block->quad_tags;
            if (!tags || !(cpu->env.msr & (UINT64_C(1) << MSR_TAG)) ||
                MACHINE(spapr)->smp.max_cpus != 1 || args[4] >> 52 != 0x800) {
                break;
            }
            uint64_t page = (args[4] ^ (UINT64_C(1) << 63)) & ~UINT64_C(4095);
            if (!powervm_fixed_ram_page(spapr, page) ||
                powervm_shared_page_busy(spapr, page)) {
                break;
            }
            uint64_t masks[4] = {args[0], args[1], args[2], args[3]};
            unsigned selected = 0;
            for (unsigned i = 0; i < 4; ++i) {
                selected += ctpop64(masks[i]);
            }
            if (selected && ram_quad_tags_track(tags, page)) {
                tlb_flush(CPU(cpu));
            }
            bool ok = true;
            for (unsigned q = 0; q < 256; ++q) {
                if (ram_quad_tags_mask_selected(masks, q)) {
                    uint8_t quad[16];
                    uint64_t pa = page + q * 16;
                    if (address_space_read(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                                           quad, sizeof(quad)) != MEMTX_OK ||
                        address_space_write(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                                            quad, sizeof(quad)) != MEMTX_OK) {
                        ok = false;
                        break;
                    }
                    /* Preserve the firmware's per-quad partial progress. */
                    ram_quad_tags_set(tags, pa);
                }
            }
            if (!ok) {
                break;
            }
            qemu_log_mask(LOG_POWERVM, "POWERVM sm-set-tags page=%" PRIx64
                          " quads=%u\n", page, selected);
            return 0;
        }
        case UINT64_C(0x8007000000000006): {
            /* FW860 429ed8 -> 429cc0 (r7=0): scalar byte/word copy (does not
             * preserve tags; address_space_write clears destination tags).
             * Accepts both 0x800... and 0x000... addresses for dst and src. */
            if (((args[0] >> 52) != 0 && (args[0] >> 52) != 0x800) ||
                ((args[1] >> 52) != 0 && (args[1] >> 52) != 0x800)) {
                break;
            }
            uint64_t dst = args[0] & ~BIT_ULL(63);
            uint64_t src = args[1] & ~BIT_ULL(63);
            uint64_t n = args[2];
            if (!spapr->powervm_media_migration_blocker || !n ||
                n > ms->ram_size || dst > ms->ram_size - n ||
                src > ms->ram_size - n ||
                (dst < src + n && src < dst + n)) {
                break;
            }
            bool ok = true;
            for (uint64_t off = 0; off < n; ) {
                uint64_t dpage = (dst + off) & ~UINT64_C(4095);
                uint64_t spage = (src + off) & ~UINT64_C(4095);
                uint64_t chunk = MIN(n - off,
                    MIN(4096 - ((dst + off) & 4095),
                        4096 - ((src + off) & 4095)));
                if (!powervm_fixed_ram_page(spapr, dpage) ||
                    !powervm_fixed_ram_page(spapr, spage) ||
                    powervm_shared_page_busy(spapr, dpage) ||
                    powervm_shared_page_busy(spapr, spage)) {
                    ok = false;
                    break;
                }
                off += chunk;
            }
            if (!ok) {
                break;
            }
            uint8_t buf[4096];
            for (uint64_t off = 0; off < n; ) {
                uint64_t chunk = MIN(n - off, (uint64_t)sizeof(buf));
                if (address_space_read(&address_space_memory, src + off,
                                       MEMTXATTRS_UNSPECIFIED, buf, chunk) != MEMTX_OK ||
                    address_space_write(&address_space_memory, dst + off,
                                        MEMTXATTRS_UNSPECIFIED, buf, chunk) != MEMTX_OK) {
                    ok = false;
                    break;
                }
                off += chunk;
            }
            if (ok) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8007000000000007): { /* FW860 42a318: fill logical-real memory */
            if ((args[0] >> 52) != 0 && (args[0] >> 52) != 0x800) {
                break;
            }
            uint64_t dst = args[0] & ~BIT_ULL(63);
            uint64_t n = args[2];
            if (!n) {
                return 0;
            }
            if (n > ms->ram_size || dst > ms->ram_size - n) {
                break;
            }
            bool ok = true;
            for (uint64_t pg = dst & ~UINT64_C(4095);
                 pg <= ((dst + n - 1) & ~UINT64_C(4095)); pg += 4096) {
                if (!powervm_fixed_ram_page(spapr, pg) ||
                    powervm_shared_page_busy(spapr, pg)) {
                    ok = false;
                    break;
                }
            }
            if (!ok) {
                break;
            }
            uint8_t fill[4096];
            memset(fill, (uint8_t)args[1], sizeof(fill));
            for (uint64_t off = 0; off < n; ) {
                uint64_t chunk = MIN(n - off, (uint64_t)sizeof(fill));
                if (address_space_write(&address_space_memory, dst + off,
                                        MEMTXATTRS_UNSPECIFIED, fill, chunk) != MEMTX_OK) {
                    ok = false;
                    break;
                }
                off += chunk;
            }
            if (ok) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8007000000000005): { /* clear one logical-real page */
            static const uint8_t zero[4096];
            uint64_t pa = args[0] ^ (UINT64_C(1) << 63);
            unsigned line = cpu->env.dcache_line_size;
            /* FW860 429bc8/6b7cec; power8_sm05_scratch_result.out. Only
             * the direct, tagged partition-RAM path is modeled here. */
            if (!line || sizeof(zero) % line || !powervm_fixed_ram_page(spapr, pa)) {
                break;
            }
            if (address_space_write(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                                    zero, sizeof(zero)) != MEMTX_OK) {
                break;
            }
            /* address_space_write invalidates RAM quad tags on written bytes. */
            if (opcode == UINT64_C(0x8007000000000005)) {
                args[0] = line;
                args[1] = sizeof(zero) / line;
            }
            return 0;
        }
        /* Hpt+3b is not implemented for media IPL. The FW860 table
         * describes fixed logical range origins, not operand-derived
         * addresses. Do not substitute the staged profile's origin list. */
        case UINT64_C(0x800400000000001b): {
            if (powervm_hpt_clear_reference(spapr, cpu, args[0], args[1], args[2])) {
                return 0;
            }
            break;
        }
        case UINT64_C(0x8004000000000038): { /* FW860 4ac0a8: get R/C bits (+ opt clear R) */
            uint64_t slot = args[0], ctl = args[1];
            uint64_t slots = (1ULL << spapr->htab_shift) / HASH_PTE_SIZE_64;
            if (slot >= slots) {
                return 20;
            }
            const uint8_t *p = spapr->htab + slot * HASH_PTE_SIZE_64;
            uint64_t v = ldq_be_p(p), r = ldq_be_p(p + 8);
            uint64_t rc_bits = ((r & HPTE64_R_R) ? UINT64_C(0x08) : 0) |
                               ((r & HPTE64_R_C) ? UINT64_C(0x04) : 0);
            if ((ctl & UINT64_C(0x0000000080000000)) && (r & HPTE64_R_R)) {
                spapr_store_hpte(cpu, slot, v, r & ~HPTE64_R_R);
            }
            args[0] = rc_bits << 56;
            return 0;
        }
        case UINT64_C(0x8004000000000035): { /* FW860 4aaadc: normal SetPp */
            uint64_t slot = args[0], pp = args[1], ctl = args[2];
            if (!((pp == 5 && ctl == UINT64_C(0x0010000900000000)) ||
                  (pp == 3 && ctl == UINT64_C(0x0010000940000000))) ||
                slot >= (1ULL << spapr->htab_shift) / HASH_PTE_SIZE_64) {
                break;
            }
            const uint8_t *p = spapr->htab + slot * HASH_PTE_SIZE_64;
            uint64_t v = ldq_be_p(p), r = ldq_be_p(p + 8);
            uint64_t vpn = powervm_media_vpn4k(slot, v);
            const PowerVMMediaPage *page = powervm_media_page_vpn(cpu, vpn);
            if (!page || page->dynamic || slot != page->slot ||
                !(v & HPTE64_V_VALID) || (v & (HPTE64_V_SSIZE | HPTE64_V_LARGE)) ||
                (r & ~(HPTE64_R_R | HPTE64_R_C | HPTE64_R_TS)) != (page->real | HPTE64_R_M | 2)) {
                break;
            }
            v |= HPTE64_V_HPTE_DIRTY;
            spapr_store_hpte(cpu, slot, v, r | HPTE64_R_TS | POWERVM_RC_BITS);
            powervm_hpt_tlb_flush_vpn(cpu, vpn);
            r = (r & ~(HPTE64_R_PP0 | HPTE64_R_PP)) | (pp & 3) | ((pp >> 2) << 63);
            spapr_store_hpte(cpu, slot, v, r);
            powervm_hpt_tlb_flush_vpn(cpu, vpn);
            return 0;
        }
        case UINT64_C(0x8004000000000037): { /* FW860 4aac60: SetSwBits, normal page */
            uint64_t slot = args[0], flags = args[1];
            if (slot >= (1ULL << spapr->htab_shift) / HASH_PTE_SIZE_64 ||
                (flags != UINT64_C(0x1000000000000000) &&
                 (flags & UINT64_C(0x0000ffffffffffff)) != UINT64_C(0x000900000000) &&
                 (flags & UINT64_C(0x0000ffffffffffff)) != UINT64_C(0x000940000000)) ||
                ((flags >> 48) & ~UINT64_C(0x1818))) {
                break;
            }
            const uint8_t *p = spapr->htab + slot * HASH_PTE_SIZE_64;
            uint64_t v = ldq_be_p(p), r = ldq_be_p(p + 8);
            if (!(v & HPTE64_V_VALID) || ((v & (HPTE64_V_SSIZE | HPTE64_V_LARGE)) &&
                 !powervm_vrma_live(spapr, slot, v, r))) {
                break;
            }
            v = (v | ((flags >> 48) & 0x18)) & ~((flags >> 56) & 0x18);
            spapr_store_hpte(cpu, slot, v | HPTE64_V_HPTE_DIRTY, r);
            return 0;
        }
        case UINT64_C(0x8004000000000033): { /* FW860 4289fc -> normal 4ac2ac */
            uint64_t slot = args[0];
            if (slot >= (UINT64_C(1) << spapr->htab_shift) / HASH_PTE_SIZE_64) {
                break;
            }
            const uint8_t *hp = spapr->htab + slot * HASH_PTE_SIZE_64;
            uint64_t v = ldq_be_p(hp) & ~HPTE64_V_HPTE_DIRTY;
            uint64_t r = ldq_be_p(hp + 8), vpn = powervm_media_vpn4k(slot, v);
            const PowerVMMediaPage *owner = powervm_media_page_vpn(cpu, vpn);
            qemu_log_mask(LOG_POWERVM, "POWERVM hpt-remove slot=%" PRIx64 " vpn=%" PRIx64
                          " v=%" PRIx64 " r=%" PRIx64 " dynamic=%d same-slot=%d domain=%d shared=%d\n",
                          slot, vpn, v, r, owner && owner->dynamic, owner && owner->slot == slot,
                          powervm_media_page_domain(cpu, owner), owner && powervm_shared_page_busy(spapr, owner->real));
            /*
             * Remove the actual owned 4K entry, not only previously observed
             * control/PP/address combinations. The slot, domain, live AVPN,
             * backing frame, RAM and charge still have to agree.
             */
            if (!owner || owner->slot != slot ||
                !powervm_media_page_domain(cpu, owner) ||
                !(v & HPTE64_V_VALID) || (v & (HPTE64_V_SSIZE | HPTE64_V_LARGE)) ||
                (v >> 60) ||
                (v & ~(HPTE64_V_AVPN | HPTE64_V_VALID | HPTE64_V_SECONDARY |
                       HPTE64_V_BOLTED | UINT64_C(0x08))) ||
                !powervm_media_ordinary_av(v) ||
                (r & POWERVM_RPN_MASK) != owner->real ||
                !powervm_fixed_ram_page(spapr, owner->real)) {
                info_report("POWERVM Hpt+33 reject: slot=%#" PRIx64 " vpn=%#" PRIx64
                            " v=%#" PRIx64 " r=%#" PRIx64 " owner=%d oslot=%#" PRIx64
                            " dom=%d ord=%d ram=%d",
                            slot, vpn, v, r, owner != NULL,
                            owner ? owner->slot : 0,
                            powervm_media_page_domain(cpu, owner),
                            powervm_media_ordinary_av(v),
                            owner ? powervm_fixed_ram_page(spapr, owner->real) : 0);
                break;
            }
            bool boot_owner = !owner->dynamic;
            unsigned pp = ((r & HPTE64_R_PP0) ? 4 : 0) | (r & 3);
            uint64_t *charged = &spapr->powervm_binding.mapped_pages[owner->real >> 28];
            if (!*charged) {
                break;
            }
            /* FW860 4ac3f4..4ac41c: feedback byte 0 returns R (0x08), C (0x04),
             * and TS (HPTE64_R_TS, bit 1 of DW1 -> 0x02). */
            uint64_t rct = ((r & HPTE64_R_R) ? UINT64_C(0x08) : 0) |
                           ((r & HPTE64_R_C) ? UINT64_C(0x04) : 0) |
                           ((r & HPTE64_R_TS) ? UINT64_C(0x02) : 0);
            args[0] = rct << 56;
            spapr_store_hpte(cpu, slot, (v & ~HPTE64_V_VALID) | HPTE64_V_HPTE_DIRTY, r);
            powervm_hpt_tlb_flush_vpn(cpu, vpn);
            (*charged)--;
            if (boot_owner) {
                qemu_log_mask(LOG_POWERVM, "POWERVM hpt-remove boot charge bank=%" PRIx64
                              " before=%" PRIu64 " after=%" PRIu64 "\n",
                              owner->real >> 28, *charged + 1, *charged);
            }
            /* This control also clears SW 0x10 (4ac3b4..3ec), even when
             * the caller did not invoke SetSwBits separately beforehand. */
            spapr_store_hpte(cpu, slot, (v & ~UINT64_C(0x19)) | HPTE64_V_HPTE_DIRTY, r);
            g_hash_table_remove(cpu->powervm_media_pages, &vpn);
            PowerVMReleasedLane *released = g_new(PowerVMReleasedLane, 1);
            *released = (PowerVMReleasedLane){slot, v & ~UINT64_C(0x19), r};
            g_hash_table_insert(cpu->powervm_media_released, &released->slot, released);
            qemu_log_mask(LOG_POWERVM, "POWERVM hpt-demand-remove slot=%" PRIx64
                          " vpn=%" PRIx64 " r=%" PRIx64 " pp=%u feedback=%" PRIx64 "\n",
                          slot, vpn, r, pp, args[0]);
            return 0;
        }
        case UINT64_C(0x8004000000000032): { /* FW860 ordinary 4K insert */
            uint64_t slot = args[0], av = args[1], ar = args[2];
            uint64_t groups = (1ULL << spapr->htab_shift) / HASH_PTEG_SIZE_64;
            uint64_t vpn = powervm_media_vpn4k(slot, av);
            uint64_t pa = ar & POWERVM_RPN_MASK;
            uint64_t hash = (vpn >> 16) ^ (vpn & 0xffff);
            uint64_t group = ((av & HPTE64_V_SECONDARY) ? ~hash : hash) & (groups - 1);
            /*
             * Ordinary 4K mappings are not restricted to previously seen
             * control/PP/address combinations. The guest supplies the HPTE;
             * preserve its protection bits and use the real slot and frame.
             * Reject unsupported page formats, duplicate owners and non-RAM
             * frames rather than guessing their semantics.
             */
            unsigned pp = ((ar & HPTE64_R_PP0) ? 4 : 0) |
                          (ar & HPTE64_R_PP);
            if (slot / HPTES_PER_GROUP != group ||
                (av & (HPTE64_V_SSIZE | HPTE64_V_LARGE)) ||
                (av >> 60) ||
                (av & ~(HPTE64_V_AVPN | HPTE64_V_VALID | HPTE64_V_SECONDARY |
                        HPTE64_V_BOLTED)) ||
                !powervm_media_ordinary_av(av) ||
                !cpu->powervm_media_pages || powervm_media_page_vpn(cpu, vpn) ||
                !powervm_fixed_ram_page(spapr, pa)) {
                info_report("POWERVM Hpt+32 reject1: slot=%#" PRIx64 " group=%#" PRIx64
                            " av=%#" PRIx64 " ar=%#" PRIx64 " a3=%#" PRIx64
                            " vpn=%#" PRIx64 " pa=%#" PRIx64
                            " ord=%d pp=%u dup=%d ram=%d",
                            slot, group, av, ar, args[3], vpn, pa,
                            powervm_media_ordinary_av(av), pp,
                            powervm_media_page_vpn(cpu, vpn) != NULL,
                            powervm_fixed_ram_page(spapr, pa));
                break;
            }
            const uint8_t *p = spapr->htab + slot * HASH_PTE_SIZE_64;
            uint64_t old_v = ldq_be_p(p) & ~HPTE64_V_HPTE_DIRTY, old_r = ldq_be_p(p + 8);
            /* FW860 4ab040..058 + 4ab508..558: reject special SW-bit (0x10)
             * entries; evict an existing ordinary valid HPTE (clear V, tlbie,
             * uncharge old frame) and proceed to insert the new entry. */
            if ((old_v & HPTE64_V_BOLTED) && !powervm_media_ordinary_av(old_v)) {
                info_report("POWERVM Hpt+32 reject2 (special): slot=%#" PRIx64
                            " av=%#" PRIx64 " ar=%#" PRIx64 " a3=%#" PRIx64
                            " old_v=%#" PRIx64 " old_r=%#" PRIx64,
                            slot, av, ar, args[3], old_v, old_r);
                break;
            }
            if (old_v & HPTE64_V_VALID) {
                uint64_t old_vpn = powervm_media_vpn4k(slot, old_v);
                uint64_t old_pa = old_r & POWERVM_RPN_MASK;
                spapr_store_hpte(cpu, slot, (old_v & ~HPTE64_V_VALID) | HPTE64_V_HPTE_DIRTY, old_r);
                powervm_hpt_tlb_flush_vpn(cpu, old_vpn);
                if (g_hash_table_remove(cpu->powervm_media_pages, &old_vpn) &&
                    spapr->powervm_binding.mapped_pages[old_pa >> 28]) {
                    spapr->powervm_binding.mapped_pages[old_pa >> 28]--;
                }
                qemu_log_mask(LOG_POWERVM, "POWERVM hpt-evict slot=%" PRIx64
                              " old_vpn=%" PRIx64 " old_pa=%" PRIx64 "\n",
                              slot, old_vpn, old_pa);
            }
            uint64_t v = (av & ~HPTE64_V_VALID) | 8 | HPTE64_V_HPTE_DIRTY;
            uint64_t r = ar | HPTE64_R_M;
            spapr_store_hpte(cpu, slot, v, r);
            spapr->powervm_binding.mapped_pages[pa >> 28]++;
            spapr_store_hpte(cpu, slot, v | HPTE64_V_VALID, r);
            if (g_hash_table_remove(cpu->powervm_media_released, &slot)) {
                qemu_log_mask(LOG_POWERVM, "POWERVM hpt-reuse slot=%" PRIx64 " vpn=%" PRIx64
                              " invalid-v=%" PRIx64 " old-r=%" PRIx64 " new-r=%" PRIx64 "\n",
                              slot, vpn, old_v, old_r, r);
            }
            powervm_media_bind_vpn(cpu, vpn, pa, slot, true,
                                (pp == 2 || pp == 3 || pp == 5) ? pp : 0);
            qemu_log_mask(LOG_POWERVM, "POWERVM hpt-demand slot=%" PRIx64
                          " vpn=%" PRIx64 " pa=%" PRIx64 " r=%" PRIx64 "\n",
                          slot, vpn, pa, r);
            powervm_hpt_tlb_flush_vpn(cpu, vpn);
            args[0] = 0;
            return 0;
        }
        case UINT64_C(0x800400000000000b): { /* normal 4K Get, slot in r4 */
            uint64_t slot = args[0];
            if (args[1] || slot >= (1ULL << spapr->htab_shift) / HASH_PTE_SIZE_64) {
                break;
            }
            const uint8_t *p = spapr->htab + slot * HASH_PTE_SIZE_64;
            uint64_t v = ldq_be_p(p) & ~HPTE64_V_HPTE_DIRTY;
            uint64_t r = ldq_be_p(p + 8);
            if (v & HPTE64_V_VALID) {
                if ((v & (HPTE64_V_SSIZE | HPTE64_V_LARGE)) &&
                    !powervm_vrma_live(spapr, slot, v, r)) {
                    break;
                }
            } else if (!v && !r) {
                r = POWERVM_RPN_MASK;
            }
            /* FW860 normal Get copies the group under the group lock; the
             * last lane observes that bit. QEMU migration dirty is unrelated. */
            args[0] = r;
            args[1] = 0;
            return v | ((slot % HPTES_PER_GROUP == HPTES_PER_GROUP - 1) ? 0x40 : 0);
        }
        case UINT64_C(0x8004000000000000): /* FW860 426880: no exported HPT address */
            return UINT64_MAX;
        case UINT64_C(0x8004000000000001): /* GetHptPages */
            return (1ULL << spapr->htab_shift) >> 12;
        case UINT64_C(0x800400000000002e): { /* FindValid or first free, 4K/256M */
            uint64_t vpn = args[0], free = UINT64_MAX;
            uint64_t groups = (1ULL << spapr->htab_shift) / HASH_PTEG_SIZE_64;
            uint64_t hash = (vpn >> 16) ^ (vpn & 0xffff);
            bool wide = args[1] == 3 && args[2] == 1;
            uint64_t match = (vpn >> 4) & HPTE64_V_AVPN;
            if (wide) {
                uint64_t vsid = (SLB_VSID_VRMA & SLB_VSID_VSID) >> SLB_VSID_SHIFT_1T;
                if ((vpn >> 28) != vsid || (vpn & ((POWERVM_VRMA_PAGE >> 12) - 1))) {
                    break;
                }
                hash = vsid ^ (vsid << 25) ^ ((vpn & ((1u << 28) - 1)) >>
                                               (POWERVM_VRMA_SHIFT - 12));
                match |= HPTE64_V_SSIZE_1T | HPTE64_V_LARGE;
            } else if (args[1] || args[2]) {
                break;
            }
            for (unsigned h = 0; h <= 1; h++) {
                uint64_t start = ((h ? ~hash : hash) & (groups - 1)) * HPTES_PER_GROUP;
                for (unsigned lane = 0; lane < HPTES_PER_GROUP; lane++) {
                    uint64_t slot = start + lane;
                    const uint8_t *pte = spapr->htab + slot * HASH_PTE_SIZE_64;
                    uint64_t v = ldq_be_p(pte) & ~HPTE64_V_HPTE_DIRTY;
                    if (!(v & HPTE64_V_VALID)) {
                        if (free == UINT64_MAX && powervm_media_free_lane(cpu, slot, v, ldq_be_p(pte + 8))) {
                            free = slot;
                        }
                    } else if (!!(v & HPTE64_V_SECONDARY) == h &&
                               (v & (HPTE64_V_SSIZE | HPTE64_V_AVPN | HPTE64_V_LARGE)) == match &&
                               (!wide || powervm_vrma_live(spapr, slot, v, ldq_be_p(pte + 8)))) {
                        args[0] = v | (wide && lane == HPTES_PER_GROUP - 1 ? 0x40 : 0);
                        args[1] = ldq_be_p(pte + 8);
                        args[2] = slot;
                        return 0;
                    }
                }
            }
            if (free != UINT64_MAX) {
                args[0] = args[1] = 0;
                args[2] = free;
                return 0;
            }
            break;
        }
        default:
            break;
        }
        {
            static uint64_t seen[64];
            static unsigned nseen;
            bool found = false;
            for (unsigned k = 0; k < nseen; k++) {
                if (seen[k] == (uint64_t)opcode) {
                    found = true;
                    break;
                }
            }
            if (!found && nseen < ARRAY_SIZE(seen)) {
                seen[nseen++] = (uint64_t)opcode;
                info_report("POWERVM unimpl hcall %016" PRIx64
                            " args=%#" PRIx64 ",%#" PRIx64 ",%#" PRIx64
                            " nip=%016" PRIx64,
                            (uint64_t)opcode, (uint64_t)args[0],
                            (uint64_t)args[1], (uint64_t)args[2],
                            (uint64_t)cpu->env.nip);
            }
        }
    }


    qemu_log_mask(LOG_UNIMP, "Unimplemented SPAPR hcall 0x" TARGET_FMT_lx "\n",
                  opcode);
    if (qemu_loglevel_mask(LOG_POWERVM)) {
        qemu_log("POWERVM hcall UNIMPLEMENTED token=0x%016"PRIx64"\n",
                 (uint64_t)opcode);
    }
    return H_FUNCTION;
}

#ifdef CONFIG_TCG
static void hypercall_register_softmmu(void)
{
    /* DO NOTHING */
}
#else
static target_ulong h_softmmu(PowerPCCPU *cpu, SpaprMachineState *spapr,
                            target_ulong opcode, target_ulong *args)
{
    g_assert_not_reached();
}

static void hypercall_register_softmmu(void)
{
    /* hcall-pft */
    spapr_register_hypercall(H_ENTER, h_softmmu);
    spapr_register_hypercall(H_REMOVE, h_softmmu);
    spapr_register_hypercall(H_PROTECT, h_softmmu);
    spapr_register_hypercall(H_READ, h_softmmu);

    /* hcall-bulk */
    spapr_register_hypercall(H_BULK_REMOVE, h_softmmu);
}
#endif

static void hypercall_register_types(void)
{
    hypercall_register_softmmu();

    /* hcall-hpt-resize */
    spapr_register_hypercall(H_RESIZE_HPT_PREPARE, h_resize_hpt_prepare);
    spapr_register_hypercall(H_RESIZE_HPT_COMMIT, h_resize_hpt_commit);

    /* hcall-splpar */
    spapr_register_hypercall(H_REGISTER_VPA, h_register_vpa);
    spapr_register_hypercall(H_CEDE, h_cede);
    spapr_register_hypercall(H_CONFER, h_confer);
    spapr_register_hypercall(H_PROD, h_prod);

    /* hcall-join */
    spapr_register_hypercall(H_JOIN, h_join);

    spapr_register_hypercall(H_SIGNAL_SYS_RESET, h_signal_sys_reset);

    /* processor register resource access h-calls */
    spapr_register_hypercall(H_SET_SPRG0, h_set_sprg0);
    spapr_register_hypercall(H_SET_DABR, h_set_dabr);
    spapr_register_hypercall(H_SET_XDABR, h_set_xdabr);
    spapr_register_hypercall(H_PAGE_INIT, h_page_init);
    spapr_register_hypercall(H_SET_MODE, h_set_mode);

    /* In Memory Table MMU h-calls */
    spapr_register_hypercall(H_CLEAN_SLB, h_clean_slb);
    spapr_register_hypercall(H_INVALIDATE_PID, h_invalidate_pid);
    spapr_register_hypercall(H_REGISTER_PROC_TBL, h_register_process_table);

    /* hcall-get-cpu-characteristics */
    spapr_register_hypercall(H_GET_CPU_CHARACTERISTICS,
                             h_get_cpu_characteristics);

    /* "debugger" hcalls (also used by SLOF). Note: We do -not- differentiate
     * here between the "CI" and the "CACHE" variants, they will use whatever
     * mapping attributes qemu is using. When using KVM, the kernel will
     * enforce the attributes more strongly
     */
    spapr_register_hypercall(H_LOGICAL_CI_LOAD, h_logical_load);
    spapr_register_hypercall(H_LOGICAL_CI_STORE, h_logical_store);
    spapr_register_hypercall(H_LOGICAL_CACHE_LOAD, h_logical_load);
    spapr_register_hypercall(H_LOGICAL_CACHE_STORE, h_logical_store);
    spapr_register_hypercall(H_LOGICAL_ICBI, h_logical_icbi);
    spapr_register_hypercall(H_LOGICAL_DCBF, h_logical_dcbf);
    spapr_register_hypercall(KVMPPC_H_LOGICAL_MEMOP, h_logical_memop);

    /* qemu/KVM-PPC specific hcalls */
    spapr_register_hypercall(KVMPPC_H_RTAS, h_rtas);

    /* ibm,client-architecture-support support */
    spapr_register_hypercall(KVMPPC_H_CAS, h_client_architecture_support);

    spapr_register_hypercall(KVMPPC_H_UPDATE_DT, h_update_dt);
}

type_init(hypercall_register_types)
