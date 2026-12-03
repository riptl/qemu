/* Private guest transport for the one realized read-only vSCSI adapter.
 * Included by spapr_hcall.c. IDs are not general PAPR bus selectors. */
#define POWERVM_CRQ_LEN 0x4000
#define POWERVM_TCE_CACHE 0x800
#define POWERVM_TCE_BULK_MAX 0x1fd

static bool powervm_vio_span(SpaprMachineState *s, hwaddr pa, size_t len)
{
    const hwaddr mask = ~(hwaddr)SPAPR_TCE_PAGE_MASK;
    hwaddr last;

    if (!len || len - 1 > UINT64_MAX - pa) {
        return false;
    }
    last = (pa + len - 1) & mask;
    for (hwaddr p = pa & mask; ; p += SPAPR_TCE_PAGE_SIZE) {
        if (!powervm_fixed_ram_page(s, p)) {
            return false;
        }
        if (p == last) {
            return true;
        }
    }
}

static bool powervm_vio_tce_range(SpaprVioDevice *dev, uint64_t index,
                               uint64_t count)
{
    SpaprTceTable *t = dev->tcet;

    return t && t->page_shift == SPAPR_TCE_PAGE_SHIFT && !t->bypass &&
           !t->bus_offset && index < t->nb_table && count &&
           count <= t->nb_table - index;
}

/* Stock xmGetSlotIoAddressPoolResident asks 9+00 for the private
 * LIOBN. FW860's analogous 17d200 takes this 0x38-byte request and
 * publishes TCE capacity in units of 64 entries, start index and ID. */
static bool powervm_vio_query_pool(SpaprMachineState *s, uint64_t address)
{
    SpaprVioDevice *dev = s->powervm_media_vscsi;
    uint8_t info[0x38];
    hwaddr pa = address & ~BIT_ULL(63);
    uint64_t units;

    if (!dev || !(address & BIT_ULL(63)) || (pa & 7) ||
        !powervm_vio_tce_range(dev, 0, 1) || dev->tcet->nb_table % 64 ||
        !powervm_vio_span(s, pa, sizeof(info)) ||
        address_space_read(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                           info, sizeof(info)) != MEMTX_OK ||
        ldq_be_p(info) != POWERVM_LOAD_SOURCE_LIOBN ||
        lduw_be_p(info + 0x30) != 0xfff || info[0x32] || info[0x33] > 1) {
        return false;
    }
    units = dev->tcet->nb_table / 64;
    stq_be_p(info + 0x10, units);
    stq_be_p(info + 0x18, 0);
    stq_be_p(info + 0x20, units);
    stq_be_p(info + 0x28, POWERVM_LOAD_SOURCE_LIOBN);
    return address_space_write(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                               info, sizeof(info)) == MEMTX_OK;
}

/* 67edf0/6474ec take page indices, not byte I/O addresses. 9+0c's
 * guest SPRG3 wrapper places {liobn, count, index, tces[]} in partition RAM.
 * Check all inputs before any table update. Use the PAPR notifier path,
 * and strip the private cache attribute, never the low two RW bits. */
static bool powervm_vio_update_tces(SpaprMachineState *s, PowerPCCPU *cpu,
                                 uint64_t liobn, uint64_t index,
                                 uint64_t count, const uint64_t *list)
{
    SpaprVioDevice *dev = s->powervm_media_vscsi;
    uint64_t ioba;

    if (liobn != POWERVM_LOAD_SOURCE_LIOBN ||
        !powervm_vio_tce_range(dev, index, count) ||
        spapr_tce_find_by_liobn(dev->tcet->liobn) != dev->tcet) {
        return false;
    }
    ioba = index << SPAPR_TCE_PAGE_SHIFT;
    if (dev->crq.qsize && ioba < dev->crq.qladdr + dev->crq.qsize &&
        dev->crq.qladdr < ioba + (count << SPAPR_TCE_PAGE_SHIFT)) {
        return false;
    }
    for (uint64_t i = 0; list && i < count; i++) {
        uint64_t entry = be64_to_cpu(list[i]);
        hwaddr pa = entry & ~(hwaddr)SPAPR_TCE_PAGE_MASK;

        if ((entry & (SPAPR_TCE_PAGE_MASK & ~(POWERVM_TCE_CACHE | 3))) ||
            ((entry & 3) && !powervm_fixed_ram_page(s, pa))) {
            return false;
        }
    }
    for (uint64_t i = 0; i < count; i++) {
        uint64_t entry = list ? be64_to_cpu(list[i]) : 0;
        target_ulong papr[] = { dev->tcet->liobn,
                               ioba + (i << SPAPR_TCE_PAGE_SHIFT),
                               (entry & 3) ? entry & ~POWERVM_TCE_CACHE : 0 };
        if (spapr_hypercall(cpu, H_PUT_TCE, papr) != H_SUCCESS) {
            return false;
        }
    }
    qemu_log_mask(LOG_POWERVM, "POWERVM vSCSI %s-tce index=%" PRIx64 " count=%" PRIu64 "\n",
                  list ? "put" : "clear", index, count);
    return true;
}

static bool powervm_vio_put_bulk(SpaprMachineState *s, PowerPCCPU *cpu,
                              uint64_t address)
{
    uint64_t list[3 + POWERVM_TCE_BULK_MAX];
    size_t head = 3 * sizeof(uint64_t);
    hwaddr pa = address & ~BIT_ULL(63);
    uint64_t count;

    if ((pa & 7) || !powervm_vio_span(s, pa, head) ||
        address_space_read(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                           list, head) != MEMTX_OK) {
        return false;
    }
    count = be64_to_cpu(list[1]);
    if (be64_to_cpu(list[0]) != POWERVM_LOAD_SOURCE_LIOBN || !count ||
        count > POWERVM_TCE_BULK_MAX ||
        !powervm_vio_span(s, pa + head, count * sizeof(uint64_t)) ||
        address_space_read(&address_space_memory, pa + head,
                           MEMTXATTRS_UNSPECIFIED, list + 3,
                           count * sizeof(uint64_t)) != MEMTX_OK) {
        return false;
    }
    return powervm_vio_update_tces(s, cpu, be64_to_cpu(list[0]),
                               be64_to_cpu(list[2]), count, list + 3);
}

static bool powervm_vio_crq_mapped(SpaprVioDevice *dev, uint64_t addr, uint64_t len)
{
    return len == POWERVM_CRQ_LEN && addr <= UINT32_MAX &&
           !(addr & SPAPR_TCE_PAGE_MASK) &&
           powervm_vio_tce_range(dev, addr >> SPAPR_TCE_PAGE_SHIFT,
                              len >> SPAPR_TCE_PAGE_SHIFT) &&
           spapr_vio_dma_valid(dev, addr, len, DMA_DIRECTION_TO_DEVICE) &&
           spapr_vio_dma_valid(dev, addr, len, DMA_DIRECTION_FROM_DEVICE);
}

static int powervm_vserial_irq_index(SpaprMachineState *s, PowerPCCPU *cpu,
                                  uint64_t xisr)
{
    if (!s->powervm_load_source || !powervm_mf_icp(s, cpu) ||
        xisr < SPAPR_IRQ_POWERVM_VSERIAL0 ||
        xisr >= SPAPR_IRQ_POWERVM_VSERIAL0 + POWERVM_VSERIAL_COUNT ||
        xisr < s->ics->offset || xisr - s->ics->offset >= s->ics->nr_irqs) {
        return -1;
    }
    return (int)(xisr - SPAPR_IRQ_POWERVM_VSERIAL0);
}

static bool powervm_vio_irq_source(SpaprMachineState *s, PowerPCCPU *cpu,
                                uint64_t xisr)
{
    return s->powervm_media_vscsi && xisr == s->powervm_media_vscsi->irq &&
           powervm_mf_icp(s, cpu) && xisr >= s->ics->offset &&
           xisr - s->ics->offset < s->ics->nr_irqs;
}

static bool powervm_vio_irq_accept(SpaprMachineState *s, PowerPCCPU *cpu,
                                target_ulong *xirr)
{
    ICPState *icp = powervm_mf_icp(s, cpu);
    uint64_t source;
    int vs;

    if (!icp) {
        return false;
    }
    source = icp->xirr & 0xffffff;
    if (!s->powervm_vscsi_irq_accepted && powervm_vio_irq_source(s, cpu, source)) {
        *xirr = icp_accept(icp);
        s->powervm_vscsi_irq_accepted = true;
        return true;
    }
    vs = powervm_vserial_irq_index(s, cpu, source);
    if (vs >= 0 && !s->powervm_vserial[vs].irq_accepted) {
        *xirr = icp_accept(icp);
        s->powervm_vserial[vs].irq_accepted = true;
        return true;
    }
    return false;
}

static bool powervm_vio_irq_eoi(SpaprMachineState *s, PowerPCCPU *cpu,
                             uint64_t xirr)
{
    uint64_t source;
    int vs;

    if (xirr > UINT32_MAX) {
        return false;
    }
    source = xirr & 0xffffff;
    if (s->powervm_vscsi_irq_accepted && powervm_vio_irq_source(s, cpu, source)) {
        s->powervm_vscsi_irq_accepted = false;
        icp_eoi(powervm_mf_icp(s, cpu), xirr);
        return true;
    }
    vs = powervm_vserial_irq_index(s, cpu, source);
    if (vs >= 0 && s->powervm_vserial[vs].irq_accepted) {
        s->powervm_vserial[vs].irq_accepted = false;
        icp_eoi(powervm_mf_icp(s, cpu), xirr);
        return true;
    }
    return false;
}

static bool powervm_vio_route(SpaprMachineState *s, PowerPCCPU *cpu,
                           uint64_t xisr, uint64_t server, uint64_t prio)
{
    int vs;

    if (server || prio >= 12) {
        return false;
    }
    if (powervm_vio_irq_source(s, cpu, xisr)) {
        ics_write_xive(s->ics, xisr - s->ics->offset, 0, prio, prio);
        return true;
    }
    vs = powervm_vserial_irq_index(s, cpu, xisr);
    if (vs >= 0) {
        ics_write_xive(s->ics, xisr - s->ics->offset, 0, prio, prio);
        s->powervm_vserial[vs].irq_configured = true;
        s->powervm_vserial[vs].irq_priority = prio;
        qemu_log_mask(LOG_POWERVM, "POWERVM VSerial[%d] IRQ routed xisr=%#x prio=%u\n",
                      vs, (unsigned)xisr, (unsigned)prio);
        return true;
    }
    return false;
}

static bool powervm_vio_irq_mask(SpaprMachineState *s, PowerPCCPU *cpu,
                              uint64_t xisr, uint64_t mask)
{
    SpaprVioDevice *dev = s->powervm_media_vscsi;
    int vs;

    if (mask > 1) {
        return false;
    }
    vs = powervm_vserial_irq_index(s, cpu, xisr);
    if (vs >= 0) {
        s->powervm_vserial[vs].irq_unmasked = !mask;
        qemu_log_mask(LOG_POWERVM, "POWERVM VSerial[%d] IRQ mask=%u\n", vs, (unsigned)mask);
        if (!mask && s->powervm_vserial[vs].irq_configured &&
            s->powervm_vserial[vs].rx_head != s->powervm_vserial[vs].rx_tail) {
            unsigned src = (SPAPR_IRQ_POWERVM_VSERIAL0 + vs) - s->ics->offset;
            ics_set_irq(s->ics, src, 1);
            ics_set_irq(s->ics, src, 0);
        }
        return true;
    }
    if (!powervm_vio_irq_source(s, cpu, xisr)) {
        return false;
    }
    dev->signal_state = !mask;
    if (!mask && dev->crq.qsize) {
        /* A response may have been published while delivery was disabled.
         * Scan only valid bytes in this bounded registered ring. */
        for (uint64_t i = 0; i < dev->crq.qsize; i += 16) {
            uint8_t valid;
            if (!spapr_vio_dma_read(dev, dev->crq.qladdr + i, &valid, 1) &&
                (valid & 0x80)) {
                spapr_vio_irq_pulse(dev);
                break;
            }
        }
    }
    return true;
}

static target_ulong powervm_vio_crq(SpaprMachineState *s, PowerPCCPU *cpu,
                                 target_ulong opcode, target_ulong *args)
{
    SpaprVioDevice *dev = s->powervm_media_vscsi;
    target_ulong papr[3];
    target_ulong rc;
    unsigned fn = opcode & 0xff;

    if (!dev || args[0] != POWERVM_LOAD_SOURCE_DRC) {
        return -2;
    }
    papr[0] = dev->reg;
    papr[1] = args[1];
    papr[2] = args[2];
    switch (fn) {
    case 0x10: /* allocate the receive ring only after guest TCEs exist */
        if (!powervm_vio_crq_mapped(dev, args[1], args[2])) {
            return 2;
        }
        rc = spapr_hypercall(cpu, H_REG_CRQ, papr);
        qemu_log_mask(LOG_POWERVM, "POWERVM vSCSI register CRQ ioba=%" PRIx64 " rc=%" PRId64 "\n",
                      (uint64_t)args[1], (int64_t)rc);
        break;
    case 0x11: { /* submit transport init, or an SRP/MAD IU */
        unsigned valid = args[1] >> 56;
        unsigned format = (args[1] >> 48) & 0xff;
        if (!dev->crq.qsize ||
            !((valid == 0xc0 && (format == 1 || format == 2)) ||
              (valid == 0x80 && (format == 1 || format == 2)))) {
            return 2;
        }
        rc = spapr_hypercall(cpu, H_SEND_CRQ, papr);
        qemu_log_mask(LOG_POWERVM, "POWERVM vSCSI send CRQ %016" PRIx64 " %016" PRIx64 " rc=%" PRId64 "\n",
                      (uint64_t)args[1], (uint64_t)args[2], (int64_t)rc);
        break;
    }
    case 0x12: /* free the receive ring before the guest releases the TCEs */
        rc = spapr_hypercall(cpu, H_FREE_CRQ, papr);
        break;
    default:
        return -2;
    }
    return rc == H_SUCCESS ? 0 : 2;
}
