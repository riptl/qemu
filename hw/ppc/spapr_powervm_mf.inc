/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * Media-only LP0 Machine Facilities bootstrap. See MF_RECEIVER.md for the
 * FW860 receiver, queue ordering, and private presenter contract. Implement
 * one IOP-less transition, not an arbitrary service processor or host action.
 * These functions run with the BQL on the fixed, single-vCPU TCG machine.
 */
enum {
    POWERVM_MF_QUEUE = 0,  /* Default inter-LP queue (LP0 Event+0b queue operand). */
    POWERVM_MF_EVENT_SIZE = 128,
    POWERVM_MF_SLOT_SIZE = 64,
    POWERVM_MF_VALID = 0x80,
    POWERVM_MF_FUNCTION = 0x01,
    POWERVM_MF_ACK_REQUESTED = 0x02,
    POWERVM_MF_NO_ACK = 0x04,
    POWERVM_MF_DEFERRED = 0x40,
    POWERVM_MF_TYPE = 1,
    POWERVM_SESSION_TYPE = 2,
    POWERVM_MF_LP = 5,
    POWERVM_MF_VSP = 0,
    POWERVM_MF_GET_PANEL = 0x48,
    POWERVM_MF_SET_SRC = 0x4a,
    POWERVM_MF_CLEAR_SRC = 0x4b,
    POWERVM_MF_CONTINUE = 0x57,
    POWERVM_MF_SET_IPL_OPT = 0x14f,
};

static bool powervm_mf_read(SpaprMachineState *s, hwaddr pa, void *buf, size_t size)
{
    return size <= 4096 - (pa & 4095) &&
           powervm_fixed_ram_page(s, pa & ~UINT64_C(4095)) &&
           address_space_read(&address_space_memory, pa, MEMTXATTRS_UNSPECIFIED,
                              buf, size) == MEMTX_OK;
}

static void powervm_mf_write(hwaddr pa, const void *buf, size_t size)
{
    /* All destinations lie in the same prevalidated pinned ordinary page.
     * No QEMU topology changes or racing guest CPU between check and write. */
    cpu_physical_memory_write(pa, buf, size);
}

static void powervm_mf_publish(hwaddr pa, const uint8_t *event, size_t size)
{
    powervm_mf_write(pa + 1, event + 1, size - 1);
    smp_wmb();
    powervm_mf_write(pa, event, 1);
}

static bool powervm_mf_xlate(PowerPCCPU *cpu, uint64_t address, hwaddr *pa)
{
    if (address >> 52 == 0x800) {
        *pa = address ^ BIT_ULL(63);
        return true;
    }
    int page_bits, prot;
    return ppc_hash64_xlate(cpu, address, MMU_DATA_LOAD, pa,
                            &page_bits, &prot, ppc_env_mmu_index(&cpu->env, false),
                            false);
}

static bool powervm_mf_refresh_pending(SpaprMachineState *s)
{
    hwaddr base = s->powervm_event_stack[POWERVM_MF_QUEUE].pa;
    uint64_t mask = s->powervm_mf.pending_heads;
    uint8_t flag;

    while (mask) {
        unsigned h = ctz64(mask);
        mask &= mask - 1;
        if (!powervm_mf_read(s, base + (hwaddr)h * POWERVM_MF_SLOT_SIZE, &flag, 1)) {
            return false;
        }
        if (!(flag & POWERVM_MF_VALID)) {
            s->powervm_mf.pending_heads &= ~BIT_ULL(h);
        }
    }
    return true;
}

static bool powervm_mf_alloc_slot(SpaprMachineState *s, hwaddr req_pa,
                               uint16_t slots, uint64_t *reserved,
                               uint16_t *out_slot, uint16_t *cur)
{
    uint16_t cap = s->powervm_event_stack[POWERVM_MF_QUEUE].capacity;
    hwaddr base = s->powervm_event_stack[POWERVM_MF_QUEUE].pa;

    if (cap < slots || *cur + slots > 64 ||
        (req_pa >= base && req_pa < base + 4096)) {
        return false;
    }
    uint64_t want = ((slots == 64 ? UINT64_MAX : (BIT_ULL(slots) - 1)) << *cur);
    if (want & *reserved) {
        return false;
    }
    uint64_t mask = s->powervm_mf.pending_heads;
    while (mask) {
        unsigned h = ctz64(mask);
        mask &= mask - 1;
        unsigned len = s->powervm_mf.pending_slots[h];
        uint64_t occ = ((len >= 64 ? UINT64_MAX : (BIT_ULL(len) - 1)) << h);
        if (want & occ) {
            return false;
        }
    }
    *reserved |= want;
    *out_slot = *cur;
    *cur += slots;
    if (*cur > cap) {
        *cur = 0;
    }
    return true;
}

static void powervm_mf_publish_slot(SpaprMachineState *s, uint16_t slot,
                                 uint16_t slots, const uint8_t *event,
                                 size_t size)
{
    hwaddr dest = s->powervm_event_stack[POWERVM_MF_QUEUE].pa +
                  (hwaddr)slot * POWERVM_MF_SLOT_SIZE;
    powervm_mf_publish(dest, event, size);
    s->powervm_mf.pending_heads |= BIT_ULL(slot);
    s->powervm_mf.pending_slots[slot] = slots;
}

static ICPState *powervm_mf_icp(SpaprMachineState *s, PowerPCCPU *cpu)
{
    ICPState *icp = spapr_cpu_state(cpu)->icp;
    ICSState *ics = s->ics;

    if (cpu->vcpu_id || !icp || !ics || !ics->irqs ||
        SPAPR_IRQ_POWERVM_MF < ics->offset ||
        SPAPR_IRQ_POWERVM_MF - ics->offset >= ics->nr_irqs ||
        spapr_cpu_state(cpu)->in_nested) {
        return NULL;
    }
    return icp;
}

static bool powervm_mf_send(SpaprMachineState *s, PowerPCCPU *cpu,
                         uint64_t address, uint64_t queue)
{
    uint8_t req[256], reply[256] = {0};
    uint16_t cur, event_slots, slot1, slot2;
    uint64_t reserved = 0;
    unsigned src, priority;
    hwaddr pa;

    if (queue || !s->powervm_mf.instance ||
        !powervm_mf_icp(s, cpu) || !s->powervm_event_stack[POWERVM_MF_QUEUE].backing ||
        !s->powervm_event_stack[POWERVM_MF_QUEUE].irq_configured ||
        !powervm_mf_xlate(cpu, address, &pa) ||
        !powervm_mf_refresh_pending(s)) {
        return false;
    }
    if (!powervm_mf_read(s, pa, req, 32)) {
        return false;
    }
    size_t ev_len = (size_t)req[6] + 1;
    if (ev_len < 32 || ev_len > sizeof(req) || !powervm_mf_read(s, pa, req, ev_len)) {
        return false;
    }
    if (req[4] != s->powervm_mf.instance || req[5] != s->powervm_mf.instance ||
        lduw_be_p(req + 0xa) != POWERVM_MF_VSP) {
        return false;
    }
    event_slots = (ev_len + POWERVM_MF_SLOT_SIZE - 1) / POWERVM_MF_SLOT_SIZE;

    /* Type 2: HvSession (subtype 0 = SflpConfigMgr, 2/6/10 = routers/events). */
    if (req[1] == POWERVM_SESSION_TYPE) {
        uint16_t subtype = lduw_be_p(req + 2);
        uint8_t special = req[0x1a];
        if (!(req[0] & POWERVM_MF_VALID) || !(req[0] & POWERVM_MF_FUNCTION)) {
            return false;
        }
        cur = s->powervm_event_stack[POWERVM_MF_QUEUE].cursor;
        if (special == 1) {
            /* ExchangeCaps: open session for any subtype by sending LP0
             * SpecialInterrupt (special=2, bit 2 set), then Transport ACK
             * for guest's ExchangeCaps (special=1, status=0). */
            if (!powervm_mf_alloc_slot(s, pa, event_slots, &reserved, &slot1, &cur) ||
                !powervm_mf_alloc_slot(s, pa, event_slots, &reserved, &slot2, &cur)) {
                return false;
            }
            memcpy(reply, req, ev_len);
            reply[0] = POWERVM_MF_VALID | POWERVM_MF_DEFERRED |
                       POWERVM_MF_NO_ACK | POWERVM_MF_FUNCTION;
            reply[1] = POWERVM_SESSION_TYPE;
            stw_be_p(reply + 2, subtype);
            reply[4] = reply[5] = s->powervm_mf.instance;
            reply[6] = ev_len - 1;
            reply[7] = 0;
            stw_be_p(reply + 8, POWERVM_MF_VSP);
            stw_be_p(reply + 0xa, POWERVM_MF_LP);
            stq_be_p(reply + 0x10, 0);
            stw_be_p(reply + 0x18, 0);
            reply[0x1a] = 2;
            powervm_mf_publish_slot(s, slot1, event_slots, reply, ev_len);

            req[0] &= ~POWERVM_MF_FUNCTION;
            req[7] = 0;
            stw_be_p(req + 8, POWERVM_MF_LP);
            stw_be_p(req + 0x18, 0);
            powervm_mf_publish_slot(s, slot2, event_slots, req, ev_len);
            s->powervm_event_stack[POWERVM_MF_QUEUE].cursor = cur;
            qemu_log_mask(LOG_POWERVM, "POWERVM HvSession subtype=%u ExchangeCaps opened\n",
                          subtype);
        } else if (special == 0) {
            uint16_t sflp_cmd = lduw_be_p(req + 0x20);
            if (!powervm_mf_alloc_slot(s, pa, event_slots, &reserved, &slot1, &cur)) {
                return false;
            }
            req[0] &= ~POWERVM_MF_FUNCTION;
            stw_be_p(req + 8, POWERVM_MF_LP);
            if (subtype == 0 && sflp_cmd == 0x52) {
                /* GetCriticalResourcesPhyp (0x52): 80-byte payload at +0x30.
                 * Offset +0x1c (+0x4c in event) is Console DRC (slot 1 = HMC 5250). */
                req[7] = 0;
                stw_be_p(req + 0x18, 0);
                if (ev_len > 0x30) {
                    memset(req + 0x30, 0, ev_len - 0x30);
                }
                if (ev_len >= 0x50) {
                    stl_be_p(req + 0x4c, POWERVM_VSERIAL_CONSOLE_DRC);
                }
                qemu_log_mask(LOG_POWERVM, "POWERVM HvSession SFLP cmd=0x52 replied (console DRC=%#x)\n",
                              POWERVM_VSERIAL_CONSOLE_DRC);
            } else if (subtype == 3 && sflp_cmd == 0xf) {
                /* LlLpEvent cmd=0xf: FspFlashStatus04. */
                req[7] = 0;
                stw_be_p(req + 0x18, 0);
                if (ev_len > 0x28) {
                    memset(req + 0x28, 0, ev_len - 0x28);
                }
                if (ev_len >= 0x38) {
                    memcpy(req + 0x28, "FspFlashStatus04", 16);
                }
                if (ev_len > 0x50) {
                    req[0x50] = 'P';
                }
                qemu_log_mask(LOG_POWERVM, "POWERVM HvSession LlLpEvent cmd=0xf replied\n");
            } else {
                req[7] = 5;
                stw_be_p(req + 0x18, 5);
                info_report("POWERVM HvSession subtype=%u unsupported cmd=%#x (status=5)",
                            subtype, sflp_cmd);
            }
            powervm_mf_publish_slot(s, slot1, event_slots, req, ev_len);
            s->powervm_event_stack[POWERVM_MF_QUEUE].cursor = cur;
        } else {
            return false;
        }
        src = SPAPR_IRQ_POWERVM_MF - s->ics->offset;
        priority = s->powervm_event_stack[POWERVM_MF_QUEUE].irq_priority;
        ics_write_xive(s->ics, src, cpu->vcpu_id, priority, priority);
        ics_set_irq(s->ics, src, 1);
        return true;
    }

    /* Type 1: Machine Facilities CE (MFCE). */
    if (ev_len != POWERVM_MF_EVENT_SIZE ||
        req[0] != (POWERVM_MF_VALID | POWERVM_MF_DEFERRED |
                   POWERVM_MF_ACK_REQUESTED | POWERVM_MF_FUNCTION) ||
        req[1] != POWERVM_MF_TYPE || lduw_be_p(req + 2) ||
        ldl_be_p(req + 0xc) != 0xd4c6c3c5 || !ldq_be_p(req + 0x10)) {
        return false;
    }
    uint32_t cmd = ldl_be_p(req + 0x20);
    uint32_t sub = ldl_be_p(req + 0x24);
    uint32_t reply_w1 = 0, reply_w2 = 0;
    if (cmd == POWERVM_MF_CONTINUE) {
        if (s->powervm_mf.continued) {
            return false;
        }
    } else if (s->powervm_mf.continued && cmd == POWERVM_MF_SET_SRC) {
        if (sub == 1) {
            info_report("POWERVM PANEL SRC=%08x", ldl_be_p(req + 0x28));
        }
    } else if (s->powervm_mf.continued &&
               (cmd == POWERVM_MF_CLEAR_SRC || cmd == POWERVM_MF_SET_IPL_OPT ||
                cmd == 0x44 || cmd == 0x45 || cmd == 0x46 || cmd == 0x47 ||
                cmd == 0x24a || cmd == 0x657)) {
        /* Simple LP0 ACK reply (0xc4..0xc7, 0xca, 0xcb, 0xcf, 0xd7) with zero
         * payload words. */
    } else if (s->powervm_mf.continued && cmd == POWERVM_MF_GET_PANEL) {
        /* LP0 0x694558 -> 0x6907ac: Normal keylock (0x02), IPL side B (0x09). */
        reply_w1 = 0x00020900;
        reply_w2 = 0x00000000;
    } else {
        info_report("POWERVM MFCE unsupported cmd=%#x sub=%#x", cmd, sub);
        return false;
    }

    cur = s->powervm_event_stack[POWERVM_MF_QUEUE].cursor;
    if (!powervm_mf_alloc_slot(s, pa, event_slots, &reserved, &slot1, &cur) ||
        !powervm_mf_alloc_slot(s, pa, event_slots, &reserved, &slot2, &cur)) {
        return false;
    }

    /* Transport receipt: keep direction and opaque guest correlation. */
    req[0] &= ~POWERVM_MF_FUNCTION;
    req[7] = 0;
    stw_be_p(req + 8, POWERVM_MF_LP);
    powervm_mf_publish_slot(s, slot1, event_slots, req, POWERVM_MF_EVENT_SIZE);

    /* Separate CE reply event: LP0 0x693a98 turns cmd into 0x80 | (cmd & 0x7f). */
    if (cmd == POWERVM_MF_CONTINUE) {
        s->powervm_mf.continued = true;
    }
    reply[0] = POWERVM_MF_VALID | POWERVM_MF_DEFERRED |
               POWERVM_MF_ACK_REQUESTED | POWERVM_MF_FUNCTION;
    reply[1] = POWERVM_MF_TYPE;
    reply[4] = reply[5] = s->powervm_mf.instance;
    reply[6] = POWERVM_MF_EVENT_SIZE - 1;
    stw_be_p(reply + 8, POWERVM_MF_VSP);
    stw_be_p(reply + 0xa, POWERVM_MF_LP);
    memcpy(reply + 0xc, "MFCE", 4);
    stl_be_p(reply + 0x20, 0x80 | (cmd & 0x7f));
    stl_be_p(reply + 0x24, reply_w1);
    stl_be_p(reply + 0x28, reply_w2);
    powervm_mf_publish_slot(s, slot2, event_slots, reply, POWERVM_MF_EVENT_SIZE);
    s->powervm_mf.reply_pa = s->powervm_event_stack[POWERVM_MF_QUEUE].pa +
                          (hwaddr)slot2 * POWERVM_MF_SLOT_SIZE;
    s->powervm_mf.reply_outstanding = true;
    s->powervm_event_stack[POWERVM_MF_QUEUE].cursor = cur;

    src = SPAPR_IRQ_POWERVM_MF - s->ics->offset;
    priority = s->powervm_event_stack[POWERVM_MF_QUEUE].irq_priority;
    ics_write_xive(s->ics, src, cpu->vcpu_id, priority, priority);
    ics_set_irq(s->ics, src, 1);
    qemu_log_mask(LOG_POWERVM, "POWERVM MFCE accepted %#x, transport ACK and CE reply %#x published\n",
                  cmd, 0x80 | (cmd & 0x7f));
    return true;
}

static bool powervm_mf_reply_ack(SpaprMachineState *s, PowerPCCPU *cpu,
                              uint64_t address, uint64_t queue)
{
    uint8_t header[0x24];
    hwaddr pa, base;
    uint16_t cap;

    if (queue || !s->powervm_event_stack[POWERVM_MF_QUEUE].backing ||
        !powervm_mf_xlate(cpu, address, &pa)) {
        return false;
    }
    base = s->powervm_event_stack[POWERVM_MF_QUEUE].pa;
    cap = s->powervm_event_stack[POWERVM_MF_QUEUE].capacity;
    if (!powervm_mf_read(s, pa, header, sizeof(header)) ||
        (header[0] & (POWERVM_MF_VALID | POWERVM_MF_FUNCTION)) !=
        (POWERVM_MF_VALID | POWERVM_MF_FUNCTION) ||
        (header[1] != POWERVM_MF_TYPE && header[1] != POWERVM_SESSION_TYPE) ||
        header[4] != s->powervm_mf.instance || header[5] != s->powervm_mf.instance ||
        lduw_be_p(header + 8) != POWERVM_MF_VSP ||
        lduw_be_p(header + 0xa) != POWERVM_MF_LP) {
        return false;
    }
    if (header[1] == POWERVM_MF_TYPE &&
        (pa < base || pa > base + (hwaddr)cap * POWERVM_MF_SLOT_SIZE ||
         ((pa - base) & (POWERVM_MF_SLOT_SIZE - 1)) ||
         lduw_be_p(header + 2) || header[6] != POWERVM_MF_EVENT_SIZE - 1 ||
         ldq_be_p(header + 0x10) || !(ldl_be_p(header + 0x20) & 0x80))) {
        return false;
    }
    s->powervm_mf.reply_status = header[7];
    if (pa == s->powervm_mf.reply_pa) {
        s->powervm_mf.reply_outstanding = false;
    }
    qemu_log_mask(LOG_POWERVM, "POWERVM event reply ACK type=%u cmd=%#x status=%u\n",
                  header[1], ldl_be_p(header + 0x20), header[7]);
    return true;
}

static bool powervm_mf_xirr(SpaprMachineState *s, PowerPCCPU *cpu, target_ulong *xirr)
{
    ICPState *icp = powervm_mf_icp(s, cpu);
    unsigned source;

    if (!icp || !s->powervm_event_stack[POWERVM_MF_QUEUE].irq_configured) {
        return false;
    }
    source = icp->xirr & 0xffffff;
    if (!source) {
        *xirr = 0;
        return true;
    }
    if (source != SPAPR_IRQ_POWERVM_MF || s->powervm_mf.irq_accepted) {
        return false;
    }
    s->powervm_mf.irq_accepted = true;
    *xirr = (icp_accept(icp) & 0xff000000) | POWERVM_LPEVENT_XISR_BASE;
    qemu_log_mask(LOG_POWERVM, "POWERVM MFCE XIRR=%08" PRIx64 "\n", (uint64_t)*xirr);
    return true;
}

static bool powervm_mf_eoi(SpaprMachineState *s, PowerPCCPU *cpu, uint64_t xirr)
{
    ICPState *icp = powervm_mf_icp(s, cpu);
    hwaddr base = s->powervm_event_stack[POWERVM_MF_QUEUE].pa;
    unsigned src;
    bool drained;

    if (!icp || xirr > UINT32_MAX || (xirr & 0xffffff) != POWERVM_LPEVENT_XISR_BASE ||
        !s->powervm_mf.irq_accepted) {
        return false;
    }
    if (!powervm_mf_refresh_pending(s)) {
        return false;
    }
    drained = (s->powervm_mf.pending_heads == 0);
    src = SPAPR_IRQ_POWERVM_MF - s->ics->offset;
    if (drained) {
        ics_set_irq(s->ics, src, 0);
    }
    s->powervm_mf.irq_accepted = false;
    icp_eoi(icp, (xirr & 0xff000000) | SPAPR_IRQ_POWERVM_MF);
    if (drained && !s->powervm_mf.reply_outstanding &&
        s->powervm_mf.reply_pa == base + POWERVM_MF_EVENT_SIZE) {
        info_report("LP5 MFCE 0x57: both receive records drained; "
                    "guest command-reply ACK status=%u", s->powervm_mf.reply_status);
    }
    return true;
}
