/*
 * PowerPC AS ("tags active") translation.  Included by translate.c.
 *
 * Three hooks, used only on a CPU created with x-tags-active=on:
 *   gen_as_insn()  - the instructions that exist only with MSR[TA]=1
 *   gen_as_pre()   - side effects computed from an ordinary instruction's
 *                    operands before it runs: the XER carry fields (TA=1)
 *                    and clearing of memory tags by stores (either mode)
 *   gen_as_post()  - mirror of the CR field an ordinary instruction wrote
 *                    (TA=1), tag clearing by successful conditional stores
 *
 * SPDX-License-Identifier: GPL-2.0-or-later
 */

#define AS_X_SEGC   (1ULL << 28)
#define AS_X_DC     ((0xffffULL << 32) | (1ULL << 23))
#define AS_X_TAG    (1ULL << 20)

/* XER[32 + sel] as a 0/1 value; selectors 12..15 read as zero. */
static TCGv gen_as_xer_bit(int sel)
{
    TCGv t;

    switch (sel) {
    case 0:
        return cpu_so;
    case 1:
        return cpu_ov;
    case 2:
        return cpu_ca;
    case 12 ... 15:
        return tcg_constant_tl(0);
    }
    t = tcg_temp_new();
    tcg_gen_extract_tl(t, cpu_xer, 31 - sel, 1);
    return t;
}

/* XER[36:39] = LT, GT, EQ of CR field bf, 0 */
static void gen_as_mirror_cr(int bf)
{
    TCGv t = tcg_temp_new();

    tcg_gen_extu_i32_tl(t, cpu_crf[bf]);
    tcg_gen_andi_tl(t, t, 0xe);
    tcg_gen_deposit_tl(cpu_xer, cpu_xer, t, 24, 4);
}

static bool gen_as_insn(DisasContext *ctx, uint32_t insn)
{
    int op = insn >> 26, f1 = (insn >> 21) & 31, f2 = (insn >> 16) & 31;
    int f3 = (insn >> 11) & 31, xo = (insn >> 1) & 0x3ff;

    if (op == 30 && (insn & 0x18) == 0x18) {
        /* selii/selir/selri/selrr[.]: dest f2, operands f1 and f3 */
        int minor = (insn >> 1) & 3;
        TCGv a = (minor & 2) ? cpu_gpr[f1] : tcg_constant_tl(sextract64(f1, 0, 5));
        TCGv b = (minor & 1) ? cpu_gpr[f3] : tcg_constant_tl(sextract64(f3, 0, 5));
        TCGv bit = gen_as_xer_bit((insn >> 7) & 15);

        tcg_gen_movcond_tl(TCG_COND_NE, cpu_gpr[f2], bit, tcg_constant_tl(0),
                           a, b);
        if (insn & 1) {
            gen_set_Rc0(ctx, cpu_gpr[f2]);
            gen_as_mirror_cr(0);
        }
        return true;
    }
    if (op == 31) {
        if ((xo & 0x3f) == 36) {                /* txer */
            gen_helper_as_txer(tcg_env, gen_as_xer_bit((insn >> 7) & 15),
                               tcg_constant_i32(f1 & 1));
            return true;
        }
        switch (xo) {
        case 499:                               /* settag */
            tcg_gen_ori_tl(cpu_xer, cpu_xer, AS_X_TAG);
            return true;
        case 64:
            if (!(insn & (1 << 21))) {
                return false;
            }
            /* fall through */
        case 61: case 93: case 544: case 565: case 629: case 693: case 757:
            gen_helper_as_insn(tcg_env, tcg_constant_i32(insn));
            return true;
        }
        return false;
    }
    if (op == 56) {                             /* lq with pointer-type test */
        if ((f1 & 1) || f1 == f2) {
            return false;
        }
        gen_helper_as_insn(tcg_env, tcg_constant_i32(insn));
        return true;
    }
    if ((op == 57 && (insn & 3) == 1) ||        /* ltptr */
        (op == 58 && (insn & 3) == 3) ||        /* lmd */
        (op == 62 && (insn & 3) >= 2)) {        /* stq, stmd */
        gen_helper_as_insn(tcg_env, tcg_constant_i32(insn));
        return true;
    }
#if defined(TARGET_PPC64) && !defined(CONFIG_USER_ONLY)
    if ((insn & 0xfffff01fU) == 0x44000001U) {  /* PowerPC AS scv */
        ctx->opcode = insn;
        gen_scv(ctx);
        return true;
    }
    if (insn == 0x4c0000a4U) {                  /* PowerPC AS rfscv */
        ctx->opcode = insn;
        gen_rfscv(ctx);
        return true;
    }
#endif
    return false;
}

/* Size in bytes of an ordinary store, 0 if `insn` is not a store. */
typedef struct {
    int size;           /* -1 dcbz, -2 stmw, -3 stswx, -4 stswi */
    int form;           /* 0 D, 1 X (indexed), 2 X with RA only */
    target_long mask;   /* applied to the EA (vector stores) */
    bool cond;          /* store conditional: clear only on success */
} ASStore;

static bool as_decode_store(uint32_t insn, ASStore *s)
{
    int op = insn >> 26, xo = (insn >> 1) & 0x3ff;

    s->form = 0;
    s->mask = -1;
    s->cond = false;
    switch (op) {
    case 36: case 37: case 52: case 53:
        s->size = 4;
        return true;
    case 38: case 39:
        s->size = 1;
        return true;
    case 44: case 45:
        s->size = 2;
        return true;
    case 54: case 55:
        s->size = 8;
        return true;
    case 47:
        s->size = -2;
        return true;
    case 61:
        s->size = (insn & 3) == 0 ? 16 : 0;     /* stfdp */
        return s->size != 0;
    case 62:
        /* std, stdu; stq when tags are inactive (gen_as_insn has it else) */
        s->size = (insn & 3) < 2 ? 8 : (insn & 3) == 2 ? 16 : 0;
        return s->size != 0;
    case 31:
        break;
    default:
        return false;
    }
    s->form = 1;
    switch (xo) {
    case 215: case 247: case 135:               /* stbx stbux stvebx */
        s->size = 1;
        return true;
    case 694:                                   /* stbcx. */
        s->size = 1;
        s->cond = true;
        return true;
    case 407: case 439: case 918:               /* sthx sthux sthbrx */
        s->size = 2;
        return true;
    case 167:                                   /* stvehx */
        s->size = 2;
        s->mask = ~1;
        return true;
    case 726:                                   /* sthcx. */
        s->size = 2;
        s->cond = true;
        return true;
    case 151: case 183: case 662: case 663: case 695: case 983:
    case 140: case 652:         /* stwx stwux stwbrx stfsx stfsux stfiwx stxsiwx stxsspx */
        s->size = 4;
        return true;
    case 199:                                   /* stvewx */
        s->size = 4;
        s->mask = ~3;
        return true;
    case 150:                                   /* stwcx. */
        s->size = 4;
        s->cond = true;
        return true;
    case 149: case 181: case 660: case 727: case 759: case 716:
                                /* stdx stdux stdbrx stfdx stfdux stxsdx */
        s->size = 8;
        return true;
    case 214:                                   /* stdcx. */
        s->size = 8;
        s->cond = true;
        return true;
    case 919: case 972: case 908:               /* stfdpx stxvd2x stxvw4x */
        s->size = 16;
        return true;
    case 231: case 487:                         /* stvx stvxl */
        s->size = 16;
        s->mask = ~15;
        return true;
    case 182:                                   /* stqcx. */
        s->size = 16;
        s->cond = true;
        return true;
    case 661:                                   /* stswx */
        s->size = -3;
        return true;
    case 725:                                   /* stswi */
        s->size = -4;
        s->form = 2;
        return true;
    case 1014:                                  /* dcbz */
        s->size = -1;
        return true;
    }
    return false;
}

/* Ordinary loads, same encoding of size/form as as_decode_store(). */
static bool as_decode_load(uint32_t insn, ASStore *s)
{
    int op = insn >> 26, xo = (insn >> 1) & 0x3ff;

    s->form = 0;
    s->mask = -1;
    s->cond = false;
    switch (op) {
    case 32: case 33: case 48: case 49:
        s->size = 4;
        return true;
    case 34: case 35:
        s->size = 1;
        return true;
    case 40: case 41: case 42: case 43:
        s->size = 2;
        return true;
    case 50: case 51:
        s->size = 8;
        return true;
    case 46:
        s->size = -2;
        return true;
    case 57:
        s->size = (insn & 3) == 0 ? 16 : 0;     /* lfdp */
        return s->size != 0;
    case 58:
        s->size = (insn & 3) == 2 ? 4 : 8;      /* ld, ldu, lwa */
        return (insn & 3) != 3;
    case 31:
        break;
    default:
        return false;
    }
    s->form = 1;
    switch (xo) {
    case 87: case 119: case 52: case 7:         /* lbzx lbzux lbarx lvebx */
        s->size = 1;
        return true;
    case 279: case 311: case 343: case 375: case 790: case 116:
        s->size = 2;                            /* lhzx.. lhbrx lharx */
        return true;
    case 39:                                    /* lvehx */
        s->size = 2;
        s->mask = ~1;
        return true;
    case 23: case 55: case 341: case 373: case 534: case 535: case 567:
    case 855: case 887: case 20: case 12: case 76: case 524:
        s->size = 4;                            /* lwzx.. lfsx lfiwax lwarx */
        return true;
    case 71:                                    /* lvewx */
        s->size = 4;
        s->mask = ~3;
        return true;
    case 21: case 53: case 532: case 599: case 631: case 84: case 588:
        s->size = 8;                            /* ldx ldux ldbrx lfdx ldarx */
        return true;
    case 791: case 844: case 780: case 276:     /* lfdpx lxvd2x lxvw4x lqarx */
        s->size = 16;
        return true;
    case 103: case 359:                         /* lvx lvxl */
        s->size = 16;
        s->mask = ~15;
        return true;
    case 533:                                   /* lswx */
        s->size = -3;
        return true;
    case 597:                                   /* lswi */
        s->size = -4;
        s->form = 2;
        return true;
    }
    return false;
}

/* EA and byte count of the access described by `s`. */
static void gen_as_ea(uint32_t insn, const ASStore *s, TCGv ea, TCGv *size)
{
    int rs = (insn >> 21) & 31, ra = (insn >> 16) & 31, rb = (insn >> 11) & 31;

    if (s->form == 0) {
        target_long d = (int16_t)insn;
        int op = insn >> 26;

        if (op == 57 || op == 58 || op == 61 || op == 62) {
            d &= ~3;
        }
        if (ra) {
            tcg_gen_addi_tl(ea, cpu_gpr[ra], d);
        } else {
            tcg_gen_movi_tl(ea, d);
        }
    } else if (s->form == 2 || ra == 0) {
        tcg_gen_mov_tl(ea, s->form == 2 ? (ra ? cpu_gpr[ra] : tcg_constant_tl(0))
                                         : cpu_gpr[rb]);
    } else {
        tcg_gen_add_tl(ea, cpu_gpr[ra], cpu_gpr[rb]);
    }
    if (s->mask != -1) {
        tcg_gen_andi_tl(ea, ea, s->mask);
    }
    switch (s->size) {
    case -2:
        *size = tcg_constant_tl(4 * (32 - rs));
        break;
    case -3:
        *size = tcg_temp_new();
        tcg_gen_andi_tl(*size, cpu_xer, 0x7f);
        break;
    case -4:
        *size = tcg_constant_tl(rb ? rb : 32);
        break;
    default:
        *size = tcg_constant_tl(s->size);
        break;
    }
}

static void gen_as_store_clear(DisasContext *ctx, uint32_t insn,
                               const ASStore *s)
{
    TCGv ea = tcg_temp_new(), size;

    gen_as_ea(insn, s, ea, &size);
    gen_helper_as_store_clear(tcg_env, ea, size);
}

/* 16 MiB segment check of an ordinary load or store (TA=1, DR=1). */
static void gen_as_segchk(DisasContext *ctx, uint32_t insn, const ASStore *s,
                          bool store)
{
    int ra = (insn >> 16) & 31;
    TCGv ea = tcg_temp_new(), size;

    gen_as_ea(insn, s, ea, &size);
    gen_helper_as_segchk(tcg_env, ea, ra ? cpu_gpr[ra] : tcg_constant_tl(0),
                         tcg_constant_tl(ra != 0), size,
                         tcg_constant_i32(store));
}

/* Integer record forms and compares: which CR field do they write? */
static int as_cr_field(uint32_t insn)
{
    static const uint16_t rc_xo[] = {
        8, 10, 9, 11, 75, 73, 40, 104, 136, 138, 200, 202, 232, 234, 233, 235,
        266, 457, 459, 489, 491, 393, 395, 425, 427, 28, 60, 124, 284, 316,
        412, 444, 476, 24, 27, 536, 539, 792, 794, 824, 826, 827, 922, 954,
        986, 26, 58,
    };
    static const uint16_t oe_xo[] = {
        8, 10, 40, 104, 136, 138, 200, 202, 232, 234, 233, 235, 266, 457, 459,
        489, 491, 393, 395, 425, 427,
    };
    int op = insn >> 26, xo = (insn >> 1) & 0x3ff, i;

    switch (op) {
    case 10: case 11:
        return (insn >> 23) & 7;
    case 13: case 28: case 29:
        return 0;
    case 20: case 21: case 23:
        return (insn & 1) ? 0 : -1;
    case 30:
        return (insn & 1) && (insn & 0x18) != 0x18 ? 0 : -1;
    case 31:
        break;
    default:
        return -1;
    }
    if (xo == 0 || xo == 32) {
        return (insn >> 23) & 7;
    }
    if (!(insn & 1)) {
        return -1;
    }
    if (xo == 150 || xo == 214 || xo == 694 || xo == 726 || xo == 182) {
        return 0;
    }
    for (i = 0; i < ARRAY_SIZE(rc_xo); i++) {
        if (xo == rc_xo[i]) {
            return 0;
        }
    }
    for (i = 0; i < ARRAY_SIZE(oe_xo); i++) {
        if (xo == oe_xo[i] + 512) {
            return 0;
        }
    }
    return -1;
}

static void gen_as_carry(TCGv ra, TCGv b, int kind)
{
    TCGv t = tcg_temp_new();
    uint64_t mask = ((kind & 2) ? AS_X_DC : 0) | ((kind & 4) ? AS_X_SEGC : 0);

    gen_helper_as_carry(t, ra, b, tcg_constant_i32(kind));
    tcg_gen_andi_tl(cpu_xer, cpu_xer, ~mask);
    tcg_gen_or_tl(cpu_xer, cpu_xer, t);
}

static void gen_as_pre(DisasContext *ctx, uint32_t insn)
{
    int op = insn >> 26, xo = (insn >> 1) & 0x3ff;
    int ra = (insn >> 16) & 31, rb = (insn >> 11) & 31;
    ASStore st;

    if (!ctx->ta) {
        /* stores clear memory tags in either mode */
        if (as_decode_store(insn, &st) && !st.cond) {
            gen_as_store_clear(ctx, insn, &st);
        }
        return;
    }
    if (ctx->dr) {
        if (as_decode_store(insn, &st)) {
            gen_as_segchk(ctx, insn, &st, true);
        } else if (as_decode_load(insn, &st)) {
            gen_as_segchk(ctx, insn, &st, false);
        }
    }
    if (op == 12 || op == 13) {                 /* addic, addic. */
        gen_as_carry(cpu_gpr[ra], tcg_constant_tl((int16_t)insn), 4);
    } else if (op == 8) {                       /* subfic */
        gen_as_carry(cpu_gpr[ra], tcg_constant_tl((int16_t)insn), 5);
    } else if (op == 31 && (xo == 10 || xo == 522)) {   /* addc[o] */
        gen_as_carry(cpu_gpr[ra], cpu_gpr[rb], 6);
    } else if (op == 31 && (xo == 8 || xo == 520)) {    /* subfc[o] */
        gen_as_carry(cpu_gpr[ra], cpu_gpr[rb], 7);
    } else if (op == 31 && xo == 74) {          /* addg6s */
        gen_as_carry(cpu_gpr[ra], cpu_gpr[rb], 2);
    } else if (as_decode_store(insn, &st) && !st.cond) {
        gen_as_store_clear(ctx, insn, &st);
    }
}

static void gen_as_post(DisasContext *ctx, uint32_t insn)
{
    int bf = ctx->ta ? as_cr_field(insn) : -1;
    ASStore st;

    if (bf >= 0) {
        gen_as_mirror_cr(bf);
    }
    if (as_decode_store(insn, &st) && st.cond) {
        TCGLabel *skip = gen_new_label();
        TCGv_i32 t = tcg_temp_new_i32();

        tcg_gen_andi_i32(t, cpu_crf[0], CRF_EQ);
        tcg_gen_brcondi_i32(TCG_COND_EQ, t, 0, skip);
        gen_as_store_clear(ctx, insn, &st);
        gen_set_label(skip);
    }
}
