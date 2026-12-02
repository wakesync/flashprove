"""Fixture INPUTS for experiments/20261202-253-inkling-contract (no expected values here). Standard library only.

Every value comes from a fixed 64-bit LCG seeded by (fixture, variant). variant=0 is the registered set;
variant=1 is the debug set (different seeds and sizes). Values are dyadic where the contract allows, so that
float64 sums are exact or nearly so in any order."""
import contract as C

MASK = (1 << 64) - 1


class Lcg:
    def __init__(self, seed):
        self.s = (seed * 0x9E3779B97F4A7C15 + 1) & MASK

    def next(self):
        self.s = (6364136223846793005 * self.s + 1442695040888963407) & MASK
        return self.s >> 33

    def randint(self, lo, hi):
        return lo + self.next() % (hi - lo + 1)


def seed_of(name, variant, attempt=0):
    return sum(ord(c) * (i + 1) for i, c in enumerate(name)) * 1000 + variant * 100 + attempt


# ---------------------------------------------------------------- F1 row order
def f1(variant, attempt):
    """One expert. Gate and up rows labelled BEFORE packing (codes + e4m3 block scales), down rows, gain, input."""
    d = 32 if variant == 0 else 48
    ff = 16
    r = Lcg(seed_of("F1", variant, attempt))
    nb = d // 16

    def rows(n, cols):
        codes = [[r.randint(0, 15) for _ in range(cols)] for _ in range(n)]
        scales = [[r.randint(0x28, 0x40) for _ in range(cols // 16)] for _ in range(n)]
        return codes, scales

    gate_codes, gate_scales = rows(ff, d)
    up_codes, up_scales = rows(ff, d)
    down_codes, down_scales = rows(d, ff)
    u = [r.randint(-40, 40) / 8.0 for _ in range(d)]           # unit-RMS-like input without gain (#230 "u")
    gain = [1.0 + r.randint(-8, 8) / 16.0 for _ in range(d)]   # mlp_norm gain
    return dict(d=d, ff=ff, n_blocks=nb, gate_codes=gate_codes, gate_scales=gate_scales, up_codes=up_codes,
                up_scales=up_scales, down_codes=down_codes, down_scales=down_scales, u=u, gain=gain,
                amax13=6.0, den13=8.0, amax2=6.0, den2=8.0, attempt=attempt)


# ---------------------------------------------------------------- F2 routing tie
def f2(variant):
    """Tie at the 8th/9th corrected score, built so the tie is exact whatever exp() implementation is used:
    the lower tie index gets logit 0 (sigmoid exactly 1/2; Sig table entry at key 0 = 32,768), the higher one a
    logit so large that sigmoid is exactly 1 (Sig table clamps to 65,536). Biases make both corrected scores equal."""
    n_exp = 12 if variant == 0 else 10
    d = 16 if variant == 0 else 24
    r = Lcg(seed_of("F2", variant))
    tie = (3, 10) if variant == 0 else (2, 7)
    others = [e for e in range(n_exp) if e not in tie]
    top = others[:C.TOP_K - 1]
    bottom = [e for e in others if e not in top]
    # integer variant (#230 router): m in 12-bit cells, 13-bit weights, kr = 10
    m_i = [r.randint(-2047, 2047) for _ in range(d)]
    wr_i = [[r.randint(-4095, 4095) for _ in range(d)] for _ in range(n_exp)]
    wr_i[tie[0]] = [0] * d                                   # logit 0
    wr_i[tie[1]] = [4095 if v >= 0 else -4095 for v in m_i]   # logit >= 4095 * sum|m| >> 2^10 * 8 * 2047
    kr = 10
    b_i = [0] * n_exp
    for e in top:
        b_i[e] = 1 << 18
    for e in bottom:
        b_i[e] = -(1 << 18)
    b_i[tie[0]] = (1 << 17) - 32768
    b_i[tie[1]] = (1 << 17) - 65536
    # float variant: dyadic weights and input; logits exact in float64
    m_f = [r.randint(-16, 16) / 8.0 for _ in range(d)]
    m_f[0] = 1.0
    wr_f = [[r.randint(-16, 16) / 64.0 for _ in range(d)] for _ in range(n_exp)]
    wr_f[tie[0]] = [0.0] * d                     # logit 0 -> s = 0.5
    wr_f[tie[1]] = [40.0] + [0.0] * (d - 1)      # logit 40 -> s = 1.0 in float64
    b_f = [0.0] * n_exp
    for e in top:
        b_f[e] = 2.0
    for e in bottom:
        b_f[e] = -2.0
    b_f[tie[0]] = 0.5
    b_f[tie[1]] = 0.0
    return dict(n_exp=n_exp, d=d, tie=list(tie), top=top, bottom=bottom,
                m_i=m_i, wr_i=wr_i, kr=kr, b_i=b_i, m_f=m_f, wr_f=wr_f, b_f=b_f)


# ---------------------------------------------------------------- F3 rounding
def f3(variant):
    # values whose 2^e x pi land on exact halves once the per-tensor exponent e = 10 is chosen by mx
    e0 = 10
    halves = [0.5, 1.5, 2.5, 3.5, -0.5, -1.5, -2.5, -3.5, 4000.5]
    if variant == 1:
        halves = [5.5, -5.5, 6.5, -6.5, 3000.5]
        e0 = 10
    pi = [h / 2.0 ** e0 for h in halves]
    acc = [1, 3, 5, 7, -1, -3, -5, -7, 9]  # rq(acc, 1): exact halves
    r = Lcg(seed_of("F3", variant))
    # gain fold: float32-representable operands whose product needs rounding to float32
    v = [(1 + r.randint(1, (1 << 23) - 1) / 2.0 ** 23) * 2.0 ** r.randint(-6, 2) for _ in range(16)]
    g = [(1 + r.randint(1, (1 << 23) - 1) / 2.0 ** 23) * 2.0 ** r.randint(-2, 1) for _ in range(16)]
    return dict(pi=pi, e_expected_hint=e0, acc=acc, rq_k=1, v=v, g=g)


# ---------------------------------------------------------------- F4 convolution
def f4(variant):
    T = 7 if variant == 0 else 6
    Cc = 8
    H = 2
    r = Lcg(seed_of("F4", variant))

    def mat(n, m, den):
        return [[r.randint(-24, 24) / den for _ in range(m)] for _ in range(n)]

    convs = {}
    for layer, names in ((0, ["k", "v", "attn_sconv", "mlp_sconv"]), (5, ["k", "v", "attn_sconv", "mlp_sconv"])):
        for nm in names:
            key = "L%d.%s" % (layer, nm)
            dynamic = layer == 5 and nm in ("k", "v")
            c = dict(layer=layer, name=nm, dynamic=dynamic, x=mat(T, Cc, 16.0))
            if dynamic:
                c["static_w"] = mat(C.K_CONV, Cc, 32.0)       # [lag][channel], lag 0 = current token
                c["dyn"] = mat(T, H * C.K_CONV, 32.0)          # [t][h*K + lag]
                c["heads"] = H
            else:
                c["w"] = mat(Cc, C.K_CONV, 32.0)              # [channel][i], i = 0 oldest .. K-1 current
            c["x2"] = mat(T, Cc, 16.0)                         # second request (fresh)
            if dynamic:
                c["dyn2"] = mat(T, H * C.K_CONV, 32.0)
            convs[key] = c
    split = 4 if variant == 0 else 3
    return dict(T=T, C=Cc, split=split, convs=convs)


# ---------------------------------------------------------------- F5 loop
def f5(variant):
    n_prefill = 2 if variant == 0 else 3
    r = Lcg(seed_of("F5", variant))
    emb = [r.randint(-16, 16) / 16.0 for _ in range(n_prefill + 1)]
    emb2 = [r.randint(-16, 16) / 16.0 for _ in range(n_prefill + 1)]
    coef = [[r.randint(1, 15) / 16.0 for _ in range(4)] for _ in range(C.N_LAYERS)]
    return dict(n_prefill=n_prefill, emb=emb, emb2=emb2, coef=coef)


# ---------------------------------------------------------------- F6 head
def f6(variant):
    r = Lcg(seed_of("F6", variant))
    a = [r.randint(-4000, 4000) / 256.0 for _ in range(C.N_PADDED)]   # |x| <= 15.6
    # F6a: two genuine IDs whose raw logits both cap to exactly 30.0; the larger raw value at the higher ID
    lo_id, hi_id = (5, 17) if variant == 0 else (9, 21)
    a[lo_id], a[hi_id] = 1.0e4, 2.0e4
    b = [r.randint(-4000, 4000) / 256.0 for _ in range(C.N_PADDED)]
    # F6b: the largest raw value lies in the padded range; genuine max is lower; no cap ties
    pad_id = 200500 if variant == 0 else 200999
    gen_id = 123 if variant == 0 else 4567
    b[pad_id], b[gen_id] = 29.0, 20.0
    seq = [r.randint(0, 199990) for _ in range(5)] + [C.EOS] + [r.randint(0, 199990) for _ in range(3)]
    return dict(a=a, b=b, lo_id=lo_id, hi_id=hi_id, pad_id=pad_id, gen_id=gen_id, emitted=seq, prompt_len=24)
