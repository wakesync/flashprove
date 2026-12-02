"""Oracle for experiments/20261202-253-inkling-contract: scalar Python, standard library only.

Written from the contract text (PREREG "Contract v1") and from the llama.cpp reading at
ggml-org/llama.cpp@4c7344447cb1727f1e2f982febc99a8f88dcb77f (read as text, never run):
- row labels: conversion/inkling2.py `_repack_nvfp4_expert` puts stored rows [0::2] first, and
  src/llama-graph.cpp:2581-2585 reads the first half of the fused gate_up as gate, the second as up;
- convolution with history: src/models/inkling2.cpp `convolve` (concat past and x, static taps, dynamic taps per head);
- loop and cache slots: src/models/inkling2-loop.cpp `graph::graph` and `layer_phys`.
It imports nothing from PR #230 (experiments/20261121-228-*) and nothing from candidate.py. No numpy."""
import math
import struct
from fractions import Fraction

import contract as C

# ---------------------------------------------------------------- number formats
E2M1 = [0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0]


def e4m3fn(b):
    s = -1.0 if b & 0x80 else 1.0
    e = (b >> 3) & 0xF
    m = b & 7
    if e == 0xF and m == 7:
        return float("nan")
    if e == 0:
        return s * m * 2.0 ** -9
    return s * (1 + m / 8.0) * 2.0 ** (e - 7)


def f32(x):
    """Round a Python float to the nearest float32 (ties to even), as a Python float."""
    return struct.unpack("<f", struct.pack("<f", x))[0]


def rne_frac(q):
    """Round a Fraction to the nearest integer, ties to even (Python's round on Fraction)."""
    return round(Fraction(q))


def rq(a, k):
    """rq(a, k) = floor((a + 2^(k-1)) / 2^k): right shift with ties up. k <= 0: exact a * 2^-k."""
    if k >= 1:
        return (a + (1 << (k - 1))) >> k
    return a << (-k)


def rha(x):
    """Round half away from zero (table entries)."""
    q = Fraction(x)
    f = math.floor(abs(q) + Fraction(1, 2))
    return f if q >= 0 else -f


# ---------------------------------------------------------------- F1: labelled rows, packing, projections
def decode_row(codes, scales, factor):
    return [E2M1[c] * e4m3fn(scales[j // 16]) * factor for j, c in enumerate(codes)]


def pack_w13(gate_codes, gate_scales, up_codes, up_scales):
    """Oracle packer: gate row i -> stored row 2i, up row i -> stored row 2i+1 (llama.cpp converter order).
    Two codes per byte, even column in the low nibble."""
    packed, scales = [], []
    for i in range(len(gate_codes)):
        for codes, sc in ((gate_codes[i], gate_scales[i]), (up_codes[i], up_scales[i])):
            packed.append([codes[2 * j] | (codes[2 * j + 1] << 4) for j in range(len(codes) // 2)])
            scales.append(list(sc))
    return packed, scales


def pack_rows(codes_rows):
    return [[r[2 * j] | (r[2 * j + 1] << 4) for j in range(len(r) // 2)] for r in codes_rows]


def dot(a, b):
    return math.fsum(x * y for x, y in zip(a, b))


def sigmoid(x):
    return 1.0 / (1.0 + math.exp(-x))


def f1_float(fx):
    """Decoded-float64 contract (D): g, u separately before the caps, h, y."""
    f13 = fx["amax13"] / fx["den13"]
    f2 = fx["amax2"] / fx["den2"]
    G = [decode_row(c, s, f13) for c, s in zip(fx["gate_codes"], fx["gate_scales"])]
    U = [decode_row(c, s, f13) for c, s in zip(fx["up_codes"], fx["up_scales"])]
    D = [decode_row(c, s, f2) for c, s in zip(fx["down_codes"], fx["down_scales"])]
    m = [u * g for u, g in zip(fx["u"], fx["gain"])]
    g = [dot(r, m) for r in G]
    u = [dot(r, m) for r in U]
    h = [C.GATE_CAP * math.tanh(a / C.GATE_CAP) * sigmoid(a) * C.UP_CAP * math.tanh(b / C.UP_CAP) for a, b in zip(g, u)]
    y = [dot(r, h) for r in D]
    return dict(g=g, u=u, h=h, y=y), (G, U, D)


def exponent_for(mx, largest=C.WEIGHT_MAX):
    """Largest e with RNE(2^e mx) <= largest (mx > 0)."""
    mx = Fraction(mx)
    e = 0
    while rne_frac(mx * Fraction(2) ** (e + 1)) <= largest:
        e += 1
    while rne_frac(mx * Fraction(2) ** e) > largest:
        e -= 1
    return e


def int_weights(rows, e):
    return [[rne_frac(Fraction(v) * Fraction(2) ** e) for v in r] for r in rows]


def table_entry(key, E, f):
    c = min(max(key, -64 * 2 ** C.KEY_EXP), 64 * 2 ** C.KEY_EXP - 1)
    z = c / 2.0 ** C.KEY_EXP
    return max(-C.WEIGHT_MAX, min(C.WEIGHT_MAX, rha(2.0 ** E * f(z))))


def fA(z):
    return 4.0 * math.tanh(z / 4.0) / (1.0 + math.exp(-z))


def fB(z):
    return 25.0 * math.tanh(z / 25.0)


def key_of(w):
    g0 = ((w + 128) % 256) - 128
    gh = (w - g0) // 256
    gc = max(-127, min(127, gh))
    return 256 * gc + g0, gh


def f1_int(fx, G, U, D):
    """The #230 integer slice (I), written from its PREREG with Python integers and Fractions."""
    u = fx["u"]
    mx_u = max(abs(v) for v in u)
    Em = C.EM_CAP
    while mx_u * 2.0 ** Em > C.CELL_MAX:
        Em -= 1
    m = [max(-C.CELL_MAX, min(C.CELL_MAX, rne_frac(Fraction(v) * Fraction(2) ** Em))) for v in u]
    gain32 = [f32(v) for v in fx["gain"]]
    Gp = [[f32(f32(w) * g) for w, g in zip(r, gain32)] for r in G]
    Up = [[f32(f32(w) * g) for w, g in zip(r, gain32)] for r in U]
    eg = exponent_for(max(abs(v) for r in Gp for v in r))
    eu = exponent_for(max(abs(v) for r in Up for v in r))
    ed = exponent_for(max(abs(v) for r in D for v in r))
    Wg, Wu, Wd = int_weights(Gp, eg), int_weights(Up, eu), int_weights(D, ed)
    kg, ku = Em + eg - C.KEY_EXP, Em + eu - C.KEY_EXP
    kd = (C.E_A + C.E_B) + ed - 12
    gw = [rq(sum(a * b for a, b in zip(r, m)), kg) for r in Wg]
    uw = [rq(sum(a * b for a, b in zip(r, m)), ku) for r in Wu]
    keyA = [key_of(v)[0] for v in gw]
    keyB = [key_of(v)[0] for v in uw]
    prod = [table_entry(a, C.E_A, fA) * table_entry(b, C.E_B, fB) for a, b in zip(keyA, keyB)]
    y = [rq(sum(p * w for p, w in zip(prod, r)), kd) for r in Wd]
    return dict(Em=Em, eg=eg, eu=eu, ed=ed, m=m, gw=gw, uw=uw, keyA=keyA, keyB=keyB, prod=prod, y=y,
                w_outside_13bit=sum(1 for W in (Wg, Wu, Wd) for r in W for v in r if abs(v) > C.WEIGHT_MAX))


# ---------------------------------------------------------------- F2: routing
def sig_entry(lr):
    return 16 * rha(4096.0 / (1.0 + math.exp(-lr / 256.0)))


def choose(corrected, k, tie="lowest"):
    idx = list(range(len(corrected)))
    if tie == "lowest":
        order = sorted(idx, key=lambda e: (-corrected[e], e))
    else:
        order = sorted(idx, key=lambda e: (-corrected[e], -e))
    return sorted(order[:k])


def f2_int(fx, tie="lowest"):
    lr = []
    for r in fx["wr_i"]:
        lw = rq(sum(a * b for a, b in zip(fx["m_i"], r)), fx["kr"])
        ly = lw // 8
        l3 = lw - 8 * ly
        lr.append(8 * max(-C.CELL_MAX, min(C.CELL_MAX, ly)) + l3)
    s = [sig_entry(v) for v in lr]
    c = [a + b for a, b in zip(s, fx["b_i"])]
    sel = choose(c, C.TOP_K, tie)
    S = sum(s[e] for e in sel)
    w = [(2 * C.ROUTE_SCALE * 2 ** C.ROUTE_W_EXP * s[e] + S) // (2 * S) for e in sel]
    return dict(lr=lr, s=s, corrected=c, sel=sel, w=w)


def f2_float(fx, tie="lowest"):
    logit = [dot(r, fx["m_f"]) for r in fx["wr_f"]]
    s = [sigmoid(x) for x in logit]
    c = [a + b for a, b in zip(s, fx["b_f"])]
    sel = choose(c, C.TOP_K, tie)
    S = math.fsum(s[e] for e in sel)
    w = [C.ROUTE_SCALE * s[e] / (S + 1e-20) for e in sel]
    return dict(logit=logit, s=s, corrected=c, sel=sel, w=w)


# ---------------------------------------------------------------- F3: rounding rules
def f3(fx):
    mx = max(abs(v) for v in fx["pi"])
    e = exponent_for(mx)
    scaled = [Fraction(v) * Fraction(2) ** e for v in fx["pi"]]
    w_rne = [rne_frac(q) for q in scaled]
    w_rha = [rha(q) for q in scaled]
    rq_out = [rq(a, fx["rq_k"]) for a in fx["acc"]]
    fold = [f32(f32(v) * f32(g)) for v, g in zip(fx["v"], fx["g"])]
    fold_exact_needs_rounding = sum(1 for v, g in zip(fx["v"], fx["g"]) if Fraction(f32(v)) * Fraction(f32(g)) != Fraction(f32(f32(v) * f32(g))))
    return dict(e=e, scaled=[str(q) for q in scaled], w_rne=w_rne, w_rha=w_rha, rq=rq_out, fold=fold,
                fold_rounded=fold_exact_needs_rounding)


# ---------------------------------------------------------------- F4: convolution (llama.cpp convolve reading)
def conv_static(x_rows, w, past):
    """x_rows [T][C]; w [C][K] oldest-first; past [K-1][C] (oldest first). Returns out [T][C], new past."""
    K = C.K_CONV
    seq = [list(r) for r in past] + [list(r) for r in x_rows]
    out = []
    for t in range(len(x_rows)):
        win = seq[t:t + K]  # oldest .. current
        row = []
        for c in range(len(x_rows[0])):
            acc = math.fsum(w[c][i] * win[i][c] for i in range(K))
            row.append((acc + x_rows[t][c]) / math.sqrt(K + 1))
        out.append(row)
    return out, [list(r) for r in seq[-(K - 1):]]


def conv_dynamic(x_rows, static_w, dyn, heads, past):
    """static_w [K][C] with index = lag (0 = current); dyn [T][heads*K]; tap(lag) = static_w[lag][c] + dyn[t][h*K+lag]."""
    K = C.K_CONV
    Cc = len(x_rows[0])
    per = Cc // heads
    seq = [list(r) for r in past] + [list(r) for r in x_rows]
    out = []
    for t in range(len(x_rows)):
        row = []
        for c in range(Cc):
            h = c // per
            terms = []
            for lag in range(K):
                xv = seq[t + K - 1 - lag][c]
                terms.append(static_w[lag][c] * xv)
                terms.append(dyn[t][h * K + lag] * xv)
            row.append((math.fsum(terms) + x_rows[t][c]) / math.sqrt(2 * K + 1))
        out.append(row)
    return out, [list(r) for r in seq[-(K - 1):]]


def zeros(n, m):
    return [[0.0] * m for _ in range(n)]


def run_conv(cv, x, dyn, past):
    if cv["dynamic"]:
        return conv_dynamic(x, cv["static_w"], dyn, cv["heads"], past)
    return conv_static(x, cv["w"], past)


def f4(fx, stale=False):
    T, Cc, sp = fx["T"], fx["C"], fx["split"]
    res = {}
    for key, cv in sorted(fx["convs"].items()):
        dyn = cv.get("dyn")
        whole, hist_whole = run_conv(cv, cv["x"], dyn, zeros(C.K_CONV - 1, Cc))
        pre, hist_pre = run_conv(cv, cv["x"][:sp], dyn[:sp] if dyn else None, zeros(C.K_CONV - 1, Cc))
        cont, hist_cont = run_conv(cv, cv["x"][sp:], dyn[sp:] if dyn else None, hist_pre)
        steps, h = [], hist_pre
        for t in range(sp, T):
            o, h = run_conv(cv, cv["x"][t:t + 1], [dyn[t]] if dyn else None, h)
            steps.append(o[0])
        start2 = hist_whole if stale else zeros(C.K_CONV - 1, Cc)
        dyn2 = cv.get("dyn2")
        req2, _ = run_conv(cv, cv["x2"], dyn2, start2)
        req2_whole, _ = run_conv(cv, cv["x2"], dyn2, zeros(C.K_CONV - 1, Cc))
        res[key] = dict(input=cv["x"], output=whole, history_after_prefill=hist_pre, history_after_whole=hist_whole,
                        split_output=pre + cont, step_output=pre + steps, history_after_split=hist_cont,
                        req2_start_history=start2, req2_output=req2, req2_whole_from_zero=req2_whole)
    return res


# ---------------------------------------------------------------- F5: loop schedule (inkling2-loop.cpp reading)
def layer_phys(il):
    return il if il < C.N_LAYERS else C.LOOP_START + (il - C.N_LAYERS) % (C.LOOP_END - C.LOOP_START)


def schedule(carry_final=False, reuse_slot=False):
    """Symbolic visits. Tags name the tensor a field holds."""
    visits = []
    cur = "emb"
    blocks = []

    def visit(il, ip, p, msg):
        nonlocal cur
        rec = dict(layer=ip, pass_=p, slot=il, input=cur, completed_blocks=list(blocks), message=msg)
        if ip % C.BLOCK == 0:
            blocks.append(cur)
            rec["partial_block_reset"] = True
        else:
            rec["partial_block_reset"] = False
        rec["blocks_after"] = list(blocks)
        visits.append(rec)
        cur = "out(L%d,p%d)" % (ip, p)

    for il in range(C.LOOP_START):
        visit(il, il, 0, None)
    prelude, prelude_blocks = cur, list(blocks)
    for p in range(C.N_PASSES):
        if p > 0:
            bank = blocks[len(prelude_blocks) + 1:]
            bank_out = cur
            if not carry_final:
                cur = prelude
            blocks[:] = prelude_blocks
        for ip in range(C.LOOP_START, C.LOOP_END):
            if p == 0 or reuse_slot:
                il = ip
            else:
                il = C.N_LAYERS + (p - 1) * (C.LOOP_END - C.LOOP_START) + (ip - C.LOOP_START)
            msg = None if p == 0 else dict(bank=list(bank), bank_out=bank_out, layer=ip)
            visit(il, ip, p, msg)
    for il in range(C.LOOP_END, C.N_LAYERS):
        visit(il, il, 0, None)
    return visits


def toy_forward(fx, sched, emb, state, positions):
    """Toy numeric model on the schedule: each visit, per position t:
    out = c0*x + c1*hist(slot) + c2*mean(blocks) + c3*mean(message states); hist(slot) = this slot's input at t-1.
    state: dict slot -> last input (the slot's 'conv/KV history'). Returns final outputs per position."""
    vals = {"emb": list(emb)}
    outs_by_pos = []
    for t in positions:
        env = {"emb": emb[t]}
        for v in sched:
            co = fx["coef"][v["layer"]]
            x = env[v["input"]]
            hist = state.get(v["slot"], 0.0)
            bl = [env[b] for b in v["completed_blocks"]]
            bmean = math.fsum(bl) / len(bl) if bl else 0.0
            if v["message"] is not None:
                ms = [env[b] for b in v["message"]["bank"]] + [env[v["message"]["bank_out"]]]
                mmean = math.fsum(ms) / len(ms)
            else:
                mmean = 0.0
            out = co[0] * x + co[1] * hist + co[2] * bmean + co[3] * mmean
            state[v["slot"]] = x
            env["out(L%d,p%d)" % (v["layer"], v["pass_"])] = out
        outs_by_pos.append(env["out(L%d,p%d)" % (C.N_LAYERS - 1, 0)])
    return outs_by_pos


def f5(fx, carry_final=False, reuse_slot=False):
    sched = schedule(carry_final, reuse_slot)
    n = fx["n_prefill"]
    whole = toy_forward(fx, sched, fx["emb"], {}, range(n + 1))
    st = {}
    pre = toy_forward(fx, sched, fx["emb"], st, range(n))
    slots_after_prefill = sorted(st.keys())
    cont = toy_forward(fx, sched, fx["emb"], st, range(n, n + 1))
    fresh_state = {}
    fresh_slots_before = sorted(fresh_state.keys())
    req2 = toy_forward(fx, sched, fx["emb2"], fresh_state, range(n + 1))
    return dict(schedule=sched, n_slots=len({v["slot"] for v in sched}), whole=whole, split=pre + cont,
                slots_after_prefill=slots_after_prefill, fresh_slots_before=fresh_slots_before, req2=req2)


# ---------------------------------------------------------------- F6: head and stop
def head_choice(logits, unpad=True, cap=True):
    n = C.N_GENUINE if unpad else len(logits)
    best, best_v = None, None
    for i in range(n):
        v = C.LOGIT_CAP * math.tanh(logits[i] / C.LOGIT_CAP) if cap else logits[i]
        if best_v is None or v > best_v:
            best, best_v = i, v
    return best, best_v


def stop_step(emitted, prompt_len):
    for i, tok in enumerate(emitted):
        if tok == C.EOS:
            return dict(n_emitted=i + 1, reason="eos")
        if prompt_len + i + 1 >= C.MAX_POSITIONS:
            return dict(n_emitted=i + 1, reason="length")
    return dict(n_emitted=len(emitted), reason="open")
