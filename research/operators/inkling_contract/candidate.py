"""Candidate for experiments/20261202-253-inkling-contract.

- F1, F2, F3 run the PR #230 code on main UNCHANGED: experiments/20261121-228-inkling-layer0-fidelity/inkcore.py
  and run.py (`Experts.get` for the w13 split, `rn32_gain` for the gain fold, the router and weight formulas).
- F4, F5, F6 are small numpy readers written from the transformers PR 51050 reading at 6173a2f6
  (modeling_inkling2_loop.py: Inkling2LoopShortConvolution / DynamicShortConvolution, the loop in
  Inkling2LoopTextModel.forward, the head in Inkling2LoopForCausalLM), not from the llama.cpp reading the oracle uses.
`swap=True` exchanges gate and up in both #230 arms (control C1); other flags are the other registered controls."""
import os
import sys

import numpy as np

import contract as C

_HERE = os.path.dirname(os.path.abspath(__file__))
_EXP228 = os.path.normpath(os.path.join(_HERE, "..", "..", "..", "experiments", "20261121-228-inkling-layer0-fidelity"))
sys.path.insert(0, _EXP228)
import inkcore as ic  # noqa: E402  (PR #230, unchanged)
import run as run228  # noqa: E402  (PR #230, unchanged; module import only defines functions)


# ---------------------------------------------------------------- F1 (both #230 arms)
def f1(fx, packed_w13, scales_w13, packed_w2, scales_w2, swap=False):
    d, ff = fx["d"], fx["ff"]
    EX = object.__new__(run228.Experts)
    EX.c13 = np.array(packed_w13, dtype=np.uint8).reshape(1, 2 * ff, d // 2)
    EX.s13 = np.array(scales_w13, dtype=np.uint8).reshape(1, 2 * ff, d // 16)
    EX.c2 = np.array(packed_w2, dtype=np.uint8).reshape(1, d, ff // 2)
    EX.s2 = np.array(scales_w2, dtype=np.uint8).reshape(1, d, ff // 16)
    EX.f13 = np.array([fx["amax13"] / fx["den13"]])
    EX.f2 = np.array([fx["amax2"] / fx["den2"]])
    gate, up, down = EX.get(0)
    if swap:
        gate, up = up, gate
    u = np.array(fx["u"], dtype=np.float64)[None, :]
    g_mlp = np.array(fx["gain"], dtype=np.float64)
    # arm A: #230 float reference (run.py pass 2, float part)
    m_f = u * g_mlp
    gg = m_f @ gate.T
    uu = m_f @ up.T
    hh = ic.fA(gg) * ic.fB(uu)
    ye = hh @ down.T
    A = dict(g=gg[0].tolist(), u=uu[0].tolist(), h=hh[0].tolist(), y=ye[0].tolist())
    # arm B: #230 integer arm (run.py: Em, exponents over the tensor, rne weights, rq, key_of, TA/TB, down)
    mx_u = float(np.max(np.abs(u)))
    Em = 9
    while mx_u * 2.0 ** Em > 2047:
        Em -= 1
    m_i = np.clip(ic.rne(2.0 ** Em * u).astype(np.int64), -2047, 2047)
    gp, upi = run228.rn32_gain(gate, g_mlp), run228.rn32_gain(up, g_mlp)
    eg = ic.exponent_of(float(np.max(np.abs(gp))))
    eu = ic.exponent_of(float(np.max(np.abs(upi))))
    ed = ic.exponent_of(float(np.max(np.abs(down))))
    Wg = ic.rne(2.0 ** eg * gp).astype(np.int64)
    Wu = ic.rne(2.0 ** eu * upi).astype(np.int64)
    Wd = ic.rne(2.0 ** ed * down).astype(np.int64)
    kg, ku = Em + eg - 8, Em + eu - 8
    kd = (ic.E_A + ic.E_B) + ed - 12
    gw = ic.rq(ic.imatmul(m_i, Wg.T, "gate"), kg)
    uw = ic.rq(ic.imatmul(m_i, Wu.T, "up"), ku)
    keyA, _ = ic.key_of(gw)
    keyB, _ = ic.key_of(uw)
    prod = ic.tab(ic.TA, keyA) * ic.tab(ic.TB, keyB)
    y = ic.rq(ic.imatmul(prod, Wd.T, "down"), kd)
    B = dict(Em=Em, eg=eg, eu=eu, ed=ed, m=m_i[0].tolist(), gw=gw[0].tolist(), uw=uw[0].tolist(),
             keyA=keyA[0].tolist(), keyB=keyB[0].tolist(), prod=prod[0].tolist(), y=y[0].tolist(),
             w_outside_13bit=int(sum((np.abs(W) > 4095).sum() for W in (Wg, Wu, Wd))))
    return A, B


# ---------------------------------------------------------------- F2 (#230 router, weights, tie rule)
def topk(score, k, tie):
    if tie == "lowest":
        return ic.topk_lowest(score, k)
    n = score.shape[1]
    rev = score[:, ::-1]
    idx = np.argsort(-rev, axis=1, kind="stable")[:, :k]
    return np.sort(n - 1 - idx, axis=1)


def f2_int(fx, tie="lowest"):
    m_i = np.array(fx["m_i"], dtype=np.int64)[None, :]
    Wr_i = np.array(fx["wr_i"], dtype=np.int64)
    acc = ic.imatmul(m_i, Wr_i.T, "router")
    lw = ic.rq(acc, fx["kr"])
    ly = np.floor_divide(lw, 8)
    l3 = lw - 8 * ly
    lr = 8 * np.clip(ly, -2047, 2047) + l3
    s_i = ic.tab(ic.SIG, lr)
    sc_i = s_i + np.array(fx["b_i"], dtype=np.int64)[None, :]
    sel = topk(sc_i, 8, tie)
    sw = np.take_along_axis(s_i, sel, 1)
    S = sw.sum(1, keepdims=True)
    w = np.floor_divide(2 * 8 * (2 ** 13) * sw + S, 2 * S)
    return dict(lr=lr[0].tolist(), s=s_i[0].tolist(), corrected=sc_i[0].tolist(), sel=sel[0].tolist(),
                w=w[0].tolist())


def f2_float(fx, tie="lowest"):
    m_f = np.array(fx["m_f"])[None, :]
    Wr = np.array(fx["wr_f"])
    logit = m_f @ Wr.T
    s = ic.sigmoid(logit)
    c = s + np.array(fx["b_f"])[None, :]
    sel = topk(c, 8, tie)
    sw = np.take_along_axis(s, sel, 1)
    w = 8.0 * sw / (sw.sum(1, keepdims=True) + 1e-20)
    return dict(logit=logit[0].tolist(), s=s[0].tolist(), corrected=c[0].tolist(), sel=sel[0].tolist(),
                w=w[0].tolist())


# ---------------------------------------------------------------- F3 (#230 rounding helpers)
def f3(fx):
    pi = np.array(fx["pi"])
    e = ic.exponent_of(float(np.max(np.abs(pi))))
    w_rne = ic.rne(2.0 ** e * pi).astype(np.int64)
    w_rha = ic.rha(2.0 ** e * pi).astype(np.int64)
    rq_out = ic.rq(np.array(fx["acc"], dtype=np.int64), fx["rq_k"])
    fold = run228.rn32_gain(np.array(fx["v"])[None, :], np.array(fx["g"]))[0]
    return dict(e=e, w_rne=w_rne.tolist(), w_rha=w_rha.tolist(), rq=rq_out.tolist(), fold=fold.tolist())


# ---------------------------------------------------------------- F4 (transformers reading, numpy)
def conv_static(x, w, state):
    """causal_conv1d_update reading: cat(state, x) along time, depthwise valid conv with weight [C, K]
    (weight index K-1 is the current token), then (out + x)/sqrt(K+1); new state = last K-1 inputs."""
    K = C.K_CONV
    full = np.concatenate([state, x], axis=0)
    T = x.shape[0]
    out = np.zeros_like(x)
    for i in range(K):
        out += full[i:i + T] * w[:, i][None, :]
    return (out + x) / np.sqrt(K + 1), full[-(K - 1):].copy()


def conv_dynamic(x, static_w, dyn, heads, state):
    """DynamicShortConvolution reading: windows[..., lag] = token `lag` steps back; weights = static_weight.T per
    head + dynamic per (token, head, lag); (sum + x)/sqrt(2K+1)."""
    K = C.K_CONV
    T, Cc = x.shape
    full = np.concatenate([state, x], axis=0)
    sw = np.array(static_w)                       # [K, C], index = lag
    dw = np.array(dyn).reshape(T, heads, K)       # [T, H, K]
    per = Cc // heads
    out = np.zeros_like(x)
    for lag in range(K):
        xs = full[K - 1 - lag:K - 1 - lag + T]    # [T, C]
        tap = sw[lag][None, :] + np.repeat(dw[:, :, lag], per, axis=1)
        out += tap * xs
    return (out + x) / np.sqrt(2 * K + 1), full[-(K - 1):].copy()


def f4(fx, stale=False):
    T, Cc, sp = fx["T"], fx["C"], fx["split"]
    res = {}
    z = np.zeros((C.K_CONV - 1, Cc))
    for key, cv in sorted(fx["convs"].items()):
        x = np.array(cv["x"])
        dyn = np.array(cv["dyn"]) if cv["dynamic"] else None

        def run(xx, dd, st):
            if cv["dynamic"]:
                return conv_dynamic(xx, cv["static_w"], dd, cv["heads"], st)
            return conv_static(xx, np.array(cv["w"]), st)

        whole, hw = run(x, dyn, z)
        pre, hp = run(x[:sp], dyn[:sp] if dyn is not None else None, z)
        cont, hc = run(x[sp:], dyn[sp:] if dyn is not None else None, hp)
        steps, h = [], hp
        for t in range(sp, T):
            o, h = run(x[t:t + 1], dyn[t:t + 1] if dyn is not None else None, h)
            steps.append(o[0])
        start2 = hw if stale else z
        x2 = np.array(cv["x2"])
        d2 = np.array(cv["dyn2"]) if cv["dynamic"] else None
        req2, _ = run(x2, d2, start2)
        res[key] = dict(input=x.tolist(), output=whole.tolist(), history_after_prefill=hp.tolist(),
                        history_after_whole=hw.tolist(), split_output=np.concatenate([pre, cont]).tolist(),
                        step_output=np.concatenate([pre, np.array(steps)]).tolist(), history_after_split=hc.tolist(),
                        req2_start_history=start2.tolist(), req2_output=req2.tolist())
    return res


# ---------------------------------------------------------------- F5 (transformers loop reading)
def schedule(carry_final=False, reuse_slot=False):
    n_loop = C.LOOP_END - C.LOOP_START
    visits = []
    hidden = "emb"
    block_states = []

    def layer(idx, p, cache_offset, messages):
        nonlocal hidden
        rec = dict(layer=idx, pass_=p, slot=idx + cache_offset, input=hidden, completed_blocks=list(block_states),
                   message=messages)
        boundary = idx % C.BLOCK == 0
        if boundary:
            block_states.append(hidden)
        rec["partial_block_reset"] = boundary
        rec["blocks_after"] = list(block_states)
        visits.append(rec)
        hidden = "out(L%d,p%d)" % (idx, p)

    for idx in range(C.LOOP_START):
        layer(idx, 0, 0, None)
    pre_hidden, pre_blocks = hidden, list(block_states)
    n_pre = len(pre_blocks)
    for idx in range(C.LOOP_START, C.LOOP_END):
        layer(idx, 0, 0, None)
    for loop_idx in range(1, C.N_PASSES):
        prev_blocks = block_states[n_pre + 1:]
        prev_hidden = hidden
        if not carry_final:
            hidden = pre_hidden
        block_states[:] = pre_blocks
        cache_offset = 0 if reuse_slot else C.N_LAYERS + (loop_idx - 1) * n_loop - C.LOOP_START
        for idx in range(C.LOOP_START, C.LOOP_END):
            layer(idx, loop_idx, cache_offset, dict(bank=list(prev_blocks), bank_out=prev_hidden, layer=idx))
    for idx in range(C.LOOP_END, C.N_LAYERS):
        layer(idx, 0, 0, None)
    return visits


def toy(fx, sched, emb, cache, positions):
    """Same toy layer as the contract states (out = c0 x + c1 hist(slot) + c2 mean(blocks) + c3 mean(messages)),
    vectorised over the visits of one position; cache maps slot -> last input."""
    outs = []
    coef = np.array(fx["coef"])
    for t in positions:
        env = {"emb": emb[t]}
        for v in sched:
            c0, c1, c2, c3 = coef[v["layer"]]
            x = env[v["input"]]
            hist = cache.get(v["slot"], 0.0)
            bl = np.array([env[b] for b in v["completed_blocks"]])
            bm = float(np.sum(bl) / len(bl)) if len(bl) else 0.0
            if v["message"] is not None:
                ms = np.array([env[b] for b in v["message"]["bank"]] + [env[v["message"]["bank_out"]]])
                mm = float(np.sum(ms) / len(ms))
            else:
                mm = 0.0
            cache[v["slot"]] = x
            env["out(L%d,p%d)" % (v["layer"], v["pass_"])] = c0 * x + c1 * hist + c2 * bm + c3 * mm
        outs.append(env["out(L%d,p0)" % (C.N_LAYERS - 1)])
    return outs


def f5(fx, carry_final=False, reuse_slot=False, stale=False):
    sched = schedule(carry_final, reuse_slot)
    n = fx["n_prefill"]
    whole = toy(fx, sched, fx["emb"], {}, range(n + 1))
    cache = {}
    pre = toy(fx, sched, fx["emb"], cache, range(n))
    slots_after_prefill = sorted(cache.keys())
    cont = toy(fx, sched, fx["emb"], cache, range(n, n + 1))
    fresh = dict(cache) if stale else {}
    fresh_before = sorted(fresh.keys())
    req2 = toy(fx, sched, fx["emb2"], fresh, range(n + 1))
    return dict(schedule=sched, n_slots=len({v["slot"] for v in sched}), whole=whole, split=pre + cont,
                slots_after_prefill=slots_after_prefill, fresh_slots_before=fresh_before, req2=req2)


# ---------------------------------------------------------------- F6 (head)
def head_choice(logits, unpad=True, cap=True):
    x = np.array(logits)
    if unpad:
        x = x[:C.N_GENUINE]
    if cap:
        x = C.LOGIT_CAP * np.tanh(x / C.LOGIT_CAP)
    i = int(np.argmax(x))  # numpy argmax returns the first (lowest) index among ties
    return i, float(x[i])


def stop_step(emitted, prompt_len):
    arr = np.array(emitted)
    hits = np.nonzero(arr == C.EOS)[0]
    eos_at = int(hits[0]) + 1 if len(hits) else None
    len_at = C.MAX_POSITIONS - prompt_len
    cands = [(eos_at, "eos")] if eos_at else []
    if len_at <= len(emitted):
        cands.append((len_at, "length"))
    if not cands:
        return dict(n_emitted=len(emitted), reason="open")
    n, why = min(cands)
    return dict(n_emitted=n, reason=why)
