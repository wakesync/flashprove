"""Router-only membership diagnostic (PREREG.md). One fresh process per receipt.

Usage: diag.py CACHE_DIR OUT_JSON
Step 1 reproduces W's fixed router exactly (stop on any difference); step 2 decomposes the
router-logit error; step 3 evaluates R1, R2, R3 and the BF16 context arms. No expert tensor is read.
"""
import datetime as dt
import json
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
F = EXP/'20261121-228-inkling-layer0-fidelity'
R = EXP/'20261202-254-inkling-router-repair'
W = EXP/'20261202-262-inkling-router-input'
for p in (F, R, W): sys.path.insert(0, str(p))
import inkcore as ic  # noqa: E402  F
import run as base  # noqa: E402  F
from router import HI, LO, Q, route, table  # noqa: E402  R
from candidate import convert  # noqa: E402  R
import widened  # noqa: E402  W

SETS = {'original': (2426, 26, 24), 'heldout': (199, 2, 1)}
LADDER = {'R1': (10, 32767, 4095), 'R2': (10, 32767, 16383), 'R3': (12, 131071, 16383)}


def now(): return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')


def check(ok, msg):
    if not ok: raise ValueError(msg)


def load(p): return json.loads(Path(p).read_bytes())


def bf16r(x):
    """Round float64 to the nearest BF16 value (8 significant bits, ties to even)."""
    m, e = np.frexp(x)
    return np.ldexp(np.rint(np.ldexp(m, 8)), e-8)


def rms(x): return float(np.sqrt(np.mean(np.square(x))))


def inputs(d, which):
    held = which == 'heldout'; td = d/('held-t' if held else 't')
    prompts = load(d/('heldout.json' if held else 'original-prompts.json'))['prompts']
    man = load(td/'embed_rows.json'); rows = ic.bf16((td/'embed_rows.bin').read_bytes(), (man['n'], 2304)); rix = {i: j for j, i in enumerate(man['ids'])}
    gain = ic.bf16(base.rd(td, 'model.llm.embed_norm.weight'), (2304,))
    g = ic.bf16(base.rd(td, base.L0+'mlp_norm.weight'), (2304,))
    wr = ic.bf16(base.rd(td, base.L0+'mlp.gate.weight'), (128, 2304)); bias = ic.f32(base.rd(td, base.L0+'mlp.gate.bias'), (128,))
    Wt = base.load_attn(td); us = []; spans = []; n = 0
    for p in prompts:
        x = ic.rms(rows[[rix[i] for i in p['token_ids']]])*gain
        u, _ = ic.layer0_mlp_input(x, Wt, base.CFG); us.append(u); spans.append((p['id'], n, n+len(u))); n += len(u)
    return np.concatenate(us), g, wr, bias, spans


def flips_of(ref, sel): return np.flatnonzero((ref != sel).any(1))


def per_prompt(pos, spans): return {pid: int(((pos >= a) & (pos < b)).sum()) for pid, a, b in spans}


def ladder_point(U, wrp, bias, t, q, rlim, wlim):
    raw = convert(U, q, 'router input'); clip = int((np.abs(raw) > rlim).sum()); r = np.clip(raw, -rlim, rlim)
    e = ic.exponent_of(float(np.max(np.abs(wrp))), wlim); wi = convert(wrp, e, 'Wr'); wout = int((np.abs(wi) > wlim).sum())
    k = q+e-12; bound = 2304*int(np.max(np.abs(r)))*int(np.max(np.abs(wi))) + (1 << (k-1))
    check(bound < 2**53 and 0 < k < 63, 'accumulation bound')
    key = ic.rq(ic.imatmul(r, wi.T, 'router'), k); dom = int(((key < LO) | (key >= HI)).sum()); keyc = np.clip(key, LO, HI-1)
    sel, w, score, bi = route(keyc, bias, t)
    return dict(sel=sel, key=key, score=score, e=e, k=k, events=dict(input_clip=clip, weight_range=wout, key_domain=dom),
                input_bits=int(np.ceil(np.log2(int(np.max(np.abs(r)))+1)))+1, weight_bits=int(np.ceil(np.log2(int(np.max(np.abs(wi)))+1)))+1,
                accumulator_bound=bound, accumulator_bits=int(bound).bit_length()+1, w=w, bi=bi, r=r)


def one_set(d, which, t, w1):
    n, base_flips, limit = SETS[which]
    U, g, wr, bias, spans = inputs(d, which); check(len(U) == n, 'token count')
    mf = U*g; Lf = mf@wr.T; sf = ic.sigmoid(Lf); fscore = sf+bias; fsel = ic.topk_lowest(fscore, 8)
    # Step 1: W's fixed router, recomputed router-only.
    wrp = base.rn32_gain(wr, g); er = ic.exponent_of(float(np.max(np.abs(wrp)))); wr_i = convert(wrp, er, 'Wr')
    check(not (np.abs(wr_i) > 4095).any(), 'router weight outside 13-bit')
    kr = 8+er-12; r = widened.router_input(U); key = widened.project(r, wr_i, kr); sel, w, score, bi = route(key, bias, t)
    pos = flips_of(fsel, sel)
    got = dict(m_router=base.sha(r), router_key=base.sha(key), sel_i=base.sha(sel), w_i=base.sha(w), bias_i=base.sha(bi), corrected_scores=base.sha(score), table=base.sha(t))
    ref = w1['sets'][which]
    repro = dict(hashes={k: got[k] == ref['hashes'][k] for k in got}, float_choice=base.sha(fsel) == ref['float_choice_sha256'],
                 flips=int(len(pos)), mismatch_positions=pos.tolist() == ref['mismatch_positions'], router_exponent=er == ref['weight_exponents']['r'], router_shift=kr == ref['shifts']['router'])
    check(all(repro['hashes'].values()) and repro['float_choice'] and repro['mismatch_positions'] and repro['router_exponent'] and repro['router_shift'] and len(pos) == base_flips, 'baseline not reproduced: '+which)
    # Step 2: decomposition (logit units).
    Lfold = U@wrp.T; wdq = wr_i/2.**er; Lw = U@wdq.T; La = (r/2.**8)@wdq.T; Lkey = key/2.**12
    comp = dict(gain_fold=Lfold-Lf, weight_quant=Lw-Lfold, input_quant=La-Lw, key_requant=Lkey-La)
    total = Lkey-Lf; check(np.allclose(sum(comp.values()), total, rtol=0, atol=1e-9), 'decomposition closes')
    sig_err = t[key-LO]/float(Q)-ic.sigmoid(Lkey); bias_err = bi/float(Q)-bias
    score_err = score/float(Q)-fscore
    gf = ic.kth_gap(fscore, 8); gi = ic.kth_gap(score, 8)/Q
    detail = []
    for i in pos.tolist():
        a = sorted(set(fsel[i].tolist())-set(sel[i].tolist())); b = sorted(set(sel[i].tolist())-set(fsel[i].tolist()))
        pid = next(p for p, lo, hi in spans if lo <= i < hi); lo = next(lo for p, lo2, hi in spans for lo in [lo2] if lo2 <= i < hi)
        ex = a+b
        detail.append(dict(position=i, prompt=pid, token=i-lo, float_only=a, integer_only=b, gap_f64=float(gf[i]), gap_integer=float(gi[i]),
                           float_margin_swapped=[float(fscore[i, x]-fscore[i, y]) for x, y in zip(a, b)],
                           integer_margin_swapped=[float((score[i, x]-score[i, y])/Q) for x, y in zip(a, b)],
                           score_error={str(x): float(score_err[i, x]) for x in ex},
                           logit_error={str(x): {k: float(v[i, x]) for k, v in comp.items()} | dict(total=float(total[i, x])) for x in ex},
                           sigmoid_table_error={str(x): float(sig_err[i, x]) for x in ex}))
    margins = np.array([x['gap_f64'] for x in detail])
    gap_counts = {f'lt_{th:g}': int((gf < th).sum()) for th in (1e-5, 1e-4, 1e-3, 1e-2)}
    decomposition = dict(logit_rms={k: rms(v) for k, v in comp.items()} | dict(total=rms(total)),
                         logit_maxabs={k: float(np.max(np.abs(v))) for k, v in comp.items()} | dict(total=float(np.max(np.abs(total)))),
                         sigmoid_table_rms=rms(sig_err), sigmoid_table_maxabs=float(np.max(np.abs(sig_err))),
                         bias_rounding_maxabs=float(np.max(np.abs(bias_err))), score_error_rms=rms(score_err), score_error_maxabs=float(np.max(np.abs(score_err))),
                         flip_gap_f64=dict(min=float(margins.min()), median=float(np.median(margins)), max=float(margins.max())),
                         all_token_gap_f64=dict(min=float(gf.min()), median=float(np.median(gf)), **gap_counts))
    # BF16 context arms.
    a16 = bf16r(mf); acc = a16@wr.T
    ctx = {}
    for name, L in [('R0_bf16', bf16r(acc)), ('R0_bf16_acc', acc)]:
        s = ic.topk_lowest(ic.sigmoid(L)+bias, 8); p = flips_of(fsel, s)
        ctx[name] = dict(flips=int(len(p)), tokens=n, limit=limit, exceeds_limit=bool(len(p) > limit), positions=p.tolist(), overlap_with_baseline=int(len(set(p.tolist()) & set(pos.tolist()))),
                         logit_error_rms=rms(L-Lf), logit_error_maxabs=float(np.max(np.abs(L-Lf))), per_prompt=per_prompt(p, spans), choice_sha256=base.sha(s))
    # Step 3: ladder.
    lad = {}
    for name, (q, rlim, wlim) in LADDER.items():
        x = ladder_point(U, wrp, bias, t, q, rlim, wlim); p = flips_of(fsel, x['sel']); before = set(pos.tolist()); after = set(p.tolist())
        lt = x['key']/2.**12-Lf
        lad[name] = dict(input_q=q, input_limit=rlim, weight_limit=wlim, weight_exponent=x['e'], shift=x['k'], flips=int(len(p)), tokens=n, limit=limit,
                         events=x['events'], max_input_bits=x['input_bits'], max_weight_bits=x['weight_bits'], accumulator_bound=x['accumulator_bound'], accumulator_bits=x['accumulator_bits'],
                         clears=bool(len(p) <= limit and not any(x['events'].values()) and x['accumulator_bound'] < 2**53),
                         positions=p.tolist(), transitions=dict(recovered=len(before-after), introduced=len(after-before), retained=len(before & after)),
                         logit_error_rms=rms(lt), logit_error_maxabs=float(np.max(np.abs(lt))), score_error_maxabs=float(np.max(np.abs(x['score']/float(Q)-fscore))),
                         per_prompt=per_prompt(p, spans), hashes=dict(router_input=base.sha(x['r']), router_key=base.sha(x['key']), sel_i=base.sha(x['sel']), w_i=base.sha(x['w'])))
    return dict(tokens=n, limit=limit, reproduction=repro, baseline=dict(flips=int(len(pos)), positions=pos.tolist(), router_exponent=er, router_shift=kr, per_prompt=per_prompt(pos, spans)),
                flips=detail, decomposition=decomposition, context=ctx, ladder=lad)


def main(d, out):
    check(np.__version__ == '2.3.5', 'NumPy version'); np.seterr(over='raise', invalid='raise', divide='raise', under='ignore')
    check(not out.exists(), 'receipt exists'); rec = dict(utc_start=now(), status='STOP')
    try:
        t = table(); w1 = load(W/'runs/candidate-1.json')
        rec['sets'] = {s: one_set(d, s, t, w1) for s in SETS}
        S = rec['sets']
        structural = any(S[s]['context']['R0_bf16']['exceeds_limit'] for s in SETS)
        go = [k for k in LADDER if all(S[s]['ladder'][k]['clears'] for s in SETS)]
        rec['decision'] = dict(structural_stop=structural, clearing_configs=go, verdict='STOP (structural)' if structural else ('GO' if go else 'STOP (precision)'))
        rec['status'] = 'PASS'  # execution integrity only
    finally:
        rec['utc_end'] = now()
        with out.open('x') as f: json.dump(rec, f, indent=1, allow_nan=False)


if __name__ == '__main__':
    main(Path(sys.argv[1]), Path(sys.argv[2]))
