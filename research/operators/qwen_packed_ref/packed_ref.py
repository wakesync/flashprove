#!/usr/bin/env python3
"""CPU reference of the packed DeltaNet trace of ONE V head (issue #240). Research only: no proof, no relation.

What it does, per token: takes the harness head's integer values (PR #68 `real_head.py` IntHead, the M2 contract,
F = 12, imported unchanged), lays out every array that DESIGN 7.3 / `research/operators/qwen_m3/count_m3.py`
`deltanet_limbs('per_token')` counts, as balanced signed-byte limbs, recomposes each value from its limbs and compares
it with the integer laid out (not necessarily an M2 output), checks representability and counts fixed-width slots. It also lays
out the scalars and the floor remainders that the head's relations need and the design does not list (PREREG B, C).

Layout of one value with n limbs: l = ((x + 128) mod 256) - 128, x <- (x - l) / 256, n times. The value is in its
class iff nothing is left after n limbs (2 limbs: -32,896 .. 32,639; 3 limbs: -8,421,504 .. 8,355,711).

Usage:
  packed_ref.py controls <out.json>
  packed_ref.py debug  <pr231_data_dir> <own_data_dir> <out.json>    synthetic in_proj outputs, seed 240 (debug only)
  packed_ref.py real   <pr231_data_dir> <own_data_dir> <out.json>    registered input (refuses to overwrite)
"""
import datetime, hashlib, importlib.util, json, math, os, sys
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "experiments" / "20261109-8-qwen-real-weights"))
import real_head as RH  # noqa: E402  (PR #68, unchanged)

_spec = importlib.util.spec_from_file_location("count_m3", str(ROOT / "research/operators/qwen_m3/count_m3.py"))
CM = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(CM)

D, F, T = 128, 12, 4
ONE = 1 << F
TOKENS = [760, 6511, 314, 14898]          # first 4 of q1_forward.py FIXTURE
P = "model.language_model."
GAIN_EXP = 8                               # PR #231 summary: gain_sqrt128 exponent 8
DESIGN_TOTAL = None                        # filled from count_m3 at run time


# ---------------------------------------------------------------- limbs
def limbs(x, n):
    """x: int64 array. Returns (digits (n, ...), residue). Exact integer arithmetic."""
    x = np.asarray(x, dtype=np.int64).copy()
    ds = []
    for _ in range(n):
        l = np.mod(x + 128, 256) - 128
        ds.append(l)
        x = (x - l) // 256
    return np.stack(ds), x


def recompose(ds):
    acc = np.zeros(ds.shape[1:], dtype=np.int64)
    for i in range(ds.shape[0] - 1, -1, -1):
        acc = acc * 256 + ds[i]
    return acc


def class_bounds(n):
    hi = sum(127 * 256 ** i for i in range(n)); lo = -sum(128 * 256 ** i for i in range(n))
    return lo, hi


def min_limbs(m_lo, m_hi):
    n = 1
    while True:
        lo, hi = class_bounds(n)
        if lo <= m_lo and m_hi <= hi: return n
        n += 1


# ---------------------------------------------------------------- the arrays
# (name, group, limbs per value, multiplier per V head per token (values), design limbs per value or None, divisor or None)
# group A: arrays the design lists; B: scalars (design: flat 16); C: remainders the design does not list.
LAYOUT = [
    ("S", "A", 3, D * D, 3, None),
    ("rS", "A", 2, D * D, 2, ONE),
    ("conv_v", "A", 3, D, 3, None),
    ("v", "A", 3, D, 3, None),
    ("M", "A", 3, D, 3, None),
    ("delta", "A", 3, D, 3, None),
    ("o", "A", 3, D, 3, None),
    ("w", "A", 2, D, 2, None),
    ("s_gate", "A", 2, D, 2, None),
    ("t", "A", 3, D, 3, None),
    ("y", "A", 4, D, 4, None),
    ("conv_q", "A", 3, D / 3, 3, None),
    ("conv_k", "A", 3, D / 3, 3, None),
    ("silu_q", "A", 2, D / 3, 2, None),
    ("silu_k", "A", 2, D / 3, 2, None),
    ("q_hat", "A", 2, D / 3, 2, None),
    ("k_hat", "A", 2, D / 3, 2, None),
    ("a", "B", 2, 1, None, None), ("beta", "B", 2, 1, None, None),
    ("on_sigma", "B", 3, 1, None, None), ("on_Rc", "B", 5, 1, None, None), ("on_e1", "B", 3, 1, None, None),
    ("on_e2", "B", 3, 1, None, None), ("on_rr", "B", 3, 1, None, "on_sigma"), ("on_gap", "B", 3, 1, None, None),
    ("qn_sigma", "B", 3, 1, None, None), ("qn_e1", "B", 3, 1, None, None), ("qn_e2", "B", 3, 1, None, None),
    ("kn_sigma", "B", 3, 1, None, None), ("kn_e1", "B", 3, 1, None, None), ("kn_e2", "B", 3, 1, None, None),
    ("rM", "C", 4, D, None, 1 << 24), ("rdelta", "C", 2, D, None, ONE), ("ro", "C", 2, D, None, ONE),
    ("rconv_v", "C", 2, D, None, ONE), ("rw", "C", 4, D, None, 1 << 24), ("rt", "C", 2, D, None, ONE),
    ("ry", "C", 2, D, None, 1 << GAIN_EXP),
    ("rconv_q", "C", 2, D / 3, None, ONE), ("rconv_k", "C", 2, D / 3, None, ONE),
    ("rem_qhat", "C", 5, D / 3, None, "2s"), ("rem_khat", "C", 3, D / 3, None, "2s"),
]
DESIGN_SCALARS = 16


def design_limbs():
    d = CM.deltanet_limbs("per_token")
    return d


# ---------------------------------------------------------------- inputs
def load_inputs(src, own, synthetic=False):
    def bf(path, shape): return RH.load_bf16(path, shape)
    stream = json.load(open(ROOT / "experiments/20261109-8-qwen-real-weights/runs/stream-stock.json"))
    shapes = {}
    for v in stream["shards"].values():
        for k, t in v["tensors"].items(): shapes[k] = t["shape"]
    L = {}
    for n in ("A_log", "conv1d.weight", "dt_bias", "in_proj_a.weight", "in_proj_b.weight", "in_proj_qkv.weight",
              "in_proj_z.weight", "norm.weight"):
        name = P + "layers.0.linear_attn." + n
        L["linear_attn." + n] = bf(Path(src) / (name + ".bin"), shapes[name])
    name = P + "layers.0.input_layernorm.weight"
    L["input_layernorm.weight"] = bf(Path(own) / (name + ".bin"), shapes[name])
    Mt = np.frombuffer((Path(src) / "M.i32").read_bytes(), dtype="<i4").reshape(595, 8192).astype(np.int64)
    gain_int = Mt[0, 1536:1664].copy()
    if synthetic:
        rng = np.random.default_rng(240)
        qkv = rng.standard_normal((T, 10240)) * 4.0; z = rng.standard_normal((T, 6144)) * 4.0
        a = rng.standard_normal((T, 48)) * 2.0; b = rng.standard_normal((T, 48)) * 2.0
    else:
        emb = {t: bf(Path(own) / f"embed_row_{t}.bin", (5120,)) for t in TOKENS}
        _, _, qkv, z, a, b = RH.inproj(L, emb, TOKENS)
    xq, xk, xv, ar, br, zz, Wc, A, dtb, gain = RH.heads(L, qkv, z, a, b)
    h = slice(0, 1)
    # gain_int check: PR #231's row 0 entries equal RNE(2^8 sqrt(128) gain) of the tensor read here
    gchk = np.rint(gain * math.sqrt(D) * 2.0 ** GAIN_EXP).astype(np.int64)
    if not np.array_equal(gchk, gain_int): raise SystemExit("STOP: gain_int differs from RNE(2^8 sqrt(128) gain)")
    return dict(xq=xq[:, h], xk=xk[:, h], xv=xv[:, h], ar=ar[:, h], br=br[:, h], z=zz[:, h], Wc=Wc[:, h], A=A[h],
                dtb=dtb[h], gain=gain, gain_int=gain_int)


# ---------------------------------------------------------------- the trace
def isqrt_parts(n2, eps):
    n = int(n2) + eps; s = math.isqrt(n)
    return s, n - s * s, s * s + 2 * s - n


def compare_y(actual, target):
    if actual.shape != target.shape:
        raise ValueError("output shape mismatch")
    delta = actual - target
    return dict(mismatches=int(np.count_nonzero(delta)), max_abs_difference=int(np.abs(delta).max()),
                coordinates=int(delta.size))


def trace(inp):
    ih = RH.IntHead(F, 12, H=1)
    Wi = np.rint(inp["Wc"] * (1 << ih.TAP)).astype(np.int64)            # (3, 1, D, 4)
    S = np.zeros((1, D, D), dtype=np.int64)
    hist = [[np.zeros((1, D), dtype=np.int64)] * 4 for _ in range(3)]
    gi = inp["gain_int"]
    toks, checks = [], []
    ref = list(RH.run_int(ih, inp["xq"], inp["xk"], inp["xv"], inp["ar"], inp["br"], inp["z"], inp["Wc"], inp["A"],
                          inp["dtb"], inp["gain"], {}))
    for t in range(T):
        xs = [ih.q(inp["xq"][t]), ih.q(inp["xk"][t]), ih.q(inp["xv"][t])]
        acc, cv, rc, sl = [], [], [], []
        for c in range(3):
            hist[c] = [xs[c]] + hist[c][:3]
            ac = sum(Wi[c][:, :, tau] * hist[c][tau] for tau in range(4))
            cc = ac // ONE
            if not np.array_equal(cc, ih.conv(hist[c], Wi[c])): raise SystemExit("conv mismatch")
            acc.append(ac); cv.append(cc); rc.append(ac - ONE * cc); sl.append(ih.silu(cc))
        qh, kh, v = ih.l2n(sl[0], ih.SQRT_D_Q12), ih.l2n(sl[1]), sl[2]
        # l2n remainders: 2 num + s = 2 s k + r, r in [0, 2 s)
        def l2rem(u, out, extra):
            s, e1, e2 = isqrt_parts((u.astype(object) ** 2).sum(), ih.EPS_L2)
            num = u.astype(object) * ONE; sd = s
            if extra: sd = s * extra; num = num * 4096
            r = 2 * num + sd - 2 * sd * out.astype(object)
            return s, e1, e2, sd, np.array([int(x) for x in r.reshape(-1)], dtype=np.int64).reshape(u.shape)
        qs, qe1, qe2, qsd, rq = l2rem(sl[0], qh, ih.SQRT_D_Q12)
        ks, ke1, ke2, ksd, rk = l2rem(sl[1], kh, None)
        ari, bri = ih.q(inp["ar"][t]), ih.q(inp["br"][t])
        a, beta = ih.gates(ari, bri, inp["A"], inp["dtb"])
        Pm = np.einsum("hi,hij->hj", kh, S)
        M, delta, Sn, o = ih.step(S, a, beta, kh, v, qh)
        rM = a[:, None] * Pm - (M << 24)
        rd = (v - M) * beta[:, None] - delta * ONE
        rS = a[:, None, None] * S + kh[:, :, None] * delta[:, None, :] - Sn * ONE
        ro = np.einsum("hi,hij->hj", qh, Sn) - o * ONE
        S = Sn
        zi = ih.q(inp["z"][t])
        y_h, w, ex = ih.gated_norm(o, zi, inp["gain"])
        sg = ih.silu(zi)                                                  # s = SiLU(z) at 2^F, derived here
        tt = (sg * w) // ONE; rt = sg * w - tt * ONE
        y = (gi[None, :] * tt) >> GAIN_EXP; ry = gi[None, :] * tt - (y << GAIN_EXP)
        Sr, orr, yr = ref[t]
        sc = lambda v_: np.array([int(v_)], dtype=np.int64)
        vals = dict(S=Sn[0], rS=rS[0], conv_v=cv[2][0], v=v[0], M=M[0], delta=delta[0], o=o[0], w=w[0], s_gate=sg[0], t=tt[0],
                    y=y[0], conv_q=cv[0][0], conv_k=cv[1][0], silu_q=sl[0][0], silu_k=sl[1][0], q_hat=qh[0], k_hat=kh[0],
                    a=sc(a[0]), beta=sc(beta[0]), on_sigma=sc(ex["sigma"][0]), on_Rc=sc(ex["Rc"][0]), on_e1=sc(ex["e1"][0]),
                    on_e2=sc(ex["e2"][0]), on_rr=sc(ex["rr"][0]), on_gap=sc(ex["gap"][0]),
                    qn_sigma=sc(qs), qn_e1=sc(qe1), qn_e2=sc(qe2), kn_sigma=sc(ks), kn_e1=sc(ke1), kn_e2=sc(ke2),
                    rM=rM[0], rdelta=rd[0], ro=ro[0], rconv_v=rc[2][0], rw=ex["rw"][0], rt=rt[0], ry=ry[0],
                    rconv_q=rc[0][0], rconv_k=rc[1][0], rem_qhat=rq[0], rem_khat=rk[0])
        checks.append(dict(token=t, S_equal_run_int=bool(np.array_equal(Sn, Sr)), o_equal_run_int=bool(np.array_equal(o, orr)),
                           m2_replay_y=compare_y(y_h, yr), packed_y=compare_y(vals['y'], yr[0])))
        divs = {"rem_qhat": 2 * qsd, "rem_khat": 2 * ksd}
        toks.append((vals, divs))
    return toks, checks


# ---------------------------------------------------------------- layout and count
def layout(toks):
    rows = []
    for name, grp, n, mult, dl, div in LAYOUT:
        mx_v = mx_l = out_cls = out_rem = rec_bad = nvals = 0
        lo_v = hi_v = None
        for vals, divs in toks:
            x = np.asarray(vals[name], dtype=np.int64).reshape(-1)
            ds, res = limbs(x, n)
            nvals += x.size
            rec_bad += int(np.count_nonzero(recompose(ds) != x))
            out_cls += int((res != 0).sum())
            mx_l = max(mx_l, int(np.abs(ds).max())); mx_v = max(mx_v, int(np.abs(x).max()))
            low, high = int(x.min()), int(x.max())
            lo_v = low if lo_v is None else min(lo_v, low)
            hi_v = high if hi_v is None else max(hi_v, high)
            if div is not None:
                if div == '2s':
                    dv = divs[name]
                elif isinstance(div, str):
                    dv = vals[div]  # reciprocal remainder: use this token's stored on_sigma
                else:
                    dv = div
                out_rem += int(((x < 0) | (x >= dv)).sum())
        exp_vals = int(round(mult * 3)) if mult != int(mult) else int(mult)
        exp_vals = exp_vals * T
        lo, hi = class_bounds(n)
        rows.append(dict(array=name, group=grp, limbs_per_value=n, design_limbs_per_value=dl,
                         built_limbs_per_v_head_per_token=n * mult,
                         design_limbs_per_v_head_per_token=(dl * mult if dl is not None else None),
                         values_laid=nvals, values_expected=exp_vals, max_abs_value=mx_v, min_value=lo_v, max_value=hi_v,
                         class_range=[lo, hi], min_limbs_needed=min_limbs(lo_v, hi_v), max_abs_limb=mx_l,
                         values_out_of_class=out_cls, remainders_out_of_exact_class=out_rem if div is not None else None,
                         recomposition_mismatches=rec_bad))
    return rows


def summarise(rows, checks, mode):
    dlim = design_limbs()
    A = sum(r["built_limbs_per_v_head_per_token"] for r in rows if r["group"] == "A")
    B = sum(r["built_limbs_per_v_head_per_token"] for r in rows if r["group"] == "B")
    C = sum(r["built_limbs_per_v_head_per_token"] for r in rows if r["group"] == "C")
    built = A + B + C
    design = dlim["total"]
    pl = json.load(open(ROOT / "experiments/20261109-32-qwen-m3-design/runs/planner-proxy.json"))
    pk = CM.packed(pl, T=1024, strategy="per_token", segments="block")
    ov = pk["overhead_factor"]
    design_entries = pk["entries_per_token"]["all_layers"]
    subst = design_entries + CM.Q["deltanet_layers"] * CM.Q["v_heads"] * (built - design) / CM.LANES * ov
    groups_design = dict(state=dlim["state"], vectors=dlim["vectors"], qk_path=dlim["qk_path"], scalars=dlim["scalars"])
    groups_built = dict(state=sum(r["built_limbs_per_v_head_per_token"] for r in rows if r["array"] in ("S", "rS")),
                        vectors=sum(r["built_limbs_per_v_head_per_token"] for r in rows if r["group"] == "A" and r["array"] in
                                    ("conv_v", "v", "M", "delta", "o", "w", "s_gate", "t", "y")),
                        qk_path=sum(r["built_limbs_per_v_head_per_token"] for r in rows if r["group"] == "A" and r["array"] in
                                    ("conv_q", "conv_k", "silu_q", "silu_k", "q_hat", "k_hat")),
                        scalars=B, remainders_not_in_design=C)
    all_in_class = all(r["values_out_of_class"] == 0 for r in rows)
    rem_ok = all((r["remainders_out_of_exact_class"] or 0) == 0 for r in rows)
    rec_ok = all(r["recomposition_mismatches"] == 0 for r in rows)
    shapes_ok = all(r["values_laid"] == r["values_expected"] for r in rows)
    state_o_ok = all(c['S_equal_run_int'] and c['o_equal_run_int'] for c in checks)
    replay_ok = all(c['m2_replay_y']['mismatches'] == 0 for c in checks)
    packed_ok = all(c['packed_y']['mismatches'] == 0 for c in checks)
    common = all_in_class and rem_ok and rec_ok and shapes_ok and state_o_ok
    ratio = built / design
    return dict(mode=mode, T=T, design_limbs_per_v_head_per_token=design, design_groups=groups_design,
                built_limbs_per_v_head_per_token=built, built_groups=groups_built, built_A_only=A,
                ratio_built_over_design=ratio, ratio_A_only_over_design=A / design,
                design_entries_per_token=design_entries,
                entries_per_token_with_built_head_COUNTED=subst, entries_ratio=subst / design_entries,
                overhead_factor_from_design=ov,
                out_of_class_arrays=[r["array"] for r in rows if r["values_out_of_class"]],
                criterion1_count_within_10pct=0.9 <= ratio <= 1.1,
                criterion2_m2_replay_reading=common and replay_ok,
                criterion2_packed_output_reading=common and packed_ok,
                detail=dict(all_limbs_in_class=all_in_class, remainders_in_exact_class=rem_ok, recomposition_exact=rec_ok,
                            shapes_ok=shapes_ok, state_o_equal_run_int=state_o_ok, m2_replay_y_equal_run_int=replay_ok,
                            packed_y_equal_run_int=packed_ok))


def controls():
    out = {}
    for x, n, want in ((32639, 2, True), (-32896, 2, True), (32640, 2, False), (-32897, 2, False),
                       (8355711, 3, True), (8355712, 3, False), (-8421504, 3, True), (-8421505, 3, False)):
        _, res = limbs(np.array([x]), n); out[f"{x}@{n}"] = dict(in_class=bool(res[0] == 0), expected=want, ok=bool((res[0] == 0) == want))
    rem = np.array([4096]); oc = bool(((rem < 0) | (rem >= 4096)).any())
    out["remainder_eq_divisor"] = dict(out_of_exact_class=oc, ok=oc)
    ds, _ = limbs(np.array([123456]), 3); ds2 = ds.copy(); ds2[1, 0] += 1
    out["changed_limb"] = dict(recomposes_equal=bool(recompose(ds2)[0] == 123456), ok=bool(recompose(ds2)[0] != 123456))
    out["unchanged_limb"] = dict(ok=bool(recompose(ds)[0] == 123456))
    out["all_ok"] = all(v["ok"] for v in out.values() if isinstance(v, dict))
    return out


def main():
    mode = sys.argv[1]
    start = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    out = Path(sys.argv[-1])
    if out.exists(): raise SystemExit("refusing to overwrite " + str(out))
    if mode == "controls":
        res = dict(utc_start=start, controls=controls())
    else:
        inp = load_inputs(sys.argv[2], sys.argv[3], synthetic=(mode == "debug"))
        toks, checks = trace(inp)
        rows = layout(toks)
        res = dict(utc_start=start, input=("synthetic in_proj outputs, numpy seed 240, real head-0 weights (debug only)"
                                           if mode == "debug" else "stock layer 0, V head 0, tokens " + str(TOKENS)),
                   summary=summarise(rows, checks, mode), arrays=rows, harness_checks=checks,
                   source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    out.write_text(json.dumps(res, indent=1) + "\n")
    print(json.dumps(res.get("summary", res.get("controls")), indent=1))


if __name__ == "__main__":
    main()
