#!/usr/bin/env python3
"""Compare the stock and abliterated M3a-1 tables of one layer (V head 0), from the data directories of prepare_layer.py.

Research only (issue #238). Reads the fetched tensors (already SHA-256 checked by prepare_layer.py)
and the two M.i32 files, and writes one JSON with counts only (no weight values except the class
ranges of row 0 and the conversion exponents):
  - per tensor: SHA-256 of the whole tensor and of the head-0 slice that enters M, equal or not;
  - per band of M (row 0, rows 1..514, rows 515..594): number of entries that differ;
  - out_proj head slice: floats that differ, and how many of those keep the same integer after
    conversion at the chosen exponent (this is not the count of floats that moved by less than
    one integer step: a float can move by less and still cross a rounding boundary);
  - row 0: every cell's DESIGN 6.2 class ([-4096, 4095] for taps, gains, cA; [-2^17, 2^17) for dt).
Usage: compare.py <layer> <stock_dir> <abl_dir> <out.json>   (refuses to overwrite out.json)
"""
import hashlib, json, sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "research" / "operators" / "qwen_m3a1"))
import prepare as m3a1  # noqa: E402

D, H = 128, 0


def floats(p):
    u = np.frombuffer(p.read_bytes(), dtype="<u2").astype(np.uint32) << 16
    return u.view(np.float32)


def head_slice(name, t):
    hk = H // 3
    if name == "conv1d.weight":
        t = t.reshape(10240, 4); ch = np.concatenate([hk * D + np.arange(D), 2048 + hk * D + np.arange(D), 4096 + H * D + np.arange(D)]); return t[ch]
    if name == "in_proj_qkv.weight":
        t = t.reshape(10240, 5120); ch = np.concatenate([hk * D + np.arange(D), 2048 + hk * D + np.arange(D), 4096 + H * D + np.arange(D)]); return t[ch]
    if name == "in_proj_z.weight":
        return t.reshape(6144, 5120)[H * D:(H + 1) * D]
    if name in ("in_proj_a.weight", "in_proj_b.weight"):
        return t.reshape(48, 5120)[H:H + 1]
    if name in ("A_log", "dt_bias"):
        return t[H:H + 1]
    if name == "norm.weight":
        return t
    if name == "out_proj.weight":
        return t.reshape(5120, 6144)[:, H * D:(H + 1) * D]
    raise KeyError(name)


def main():
    layer, sd, ad, out = int(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4])
    if out.exists():
        raise SystemExit(f"refusing to overwrite {out}")
    pfx = f"model.language_model.layers.{layer}.linear_attn."
    tens = {}
    for n in m3a1.NAMES:
        s, a = floats(sd / (pfx + n + ".bin")), floats(ad / (pfx + n + ".bin"))
        hs, ha = np.ascontiguousarray(head_slice(n, s)), np.ascontiguousarray(head_slice(n, a))
        rec = dict(tensor_sha256_equal=hashlib.sha256((sd / (pfx + n + ".bin")).read_bytes()).hexdigest() == hashlib.sha256((ad / (pfx + n + ".bin")).read_bytes()).hexdigest(),
                   head_slice_shape=list(hs.shape),
                   head_slice_sha256_stock=hashlib.sha256(hs.tobytes()).hexdigest(),
                   head_slice_sha256_abl=hashlib.sha256(ha.tobytes()).hexdigest())
        rec["head_slice_sha256_equal"] = rec["head_slice_sha256_stock"] == rec["head_slice_sha256_abl"]
        rec["tensor_floats_differing"] = int(np.count_nonzero(s != a))
        rec["head_slice_floats_differing"] = int(np.count_nonzero(hs != ha))
        tens[n] = rec
        if n == "out_proj.weight":
            o_s, o_a = s.reshape(5120, 6144), a.reshape(5120, 6144)
    Ms = np.frombuffer((sd / "M.i32").read_bytes(), dtype="<i4").reshape(m3a1.ROWS, m3a1.COLS)
    Ma = np.frombuffer((ad / "M.i32").read_bytes(), dtype="<i4").reshape(m3a1.ROWS, m3a1.COLS)
    diff = Ms != Ma
    bands = dict(row0=int(diff[0].sum()), rows_1_514=int(diff[1:515].sum()), rows_515_594=int(diff[515:].sum()), total=int(diff.sum()))
    # out_proj: which differing head floats keep their integer (same exponent in both, checked)
    e_s = m3a1.wb_int.exponent_of(float(np.abs(o_s.astype(np.float64)).max()))
    e_a = m3a1.wb_int.exponent_of(float(np.abs(o_a.astype(np.float64)).max()))
    hs, ha = o_s[:, H * D:(H + 1) * D].astype(np.float64), o_a[:, H * D:(H + 1) * D].astype(np.float64)
    fd = hs != ha
    is_, ia = m3a1.rne(hs, e_s), m3a1.rne(ha, e_a)
    same_int = int(np.count_nonzero(fd & (is_ == ia)))
    dint = np.abs(is_ - ia)[fd]
    op = dict(exponent_stock=e_s, exponent_abl=e_a, head_floats=int(hs.size), head_floats_differing=int(fd.sum()),
              differing_floats_with_same_integer=same_int, differing_floats_with_changed_integer=int(fd.sum()) - same_int,
              integer_change_abs_max=int(dint.max()) if dint.size else 0,
              integer_change_hist={str(k): int(v) for k, v in zip(*np.unique(dint, return_counts=True))} if dint.size else {})
    cells_s, cells_a = Ms[0, :m3a1.N_CELLS].astype(np.int64), Ma[0, :m3a1.N_CELLS].astype(np.int64)
    def classes(c):
        narrow = c[:m3a1.N_CELLS - 1]; dt = int(c[m3a1.N_CELLS - 1])
        return dict(narrow_cells=int(narrow.size), narrow_in_class=int(np.count_nonzero((narrow >= -4096) & (narrow <= 4095))),
                    dt_in_class=bool(-(1 << 17) <= dt < (1 << 17)),
                    taps_min_max=[int(c[:1536].min()), int(c[:1536].max())], gains_min_max=[int(c[1536:1664].min()), int(c[1536:1664].max())],
                    cA=int(c[1664]), dt=dt)
    res = dict(layer=layer, v_head=H, qk_head=H // 3, tensors=tens, M_entries_differing=bands, out_proj_head=op,
               row0_class_stock=classes(cells_s), row0_class_abl=classes(cells_a),
               row0_identical=bool(np.array_equal(cells_s, cells_a)),
               M_sha256_stock=hashlib.sha256(Ms.tobytes()).hexdigest(), M_sha256_abl=hashlib.sha256(Ma.tobytes()).hexdigest())
    out.write_text(json.dumps(res, indent=1) + "\n")
    print(json.dumps(dict(bands=bands, out_proj_head=op, row0_identical=res["row0_identical"],
                          slices_equal={k: v["head_slice_sha256_equal"] for k, v in tens.items()})))


if __name__ == "__main__":
    main()
