#!/usr/bin/env python3
"""Inputs of the in_proj step (issue #229 sub-step (c)): the weight table M, the public input a, and a reference.

Research only. Nothing this script writes goes into the repository except the summary (hashes, shapes, counts).

real <merged_data_dir> <own_data_dir> <summary.json>
    - checks every layer-0 tensor file in <merged_data_dir> (the data directory that
      research/operators/qwen_m3a1/prepare.py real wrote) against the SHA-256 values of the merged
      experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json, and M.i32 against its M_i32_sha256;
      copies M.i32 to <own_data_dir>. Any mismatch stops.
    - the public input, by the rule registered in experiments/20261129-229-qwen-m3a1-inproj/PREREG.md:
      token id 760 (first token of prompt p01 of the merged real-weights experiment); x = its BF16 embedding
      row, w = layer 0's input_layernorm.weight, both of the pinned stock revision, fetched by HTTP range with
      the merged fetch.py get() at the byte ranges of the merged runs/fetch-stock.json, each SHA-256 equal to
      that file's entry; h = x / sqrt(mean(x^2) + 1e-6) * (1 + w) in float64 (real_head.py inproj());
      a = RNE(2^5 h). Stops if any |a_j| > 2,047.
    - the reference outputs: u = M[1:515, :5120] @ a in int64, x = floor((u + 2^(s-1)) / 2^s), rem = the
      remainder, s = 13 for rows 1..384, 14 for 385..513, 16 for 514. Written as ref.i64 (514 x, then 514 rem).

synthetic <merged_synthetic_dir> <own_data_dir> <summary.json>
    debug fixture only: the synthetic table of prepare.py synthetic (numpy seed 9101, "head 1"), a from numpy
    seed 9102 (uniform integers in [-2047, 2047]). No real weights, no fetch.
"""
import hashlib, json, shutil, sys, time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
RW = ROOT / "experiments" / "20261109-8-qwen-real-weights"
sys.path.insert(0, str(RW))
import fetch as rw_fetch  # noqa: E402  (merged get())

REPO, REV = rw_fetch.REPOS["stock"]
ROWS, COLS, DM, NOUT = 595, 8192, 5120, 514
TOKEN, PROMPT, SCALE_BITS, A_MAX = 760, "p01-ordinary-short", 5, 2047
SHIFTS = np.array([13] * 384 + [14] * 129 + [16], dtype=np.int64)
NORM = "model.language_model.layers.0.input_layernorm.weight"


def sha(b):
    return hashlib.sha256(b).hexdigest()


def bf16(data):
    u = np.frombuffer(data, dtype="<u2").astype(np.uint32) << 16
    return u.view(np.float32).astype(np.float64)


def reference(M, a):
    u = M[1:1 + NOUT, :DM].astype(np.int64) @ a.astype(np.int64)
    t = u + (np.int64(1) << (SHIFTS - 1))
    x = t >> SHIFTS  # arithmetic shift: floor
    rem = t - (x << SHIFTS)
    assert ((rem >= 0) & (rem < (np.int64(1) << SHIFTS))).all()
    return x, rem


def write_inputs(M, a, own, summary, out):
    assert M.shape == (ROWS, COLS) and a.shape == (DM,)
    x, rem = reference(M, a)
    a32 = a.astype("<i4").tobytes()
    ref = np.concatenate([x, rem]).astype("<i8").tobytes()
    (own / "a.i32").write_bytes(a32)
    (own / "ref.i64").write_bytes(ref)
    summary.update(
        matrix=dict(rows=ROWS, columns=COLS), rows_covered=NOUT, first_row=1,
        shifts=dict(rows_1_384=13, rows_385_513=14, row_514=16),
        input=dict(summary.get("input", {}), length=DM, a_i32_sha256=sha(a32), class_abs_max=A_MAX,
                   class_check_passed=bool(np.abs(a).max() <= A_MAX), nonzero=int(np.count_nonzero(a)),
                   values_committed_to_repository=False),
        reference=dict(ref_i64_sha256=sha(ref), x_in_class=bool(((x >= -(1 << 23)) & (x < (1 << 23))).all()),
                       note="514 x then 514 rem, int64 little endian; values not committed"),
        written_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    json.dump(summary, open(out, "w"), indent=1)
    print(json.dumps(dict(a_i32_sha256=summary["input"]["a_i32_sha256"], class_check_passed=summary["input"]["class_check_passed"],
                          x_in_class=summary["reference"]["x_in_class"], M_i32_sha256=summary["M_i32_sha256"])))


def real(src, own, out):
    merged = json.load(open(ROOT / "experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json"))
    checked = {}
    for name, t in merged["source"]["tensors"].items():
        h = sha((src / (name + ".bin")).read_bytes())
        if h != t["sha256"]:
            raise SystemExit(f"STOP: {name} sha256 {h} differs from the merged weights-head0.json")
        checked[name] = dict(sha256=h, equals_merged=True)
    raw = (src / "M.i32").read_bytes()
    if sha(raw) != merged["M_i32_sha256"]:
        raise SystemExit("STOP: M.i32 differs from the merged M_i32_sha256")
    shutil.copyfile(src / "M.i32", own / "M.i32")
    M = np.frombuffer(raw, dtype="<i4").reshape(ROWS, COLS)
    man = json.load(open(RW / "runs" / "fetch-stock.json"))
    prompts = json.load(open(RW / "prompts.json"))["prompts"]
    assert prompts[0]["id"] == PROMPT and prompts[0]["token_ids"][0] == TOKEN
    base = f"https://huggingface.co/{REPO}/resolve/{REV}/"
    row_m = man["embedding_rows"][str(TOKEN)]
    row = rw_fetch.get(base + man["embedding"]["shard"], row_m["range"])
    if sha(row) != row_m["sha256"] or len(row) != 2 * DM:
        raise SystemExit("STOP: the embedding row differs from the merged fetch-stock.json")
    nm = man["tensors"][NORM]
    wn = rw_fetch.get(base + nm["shard"], nm["range"])
    if sha(wn) != nm["sha256"]:
        raise SystemExit("STOP: input_layernorm.weight differs from the merged fetch-stock.json")
    (own / "embed_row_760.bin").write_bytes(row)
    (own / (NORM + ".bin")).write_bytes(wn)
    x, w = bf16(row), bf16(wn)
    h = x / np.sqrt((x * x).mean() + 1e-6) * (1.0 + w)
    a = np.rint(h * float(1 << SCALE_BITS)).astype(np.int64)
    if np.abs(a).max() > A_MAX:
        raise SystemExit("STOP: the registered public input is outside the class |a| <= 2047; the rule is not changed")
    summary = dict(mode="real", head=0, M_i32_sha256=sha(raw), M_equals_merged=True, tensors_checked=checked,
                   source=dict(repo=REPO, rev=REV),
                   input=dict(rule="a = RNE(2^5 h), h = x / sqrt(mean(x^2) + 1e-6) * (1 + w), float64; x = embedding row of the token, w = layer 0 input_layernorm.weight",
                              token_id=TOKEN, prompt=PROMPT, position=0, scale_bits=SCALE_BITS,
                              embedding_row_sha256=sha(row), embedding_row_equals_merged=True,
                              input_layernorm_sha256=sha(wn), input_layernorm_equals_merged=True))
    write_inputs(M, a, own, summary, out)


def synthetic(src, own, out):
    raw = (src / "M.i32").read_bytes()
    shutil.copyfile(src / "M.i32", own / "M.i32")
    M = np.frombuffer(raw, dtype="<i4").reshape(ROWS, COLS)
    a = np.random.default_rng(9102).integers(-A_MAX, A_MAX + 1, size=DM).astype(np.int64)
    summary = dict(mode="synthetic, debug only", M_i32_sha256=sha(raw),
                   input=dict(rule="numpy seed 9102, uniform integers in [-2047, 2047]"))
    write_inputs(M, a, own, summary, out)


def main():
    mode, src, own, out = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4]
    own.mkdir(parents=True, exist_ok=True)
    if mode == "real":
        real(src, own, out)
    elif mode == "synthetic":
        synthetic(src, own, out)
    else:
        raise SystemExit("mode: real | synthetic")


if __name__ == "__main__":
    main()
