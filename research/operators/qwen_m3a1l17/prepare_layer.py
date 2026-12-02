#!/usr/bin/env python3
"""M3a-1 weight table (595 x 8192, int32) of V head 0 of one DeltaNet layer, for either pinned checkpoint.

Research only (issue #238). Fetches the chosen layer's 9 linear_attn tensors of the pinned STOCK or
ABLITERATED revision by HTTP range with the merged experiments/20261109-8-qwen-real-weights/fetch.py
get(), checks each tensor's SHA-256 and byte count against the merged runs/stream-<ckpt>.json (a
mismatch stops), and converts with build() and write() of research/operators/qwen_m3a1/prepare.py,
imported unchanged (DESIGN 5.0 of experiments/20261109-32-qwen-m3-design, wb_int.py exponent_of).
Raw tensors and M.i32 go to a data directory OUTSIDE the repository; the summary holds shapes,
exponents, SHA-256 values and ranges only.

Usage:
  prepare_layer.py real <stock|abl> <layer> <data_dir> <summary.json>
  prepare_layer.py synthetic <stock|abl> <data_dir> <summary.json>
      debug pair, no real weights: numpy seed 9101 as "head 1" (prepare.py's fixture); the "abl"
      member redraws rows 515..594 with seed 9102. Never a registered input.
"""
import hashlib, json, sys, time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "research" / "operators" / "qwen_m3a1"))
import prepare as m3a1  # noqa: E402  (merged build(), write(), rw_fetch)

rw_fetch = m3a1.rw_fetch
STREAM = {"stock": "stream-stock.json", "abl": "stream-abl.json"}


def stream_entry(ckpt, name):
    s = json.load(open(ROOT / "experiments/20261109-8-qwen-real-weights/runs" / STREAM[ckpt]))
    for shard, v in s["shards"].items():
        if name in v["tensors"]:
            return s, shard, v["header_len"], v["tensors"][name]
    raise KeyError(name)


def fetch_tensor(ckpt, name, data_dir):
    repo, rev = rw_fetch.REPOS[ckpt]
    s, shard, hl, t = stream_entry(ckpt, name)
    assert s["repo"] == repo and s["rev"] == rev, (s["repo"], s["rev"], repo, rev)
    path = data_dir / (name + ".bin")
    if not path.exists():
        lo, hi = 8 + hl + t["begin"], 8 + hl + t["end"] - 1
        data = rw_fetch.get(f"https://huggingface.co/{repo}/resolve/{rev}/{shard}", f"bytes={lo}-{hi}")
        path.write_bytes(data)
    data = path.read_bytes()
    h = hashlib.sha256(data).hexdigest()
    if h != t["sha256"] or len(data) != t["nbytes"]:
        raise SystemExit(f"STOP: {name} sha256 {h} differs from the merged stream hash {t['sha256']}")
    u = np.frombuffer(data, dtype="<u2").astype(np.uint32) << 16
    return u.view(np.float32).reshape(t["shape"]), dict(shape=t["shape"], dtype=t["dtype"], sha256=h, stream_sha256_match=True)


def main():
    mode = sys.argv[1]
    if mode == "real":
        ckpt, layer, data_dir, out = sys.argv[2], int(sys.argv[3]), Path(sys.argv[4]), sys.argv[5]
        data_dir.mkdir(parents=True, exist_ok=True)
        t0 = time.time()
        pfx = f"model.language_model.layers.{layer}.linear_attn."
        tensors, meta = {}, {}
        for n in m3a1.NAMES:
            tensors[n], meta[pfx + n] = fetch_tensor(ckpt, pfx + n, data_dir)
            print("checked", n, meta[pfx + n]["sha256"][:16], flush=True)
        M, exps = m3a1.build(tensors, 0)
        repo, rev = rw_fetch.REPOS[ckpt]
        m3a1.write(M, 0, exps, data_dir, out, dict(layer=layer, checkpoint=ckpt, source=dict(repo=repo, rev=rev, tensors=meta),
                                                    seconds=round(time.time() - t0, 1)))
    elif mode == "synthetic":
        ckpt, data_dir, out = sys.argv[2], Path(sys.argv[3]), sys.argv[4]
        data_dir.mkdir(parents=True, exist_ok=True)
        rng = np.random.default_rng(9101)
        M = rng.integers(-4095, 4096, size=(m3a1.ROWS, m3a1.COLS)).astype(np.int64)
        M[0, m3a1.N_CELLS:] = 0
        M[0, m3a1.N_CELLS - 1] = int(rng.integers(-(1 << 17), 1 << 17))
        if ckpt == "abl":
            M[515:, :] = np.random.default_rng(9102).integers(-4095, 4096, size=(80, m3a1.COLS))
        m3a1.write(M, 1, dict(note="synthetic, no exponents"), data_dir, out, dict(source=f"synthetic seed 9101 ({ckpt}), debug only"))
    else:
        raise SystemExit("mode: real | synthetic")


if __name__ == "__main__":
    main()
