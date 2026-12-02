#!/usr/bin/env python3
"""Inputs of the packed-trace reference (issue #240): fetch the 4 embedding rows and layer 0's input norm, and check
every tensor the reference reads against merged hashes. Research only, nothing here is committed but hashes and shapes.

Reads PR #231's head-0 data directory READ ONLY (layer-0 linear_attn tensors and M.i32) and checks:
  - each linear_attn tensor's SHA-256 against the merged experiments/20261109-8-qwen-real-weights/runs/stream-stock.json;
  - M.i32's SHA-256 against the merged experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json.
Fetches into <own_dir> (outside the repository), with the merged fetch.py get() and the pinned stock revision:
  - model.language_model.layers.0.input_layernorm.weight (whole tensor, 10,240 bytes), checked against stream-stock.json;
  - embedding rows 760, 6511, 314, 14898 (the first 4 tokens of q1_forward.py FIXTURE), each row checked against the
    merged per-row hashes: 760, 6511, 314 in experiments/20261111-8-qwen-e2e-agreement/runs/manifest-stock.json,
    14898 in experiments/20261114-204-int-attn-heldout/runs/debug-fixture/manifest-stock.json.
Any mismatch stops with a nonzero exit.

Usage: prepare.py <pr231_data_dir> <own_dir> <summary.json>
"""
import hashlib, json, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "experiments" / "20261109-8-qwen-real-weights"))
import fetch as rw_fetch  # noqa: E402  (merged get(), REPOS)

REPO, REV = rw_fetch.REPOS["stock"]
P = "model.language_model."
LIN = ["A_log", "conv1d.weight", "dt_bias", "in_proj_a.weight", "in_proj_b.weight", "in_proj_qkv.weight",
       "in_proj_z.weight", "norm.weight"]
TOKENS = [760, 6511, 314, 14898]
ROW_MANIFESTS = {760: "experiments/20261111-8-qwen-e2e-agreement/runs/manifest-stock.json",
                 6511: "experiments/20261111-8-qwen-e2e-agreement/runs/manifest-stock.json",
                 314: "experiments/20261111-8-qwen-e2e-agreement/runs/manifest-stock.json",
                 14898: "experiments/20261114-204-int-attn-heldout/runs/debug-fixture/manifest-stock.json"}
STREAM = ROOT / "experiments/20261109-8-qwen-real-weights/runs/stream-stock.json"
W231 = ROOT / "experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json"


def stream_entry(name):
    s = json.load(open(STREAM))
    for shard, v in s["shards"].items():
        if name in v["tensors"]:
            return shard, v["header_len"], v["tensors"][name]
    raise KeyError(name)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def stop(msg):
    raise SystemExit("STOP: " + msg)


def main():
    src, own, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    own.mkdir(parents=True, exist_ok=True)
    summ = dict(repo=REPO, rev=REV, tensors={}, embedding_rows={})
    for n in LIN:
        name = P + "layers.0.linear_attn." + n
        _, _, t = stream_entry(name)
        b = (src / (name + ".bin")).read_bytes()
        h = sha(b)
        if h != t["sha256"] or len(b) != t["nbytes"]:
            stop(f"{name} sha256 {h} differs from the merged stream hash")
        summ["tensors"][name] = dict(shape=t["shape"], sha256=h, source="PR #231 data, read only", match="stream-stock.json")
    m = (src / "M.i32").read_bytes(); want = json.load(open(W231))["M_i32_sha256"]
    if sha(m) != want:
        stop("M.i32 sha256 differs from weights-head0.json")
    summ["M_i32"] = dict(sha256=sha(m), match="weights-head0.json")
    name = P + "layers.0.input_layernorm.weight"
    shard, hl, t = stream_entry(name)
    path = own / (name + ".bin")
    if not path.exists():
        lo, hi = 8 + hl + t["begin"], 8 + hl + t["end"] - 1
        path.write_bytes(rw_fetch.get(f"https://huggingface.co/{REPO}/resolve/{REV}/{shard}", f"bytes={lo}-{hi}"))
    b = path.read_bytes()
    if sha(b) != t["sha256"] or len(b) != t["nbytes"]:
        stop(f"{name} sha256 differs from the merged stream hash")
    summ["tensors"][name] = dict(shape=t["shape"], sha256=sha(b), source="fetched", match="stream-stock.json")
    ename = P + "embed_tokens.weight"
    shard, hl, t = stream_entry(ename)
    V, d = t["shape"]; row = t["nbytes"] // V
    for tok in TOKENS:
        man = json.load(open(ROOT / ROW_MANIFESTS[tok]))
        assert man["repo"] == REPO and man["rev"] == REV
        ent = man["embedding_rows"][str(tok)]
        lo = 8 + hl + t["begin"] + tok * row
        rng = f"bytes={lo}-{lo + row - 1}"
        if rng != ent["range"]:
            stop(f"row {tok}: range {rng} differs from the manifest's {ent['range']}")
        path = own / f"embed_row_{tok}.bin"
        if not path.exists():
            path.write_bytes(rw_fetch.get(f"https://huggingface.co/{REPO}/resolve/{REV}/{shard}", rng))
        b = path.read_bytes()
        if len(b) != row or sha(b) != ent["sha256"]:
            stop(f"row {tok} sha256 differs from {ROW_MANIFESTS[tok]}")
        summ["embedding_rows"][str(tok)] = dict(range=rng, sha256=sha(b), match=ROW_MANIFESTS[tok])
    out.write_text(json.dumps(summ, indent=1) + "\n")
    print(json.dumps(dict(ok=True, tensors=len(summ["tensors"]), rows=len(summ["embedding_rows"]))))


if __name__ == "__main__":
    main()
