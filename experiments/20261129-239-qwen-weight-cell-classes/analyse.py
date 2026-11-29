#!/usr/bin/env python3
"""Runs F and A of the PREREG: fetch the four trace-read tensors of every DeltaNet layer, then class-check them.

  analyse.py fetch <stock|abl> <data_dir> <out.json>
      Run F. HTTP range reads with the merged experiments/20261109-8-qwen-real-weights/fetch.py get(), ranges
      and SHA-256 from the merged runs/stream-<ckpt>.json. Bytes go to <data_dir>/<ckpt>/ (outside the
      repository). Writes, per tensor: name, shape, bytes, sha256, match. Stops at the first mismatch.
  analyse.py analyse <data_dir> <out.json> <run label>
      Run A<k>. Re-checks every cached tensor against the manifest, converts (classes.py), writes per
      checkpoint and layer: exponents, integer ranges, out-of-class counts, cA significant bits, dt_bias
      softplus offset. Integers, counts and exponents only.
"""
import hashlib, json, re, sys, time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RW = ROOT / "experiments" / "20261109-8-qwen-real-weights"
sys.path.insert(0, str(RW))
sys.path.insert(0, str(HERE))
import fetch as rw_fetch  # noqa: E402  (merged get(), REPOS)
import classes as C  # noqa: E402

NAMES = ("conv1d.weight", "norm.weight", "A_log", "dt_bias")
PAT = re.compile(r"model\.language_model\.layers\.(\d+)\.linear_attn\.(.*)$")


def manifest(which):
    s = json.load(open(RW / "runs" / f"stream-{which}.json"))
    ents = {}
    for shard, v in s["shards"].items():
        for n, t in v["tensors"].items():
            m = PAT.match(n)
            if m and m.group(2) in NAMES:
                ents[(int(m.group(1)), m.group(2))] = (n, shard, v["header_len"], t)
    return s, ents


def layers_of(ents):
    ls = sorted({l for (l, _) in ents})
    for l in ls:
        for n in NAMES:
            assert (l, n) in ents, (l, n)
    return ls


def cache_path(data_dir, which, name):
    return Path(data_dir) / which / (name + ".bin")


def do_fetch(which, data_dir, out):
    start = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    t0 = time.time()
    repo, rev = rw_fetch.REPOS[which]
    s, ents = manifest(which)
    assert s["rev"] == rev and s["repo"] == repo, "manifest pin differs from fetch.py REPOS"
    ls = layers_of(ents)
    (Path(data_dir) / which).mkdir(parents=True, exist_ok=True)
    rows, total, fetched = [], 0, 0
    for l in ls:
        for n in NAMES:
            name, shard, hl, t = ents[(l, n)]
            p = cache_path(data_dir, which, name)
            if not p.exists():
                lo, hi = 8 + hl + t["begin"], 8 + hl + t["end"] - 1
                data = rw_fetch.get(f"https://huggingface.co/{repo}/resolve/{rev}/{shard}", f"bytes={lo}-{hi}")
                p.write_bytes(data)
                fetched += len(data)
            data = p.read_bytes()
            h = hashlib.sha256(data).hexdigest()
            ok = (h == t["sha256"] and len(data) == t["nbytes"])
            rows.append(dict(name=name, shape=t["shape"], dtype=t["dtype"], bytes=len(data), sha256=h, manifest_match=ok))
            total += len(data)
            if not ok:
                json.dump(dict(run="F", checkpoint=which, started_utc=start, stopped="sha256 mismatch", tensors=rows),
                          open(out, "x"), indent=1)
                raise SystemExit(f"STOP: {name} sha256 differs from the merged manifest")
    json.dump(dict(run="F", checkpoint=which, repo=repo, rev=rev, started_utc=start, layers=ls, n_layers=len(ls),
                   n_tensors=len(rows), bytes_total=total, bytes_fetched_this_run=fetched,
                   all_match=all(r["manifest_match"] for r in rows), seconds=round(time.time() - t0, 1),
                   manifest=f"experiments/20261109-8-qwen-real-weights/runs/stream-{which}.json", tensors=rows),
              open(out, "x"), indent=1)
    print(which, "fetched", len(rows), "tensors", total, "bytes, all match", all(r["manifest_match"] for r in rows))


def load(data_dir, which, ents, l):
    arr = {}
    for n in NAMES:
        name, _, _, t = ents[(l, n)]
        data = cache_path(data_dir, which, name).read_bytes()
        if hashlib.sha256(data).hexdigest() != t["sha256"] or len(data) != t["nbytes"] or t["dtype"] != "BF16":
            raise SystemExit(f"STOP: cached {name} does not match the merged manifest")
        arr[n] = C.bf16_to_f32(data, t["shape"])
    return arr


def do_analyse(data_dir, out, label):
    start = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    t0 = time.time()
    res = dict(run=label, started_utc=start, rule="DESIGN 5.0 / 6.2 step 1; exponent_of from research/weight-binding/wb_int.py",
               checkpoints={})
    ints_digest = hashlib.sha256()
    for which in ("stock", "abl"):
        repo, rev = rw_fetch.REPOS[which]
        _, ents = manifest(which)
        ls = layers_of(ents)
        per = []
        for l in ls:
            a = load(data_dir, which, ents, l)
            c = C.convert_layer(a["conv1d.weight"], a["norm.weight"], a["A_log"], a["dt_bias"])
            for k in ("taps", "gains", "cA", "dt"):
                ints_digest.update(np.ascontiguousarray(c[k], dtype="<i8").tobytes())
            r = C.check_layer(c)
            r["layer"] = l
            r["int_sha256"] = {k: hashlib.sha256(np.ascontiguousarray(c[k], dtype="<i8").tobytes()).hexdigest()
                               for k in ("taps", "gains", "cA", "dt")}
            per.append(r)
        res["checkpoints"][which] = dict(repo=repo, rev=rev, n_layers=len(ls), layers=per)
    res["all_ints_sha256"] = ints_digest.hexdigest()
    res["seconds"] = round(time.time() - t0, 2)
    json.dump(res, open(out, "x"), indent=1)
    print(label, "done", res["seconds"], "s", res["all_ints_sha256"][:16])


if __name__ == "__main__":
    if sys.argv[1] == "fetch":
        do_fetch(sys.argv[2], sys.argv[3], sys.argv[4])
    elif sys.argv[1] == "analyse":
        do_analyse(sys.argv[2], sys.argv[3], sys.argv[4])
    else:
        raise SystemExit("fetch | analyse")
