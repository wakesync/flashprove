#!/usr/bin/env python3
"""PREREG Metric item 7: per tensor, are the stock and abliterated SHA-256 equal? Reads the two committed
fetch run files (each tensor already matched against its merged stream manifest). No fetch, no weights.

Usage: compare_ckpts.py <runs_dir> <out.json>
"""
import json, re, sys, time
from pathlib import Path

d, out = Path(sys.argv[1]), sys.argv[2]
start = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
f = {w: json.load(open(d / f"fetch-{w}.json")) for w in ("stock", "abl")}
assert f["stock"]["all_match"] and f["abl"]["all_match"]
h = {w: {t["name"]: t["sha256"] for t in f[w]["tensors"]} for w in f}
assert set(h["stock"]) == set(h["abl"])
by_kind = {}
differ = []
for n in sorted(h["stock"]):
    kind = re.sub(r".*linear_attn\.", "", n)
    k = by_kind.setdefault(kind, dict(tensors=0, equal=0))
    k["tensors"] += 1
    if h["stock"][n] == h["abl"][n]:
        k["equal"] += 1
    else:
        differ.append(n)
res = dict(run="compare", started_utc=start, tensors=len(h["stock"]), equal=len(h["stock"]) - len(differ),
           differ=differ, by_kind=by_kind,
           source=["runs/fetch-stock.json", "runs/fetch-abl.json"])
json.dump(res, open(out, "x"), indent=1)
print(json.dumps({k: res[k] for k in ("tensors", "equal", "by_kind")}))
