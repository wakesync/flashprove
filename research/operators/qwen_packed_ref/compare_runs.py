#!/usr/bin/env python3
"""Check that the registered run and its repeats agree on every count and maximum (all fields but the start time).

Usage: compare_runs.py <out.json> <run1.json> <run2.json> ...   (refuses to overwrite out.json)
"""
import datetime, json, sys
from pathlib import Path

out = Path(sys.argv[1])
if out.exists(): raise SystemExit("refusing to overwrite " + str(out))
runs = [json.load(open(p)) for p in sys.argv[2:]]
strip = lambda d: {k: v for k, v in d.items() if k != "utc_start"}
base = strip(runs[0])
same = [strip(r) == base for r in runs]
res = dict(utc_start=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
           files=[Path(p).name for p in sys.argv[2:]], n=len(runs), identical_to_first=same, all_identical=all(same),
           starts=[r["utc_start"] for r in runs])
out.write_text(json.dumps(res, indent=1) + "\n")
print(json.dumps(res))
