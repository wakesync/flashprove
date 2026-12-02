"""Summarize five existing records without rewriting them or running either arm."""
import datetime as dt
import json
from pathlib import Path
import statistics as st
import sys

runs, out = map(Path, sys.argv[1:])
start = dt.datetime.now(dt.timezone.utc).isoformat()
rows = [json.loads((runs / f'run-{i}.json').read_text()) for i in range(1,6)]
counts = [r['total_mismatches'] for r in rows]
legacy = [sum(t['mismatches'] for t in r['baseline']) for r in rows]
summary = dict(utc_start=start, raw_files=[f'run-{i}.json' for i in range(1,6)],
               identical_except_utc_start=all({k:v for k,v in r.items() if k!='utc_start'} ==
                                               {k:v for k,v in rows[0].items() if k!='utc_start'} for r in rows),
               coordinates=sum(t['coordinates'] for t in rows[0]['candidate']),
               candidate_counts=counts, legacy_counts=legacy)
for name, series in [('candidate', counts), ('legacy', legacy)]:
    summary[name] = dict(median=st.median(series), sd=st.stdev(series), min=min(series), max=max(series))
with out.open('x') as f:
    json.dump(summary, f, indent=2)
    f.write('\n')
