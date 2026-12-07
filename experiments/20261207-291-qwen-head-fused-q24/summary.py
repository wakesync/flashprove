"""Summarize five immutable process receipts, preserving the per-run denominator."""
import hashlib
import json
from pathlib import Path
import statistics
import sys

runs = Path(sys.argv[1])
paths = [runs/f'run-{i}.json' for i in range(1,6)]
rows = [json.loads(p.read_bytes()) for p in paths]
if len({r['substantive_sha256'] for r in rows}) != 1:
    raise ValueError('inconsistent repeats')


def stats(xs):
    return dict(n=len(xs),median=statistics.median(xs),sample_sd=statistics.stdev(xs),min=min(xs),max=max(xs))


s = dict(verdict=rows[0]['verdict'], run_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
         positions_per_run=512, distinct_fixture_words=stats([r['queried_words'] for r in rows]),
         first_difference=rows[0]['first_difference'], by_token={})
for k in ('differences','packed_differences','outside','equal_coefficients','max_abs_difference'):
    for i, t in enumerate(rows[0]['tokens']):
        s['by_token'].setdefault(t['token'],{})[k] = stats([r['tokens'][i][k] for r in rows])
    agg = max if k=='max_abs_difference' else sum
    s[k] = stats([agg(t[k] for t in r['tokens']) for r in rows])
with (runs/'summary.json').open('x') as out:
    json.dump(s,out,indent=2); out.write('\n')
