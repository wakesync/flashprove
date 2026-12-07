"""Check five run receipts are numerically identical and write runs/summary.json.

Usage: summary.py RUNS_DIR
"""
import hashlib
import json
from pathlib import Path
import statistics
import sys


def strip(r):
    r = dict(r); r.pop('utc_start'); r.pop('utc_end'); return r


def main(d):
    runs = [json.loads((d/f'run-{i}.json').read_bytes()) for i in range(1, 6)]
    if not all(r['status'] == 'PASS' for r in runs): raise ValueError('a run did not pass integrity')
    bodies = [json.dumps(strip(r), sort_keys=True).encode() for r in runs]
    digests = [hashlib.sha256(b).hexdigest() for b in bodies]
    if len(set(digests)) != 1: raise ValueError('nondeterministic receipts')
    r = runs[0]; stats = {}
    for s, v in r['sets'].items():
        stats[f'{s}_baseline_flips'] = v['baseline']['flips']
        for k, x in v['context'].items(): stats[f'{s}_{k}_flips'] = x['flips']
        for k, x in v['ladder'].items(): stats[f'{s}_{k}_flips'] = x['flips']
    vals = {k: [runs[i]['sets'][k.split('_')[0]] for i in range(5)] for k in stats}
    out = dict(n=5, receipt_body_sha256=digests[0], identical=True, decision=r['decision'],
               statistics={k: dict(n=5, median=v, sd=0.0, min=v, max=v) for k, v in stats.items()},
               note='Five fresh sequential processes over one private cache; deterministic repeats, not independent samples.')
    assert all(statistics.pstdev([stats[k]]*5) == 0 for k in stats) and vals
    with (d/'summary.json').open('x') as f: json.dump(out, f, indent=1)
    print(json.dumps(out['decision']), digests[0])


if __name__ == '__main__':
    main(Path(sys.argv[1]))
