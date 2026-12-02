"""Summarize five completed immutable receipts, without re-evaluating the rule."""
import argparse
import datetime as dt
import hashlib
import json
from decimal import Decimal as D, localcontext
from pathlib import Path
from statistics import median, stdev


def stats(values):
    return {k:str(v) for k,v in {'median':median(values),'sample_sd':stdev(values),'min':min(values),'max':max(values)}.items()}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory',type=Path)
    args = p.parse_args()
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    data = []
    for i in range(1,6):
        x = json.loads((args.directory / f'run-{i}.json').read_text())
        content = {k:v for k,v in x.items() if k not in ('started_utc','elapsed_seconds','record_sha256')}
        digest = hashlib.sha256(json.dumps(content,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        if digest != x['record_sha256'] or x['verdict'] != 'PASS':
            raise ValueError(f'not a completed passing receipt or hash mismatch: {i}')
        data.append(x)
    if len({x['record_sha256'] for x in data}) != 1:
        raise ValueError('record hashes differ')
    x = data[0]
    with localcontext() as ctx:
        ctx.prec = 200
        by = {k:stats([D(r['candidate']['maxima'][k]['error']) for r in data]) for k in x['candidate']['maxima']}
        elapsed = stats([D(str(r['elapsed_seconds'])) for r in data])
    summary = {'started_utc':started,'verdict':'PASS','n_processes':len(data),'record_sha256':x['record_sha256'],
               'fixture_sha256':x['fixtures_sha256'],'q21_table':x['q21_table'],'baseline_table':x['baseline']['guard'],
               'baseline_misses':x['baseline']['misses'],'rows':x['rows'],'candidate':x['candidate'], 'controls':x['controls'],
               'oracle_stability_max':x['oracle_stability_max'],'bounds':x['bounds'],'max_error_across_processes':by,
               'elapsed_seconds_across_processes':elapsed,'elapsed_seconds':[r['elapsed_seconds'] for r in data]}
    with (args.directory / 'summary.json').open('x') as out:
        json.dump(summary,out,indent=2,sort_keys=True)
        out.write('\n')


if __name__ == '__main__':
    main()
