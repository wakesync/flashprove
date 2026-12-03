"""Summarize exactly five already written receipts. Write to a new file."""
from datetime import datetime, timezone
from decimal import Decimal as D, getcontext
from hashlib import sha256
import json
from pathlib import Path
from statistics import median, stdev
import sys


def summarize(directory):
    getcontext().prec = 180
    runs = [json.loads((directory / f'run-{i}.json').read_text()) for i in range(1, 6)]
    digests = []
    for r in runs:
        raw = json.dumps(r['payload'], sort_keys=True, separators=(',', ':')).encode()
        calculated = sha256(raw).hexdigest()
        if r['result_sha256'] != calculated:
            raise ValueError('receipt digest mismatch')
        digests.append(calculated)
    if len(set(digests)) != 1 or any(r['verdict'] != runs[0]['payload']['grid_verdict'] for r in runs):
        raise ValueError('unstable or incomplete runs')
    out = {'utc_start': datetime.now(timezone.utc).isoformat(), 'verdict': runs[0]['verdict'],
           'result_sha256': digests[0], 'n': len(runs), 'sources': {}}
    for source in ('deepseek', 'glm'):
        scores = [r['payload']['scores']['candidate'][source] for r in runs]
        errs = [D(s['max_error']) for s in scores]
        out['sources'][source] = dict(median=str(median(errs)), sd=str(stdev(errs)),
                                      min=str(min(errs)), max=str(max(errs)),
                                      pairs_per_run=scores[0]['pairs'], failed_pairs_per_run=scores[0]['failed_pairs'])
    return out


if __name__ == '__main__':
    directory = Path(sys.argv[1])
    summary = summarize(directory)
    with (directory / 'summary.json').open('x') as out:
        json.dump(summary, out, sort_keys=True, indent=2)
        out.write('\n')
