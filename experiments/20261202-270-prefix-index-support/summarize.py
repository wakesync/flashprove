"""Summarize exactly five replay files; retain a separate determinism verdict."""
from datetime import datetime, timezone
import json
from pathlib import Path
from statistics import median, stdev
import sys


def summarize(folder):
    start = datetime.now(timezone.utc).isoformat()
    reports = [json.loads((folder/f'replay-{i}.json').read_text()) for i in range(1, 6)]
    keys = ('verdict', 'manifest_sha256', 'address_digest', 'controls', 'hand', 'counters', 'omitted_at_513', 'ring')
    same = all(all(r[k] == reports[0][k] for k in keys) for r in reports)
    totals = [{k: sum(c[k] for c in r['counters'].values()) for k in next(iter(r['counters'].values()))} for r in reports]
    errors = [t['mismatch_rows'] for t in totals]
    return dict(utc_start=start, verdict='PASS' if same and all(r['verdict'] == 'PASS' for r in reports) else 'FAIL',
                identical_comparison_data=same, n=len(reports), first_replay_totals=totals[0],
                address_digests=[r['address_digest'] for r in reports], mismatching_rows_per_replay=errors,
                mismatch_spread=dict(median=median(errors), min=min(errors), max=max(errors), sample_sd=stdev(errors)),
                peak_rss_kib_by_replay=[r['peak_rss_kib'] for r in reports])


if __name__ == '__main__':
    folder = Path(sys.argv[1])
    result = summarize(folder)
    with (folder/'summary.json').open('x') as out:
        json.dump(result, out, sort_keys=True, indent=2)
        out.write('\n')
    print(result['verdict'], result['first_replay_totals'])
    sys.exit(0 if result['verdict'] == 'PASS' else 1)
