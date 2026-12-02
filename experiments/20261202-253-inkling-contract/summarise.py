#!/usr/bin/env python3
"""Check a reproduction against the five-run registration. Never writes to a run or summary.json."""
import argparse
import hashlib
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = [f'run-{i}.json' for i in range(1, 6)]
CONTRACT = 'inkling2-mini-text-contract/v1'


def read(path):
    return json.loads(path.read_text())


def sites(tree, prefix=''):
    for key, value in tree.items():
        if isinstance(value, dict):
            if 'kind' in value and 'mismatches' in value:
                yield prefix + key, value
            else:
                yield from sites(value, prefix + key + '/')


def check_run(record, schema, pins):
    fx, controls = record['fixtures'], record['controls']
    observed = dict(sites(fx))
    pre = record['summary']['preconditions']
    bars = {
        'site_names': observed.keys() == schema['sites'].keys(),
        'site_bars': all(s['n'] == schema['sites'][k]['n'] and s['kind'] == schema['sites'][k]['kind']
                         and s['mismatches'] == 0 and s['first'] is None
                         and (s['max_rel'] is None if s['kind'] == 'exact' else
                              math.isfinite(s['max_rel']) and 0 <= s['max_rel'] <= 1e-12)
                         for k, s in observed.items() if k in schema['sites']),
        'control_bars': controls.keys() == schema['controls'].keys() and all(
            c['detected'] is True and c['mismatches'] > 0 for c in controls.values()),
        'preconditions': pre.keys() == schema['pre'].keys() and all(v is True for v in pre.values()),
        'runner_pass': record['summary']['verdict'] == 'PASS',
    }
    # Same canonical encoding as run.py; do not trust a stale header after a payload change.
    raw = json.dumps({'fixtures': fx, 'controls': controls}, sort_keys=True).encode()
    digest = hashlib.sha256(raw).hexdigest()
    return {'comparison_verdict': 'PASS' if all(bars.values()) else 'FAIL', 'comparison_checks': bars,
            'variant_zero': type(record['variant']) is int and record['variant'] == 0,
            'contract_matches': record['contract'] == CONTRACT,
            'pins_match': fx['F0']['pinned_file_sha256'] == pins,
            'fixtures_sha256': digest, 'digest_matches_record': digest == record['fixtures_sha256']}


def summarise(directory):
    pins = read(HERE / 'pinned-inputs.json')
    reference = read(HERE / 'runs/run-1.json')  # expected site names, kinds, sizes; not numerical targets
    schema = {'sites': dict(sites(reference['fixtures'])), 'controls': reference['controls'],
              'pre': reference['summary']['preconditions']}
    paths = sorted(directory.glob('run-*.json'))
    per_run = {}
    for path in paths:
        try:
            per_run[path.name] = check_run(read(path), schema, pins)
        except (ValueError, KeyError, TypeError, AttributeError) as exc:
            per_run[path.name] = {'comparison_verdict': 'FAIL', 'invalid_record': str(exc)}
    complete = list(per_run) == EXPECTED
    digests = {r.get('fixtures_sha256') for r in per_run.values()}
    deterministic = complete and len(digests) == 1 and all(r.get('digest_matches_record') for r in per_run.values())
    passed = deterministic and all(r['comparison_verdict'] == 'PASS' and r['variant_zero'] and
                                   r['contract_matches'] and r['pins_match'] for r in per_run.values())
    return {'registered_verdict': 'PASS' if passed else 'FAIL', 'n_runs': len(paths), 'per_run': per_run,
            'expected_files': EXPECTED, 'exact_run_set': complete, 'deterministic': deterministic,
            'contract': CONTRACT, 'pins': 'pinned-inputs.json'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    directory = parser.parse_args().directory
    result = summarise(directory)
    with (directory / 'summary-v2.json').open('x') as out:
        print(json.dumps(result, indent=2, sort_keys=True), file=out)
    print(result['registered_verdict'])
    raise SystemExit(result['registered_verdict'] != 'PASS')
