"""Post-review diagnostics only. Read local inputs; never download or overwrite a run."""
import argparse
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path
from unittest.mock import patch

import numpy as np
import packed_ref as ref

RUNS = ref.ROOT / 'experiments/20261129-240-qwen-packed-trace-ref/runs'


def digest(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def verify(src, own):
    manifest = json.loads((RUNS / 'inputs.json').read_text())
    paths = [(src / 'M.i32', manifest['M_i32'])]
    for name, row in manifest['tensors'].items():
        root = own if name.endswith('.input_layernorm.weight') else src
        paths.append((root / (name + '.bin'), row))
    for token, row in manifest['embedding_rows'].items():
        paths.append((own / f'embed_row_{token}.bin', row))
    for path, row in paths:
        if digest(path) != row['sha256']:
            raise ValueError(f'input digest mismatch: {path.name}')
    return len(paths)


def controls(inp, toks, checks):
    tests = {}

    def check(label, observed, expected):
        tests[label] = dict(observed=observed, expected=expected, passed=observed == expected)

    def layout_edit(name, mutate):
        copies = [(dict(v, **{name: v[name].copy()}), d) for v, d in toks]
        mutate(copies)
        rows = ref.layout(copies)
        return next(r for r in rows if r['array'] == name), ref.summarise(rows, checks, 'diagnostic')

    def outcome(summary):
        # Old combined flag was based on M2 replay. Use it when testing the old source.
        return summary.get('criterion2_m2_replay_reading', summary.get('criterion2_limbs_in_class'))

    sigma = int(toks[0][0]['on_sigma'][0])
    for label, x, bad in [('valid', sigma-1, 0), ('equal_to_divisor', sigma, 1), ('negative', -1, 1)]:
        row, summary = layout_edit('on_rr', lambda copies: copies[0][0]['on_rr'].fill(x))
        check('on_rr_' + label, [row['remainders_out_of_exact_class'], outcome(summary)], [bad, not bad])

    for label, sign in [('positive', 1), ('negative', -1)]:
        def fill(copies):
            for i, (v, _) in enumerate(copies):
                v['w'].fill(sign * (i+1))
        row, _ = layout_edit('w', fill)
        check(label + '_extrema', [row['min_value'], row['max_value']], sorted([sign, sign * len(toks)]))

    def over(copies):
        copies[0][0]['s_gate'].flat[0] = 32640
    row, summary = layout_edit('s_gate', over)
    check('one_over_width', [row['values_out_of_class'], row['recomposition_mismatches'],
                             summary['detail']['recomposition_exact']], [1, 1, False])

    # Swap the comparison target, not the trace arithmetic. The two comparisons
    # should reverse their mismatch counts when run_int supplies the packed output.
    orig_run_int = ref.RH.run_int
    def packed_target(*args):
        for (vals, _), (state, o, yr) in zip(toks, orig_run_int(*args), strict=True):
            yield state, o, vals['y'].reshape(yr.shape)
    with patch.object(ref.RH, 'run_int', packed_target):
        _, swapped = ref.trace(inp)
    counts = [24, 2, 25, 18]  # Regression expectation from PR #247's second review.
    for label, ck, replay, packed in [('actual', checks, [0]*4, counts), ('swapped', swapped, counts, [0]*4)]:
        for key, expected in [('m2_replay_y', replay), ('packed_y', packed)]:
            check(label + '_' + key, [c.get(key, {}).get('mismatches') for c in ck], expected)
        summary = ref.summarise(ref.layout(toks), ck, 'diagnostic')
        check(label + '_readings', [summary.get('criterion2_m2_replay_reading'),
                                    summary.get('criterion2_packed_output_reading')], [not any(replay), not any(packed)])
    return dict(cases=tests, all_passed=all(t['passed'] for t in tests.values()))


def inspect(toks, checks, mode):
    rows = ref.layout(toks)
    summary = ref.summarise(rows, checks, 'diagnostic')
    old = 'real-head0-T4.json' if mode == 'fixture' else 'debug-synthetic.json'
    history = json.loads((RUNS / old).read_text())
    oldrows = {r['array']: r for r in history['arrays']}
    minima = {r['array']: r['min_value'] for r in rows if r['min_value'] != oldrows[r['array']]['min_value']}
    return dict(input=('registered fixture' if mode == 'fixture' else 'synthetic seed 240'),
                comparison_file=old, corrected_minima=minima, arrays=rows, comparisons=checks,
                reciprocal_bounds=[dict(rr=int(v['on_rr'][0]), sigma=int(v['on_sigma'][0])) for v, _ in toks],
                summary=summary)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=['controls', 'fixture', 'synthetic'])
    for arg in ['src', 'own', 'out']:
        p.add_argument(arg, type=Path)
    a = p.parse_args()
    if not a.out.name.startswith('diag-') or a.out.suffix != '.json' or a.out.exists():
        p.error('supply a new diag-*.json destination')
    count = verify(a.src, a.own)
    inp = ref.load_inputs(a.src, a.own, synthetic=a.mode == 'synthetic')
    toks, ck = ref.trace(inp)
    result = controls(inp, toks, ck) if a.mode == 'controls' else inspect(toks, ck, a.mode)
    receipt = dict(classification='diagnostic, outside registered verdict', mode=a.mode,
                   utc=datetime.now(timezone.utc).isoformat(), inputs_verified=count,
                   sha256={path.name: digest(path) for path in map(Path, [__file__, ref.__file__, ref.RH.__file__,
                                                                       ref.CM.__file__, RUNS/'inputs.json'])}, result=result)
    with a.out.open('x') as out:
        json.dump(receipt, out, indent=1)
        out.write('\n')
    if a.mode == 'controls':
        print('failed:', [k for k, v in result['cases'].items() if not v['passed']])
        return int(not result['all_passed'])
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
