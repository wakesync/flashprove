#!/usr/bin/env python3
"""Registered suite for Issue #255 (CPU only, synthetic public data, no downloads).

  python3 research/operators/topk_profiles/run_registered.py

Compiles test.cpp into work/ (git-ignored), then five serial passes; in each pass the profiles
run in registered order (inkling, deepseek, glm) and the cases in registered order (7 valid,
then 4 controls). One fresh process per fixture. Compares every valid statement with the
committed rational reference (experiments/.../fixtures/expected.json). Stops at the first
registered kill criterion and records the exact profile/case/check. Writes raw JSON lines and a
summary to experiments/20261202-255-topk-three-profiles/runs/.
"""
import json, pathlib, platform, resource, shutil, statistics, subprocess, sys, time
here = pathlib.Path(__file__).resolve().parent
root = here.parents[2]
exp = root / 'experiments/20261202-255-topk-three-profiles'
fx = exp / 'fixtures'
runs = exp / 'runs'; runs.mkdir(exist_ok=True)
work = here / 'work'; work.mkdir(exist_ok=True)
PROFILES = ['inkling', 'deepseek', 'glm']
VALID = ['uniform', 'straddle', 'bias', 'below', 'half', 'above', 'dominant']
CONTROLS = [('c1-straddle-last-id', 'straddle'), ('c2-bias-corrected-weights', 'bias'),
            ('c3-half-other-rounding', 'half'), ('c4-uniform-zero-selected-mass', 'uniform')]
PASSES = 5
LIMIT_COLS = 1 << 15
expected = json.loads((fx / 'expected.json').read_text())
rel = lambda p: str(pathlib.Path(p).relative_to(root))


def sh(argv, timeout=600):
    t = time.monotonic()
    p = subprocess.run(argv, cwd=root, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr[-2000:], round(time.monotonic() - t, 3)


def main():
    binary = work / 'test.bin'
    rc, out, err, _ = sh(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra', '-fno-ipa-modref', '-DBLK_FIELD=2', '-DBLK_HASH=1',
                          '-I', 'blocks', rel(here / 'test.cpp'), '-o', rel(binary)], timeout=1200)
    if rc:
        print(err); sys.exit(2)
    records, stop = [], None
    t_start = time.time()
    for ps in range(1, PASSES + 1):
        for prof in PROFILES:
            ex = expected['profiles'][prof]
            for case in VALID:
                rc, out, err, wall = sh([rel(binary), 'valid', rel(fx / f'{prof}-{case}.txt')])
                r = json.loads(out.splitlines()[0]) if out.strip() else {}
                r.update(pass_=ps, exit=rc, wall_s=wall, stderr=err)
                exp_v = ex['valid'][case]
                r['reference_ids'], r['reference_w'] = exp_v['ids'], exp_v['w']
                r['matches_reference'] = r.get('prover_ids') == exp_v['ids'] and r.get('prover_w') == exp_v['w']
                fails = []
                if not r.get('accept'): fails.append('valid statement not accepted')
                if not r['matches_reference']: fails.append('reference mismatch')
                if not r.get('prover_matches_statement'): fails.append('prover outputs differ from public statement')
                if r.get('candidate_relations_violated', 1) or r.get('candidate_products_bad', 1) or r.get('masked', True):
                    fails.append('candidate table check failed')
                if r.get('columns_allocated', LIMIT_COLS + 1) > LIMIT_COLS: fails.append('column bound')
                r['verdict'] = 'ok' if not fails else 'FAIL: ' + '; '.join(fails)
                records.append(r); print(json.dumps({k: r.get(k) for k in ('pass_', 'profile', 'case', 'accept', 'matches_reference', 'columns_allocated', 'prove_s', 'verify_s', 'verdict')}), flush=True)
                if fails: stop = dict(pass_=ps, profile=prof, case=case, failures=fails); break
            if stop: break
            for cname, base in CONTROLS:
                rc, out, err, wall = sh([rel(binary), 'control', rel(fx / f'{prof}-{cname}.txt'), rel(fx / f'{prof}-{base}.txt')])
                r = json.loads(out.splitlines()[0]) if out.strip() else {}
                r.update(pass_=ps, exit=rc, wall_s=wall, stderr=err)
                fails = []
                if r.get('accept', True): fails.append('wrong claim ACCEPTED')
                if not r.get('baseline_proof_accepted'): fails.append('baseline proof not accepted')
                if not r.get('prover_refuses_or_differs'): fails.append('claim equals prover answer')
                if not (r.get('wrong_claim_relations_violated', 0) or r.get('wrong_claim_products_bad', 0)): fails.append('wrong-claim table satisfies relation')
                if cname.startswith('c4') and r.get('prover_S_positive', True): fails.append('selected mass not zero')
                r['verdict'] = 'ok' if not fails else 'FAIL: ' + '; '.join(fails)
                records.append(r); print(json.dumps({k: r.get(k) for k in ('pass_', 'profile', 'case', 'accept', 'admitted', 'wrong_claim_relations_violated', 'verdict')}), flush=True)
                if fails: stop = dict(pass_=ps, profile=prof, case=cname, failures=fails); break
            if stop: break
        (runs / f'pass-{ps}.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in records if r['pass_'] == ps))
        if stop: break
    # summaries
    summ = dict(passes_run=max(r['pass_'] for r in records), passes_registered=PASSES, stop=stop,
                wall_s=round(time.time() - t_start, 1),
                max_child_rss_kb=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, profiles={})
    def st(xs):
        return dict(n=len(xs), median=statistics.median(xs), sd=statistics.stdev(xs) if len(xs) > 1 else 0.0, min=min(xs), max=max(xs)) if xs else None
    for prof in PROFILES:
        v = [r for r in records if r.get('profile') == prof and r['mode'] == 'valid']
        c = [r for r in records if r.get('profile') == prof and r['mode'] == 'control']
        if not v: summ['profiles'][prof] = dict(status='not run'); continue
        summ['profiles'][prof] = dict(
            valid_ok=sum(r['verdict'] == 'ok' for r in v), valid_runs=len(v), controls_refused=sum(r['verdict'] == 'ok' for r in c), control_runs=len(c),
            columns_allocated=st([r['columns_allocated'] for r in v]), columns_by_purpose=v[0]['columns_by_purpose'],
            padded_table_length=v[0]['padded_table_length'], relations=v[0]['relations'], relation_terms=v[0]['relation_terms'], bounds=v[0]['bounds'],
            prove_s=st([r['prove_s'] for r in v]), verify_s=st([r['verify_s'] for r in v]), proof_bytes=st([r['proof_bytes'] for r in v]),
            peak_rss_kb=max(r.get('peak_rss_kb', 0) for r in v + c),
            control_violations={r['case']: r['wrong_claim_relations_violated'] for r in c if r['pass_'] == 1},
            control_admission={r['case']: (r['admitted'], r['admission_reason']) for r in c if r['pass_'] == 1})
    summ['verdict'] = 'PASS' if not stop and summ['passes_run'] == PASSES and all(
        p.get('valid_ok') == p.get('valid_runs') == 7 * PASSES and p.get('controls_refused') == p.get('control_runs') == 4 * PASSES
        for p in summ['profiles'].values()) else 'STOP'
    summ['platform'] = platform.platform(); summ['python'] = sys.version.split()[0]
    summ['compiler'] = subprocess.check_output(['g++', '--version'], text=True).splitlines()[0]
    (runs / 'summary.json').write_text(json.dumps(summ, indent=1) + '\n')
    print(json.dumps(dict(verdict=summ['verdict'], stop=stop, wall_s=summ['wall_s'])))
    sys.exit(0 if summ['verdict'] == 'PASS' else 1)


if __name__ == '__main__':
    main()
