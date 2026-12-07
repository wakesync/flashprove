#!/usr/bin/env python3
"""Issue #301 registered runs. CPU only, Python standard library.

  run_registered.py build <out dir>   compile work/q24_handoff.bin, write <out>/build.json
  run_registered.py runs <out dir>    reference check, then seeds 1..5 as five fresh sequential processes,
                                      each to <out>/run-<n>.json, then <out>/summary.json

Every receipt refuses to overwrite. No warmup, retries or exclusions.
"""
import hashlib
import json
import os
import pathlib
import platform
import statistics
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REL = HERE.relative_to(ROOT)
BIN = HERE / 'work' / 'q24_handoff.bin'
SEEDS = [1, 2, 3, 4, 5]
CONTROLS = ['N1-wrong-word', 'N1c-tampered-subtable', 'N2-rne-off-by-one', 'N3-negative-remainder', 'N4a-altered-b0',
            'N4b-altered-b0-digit', 'N5-digit-out-of-range', 'N6a-swapped-gain', 'N6b-swapped-gain', 'byte-flip', 'truncated',
            'admission-z-131073', 'admission-z131072']


def utc():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


def refuse(p):
    if p.exists():
        raise SystemExit(f'refusing to overwrite {p.name}')


def write(p, obj):
    refuse(p)
    p.write_text(json.dumps(obj, indent=1) + '\n')
    p.chmod(0o444)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def head():
    return subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True, capture_output=True, check=True).stdout.strip()


def build(out):
    path = out / 'build.json'
    refuse(path)
    BIN.parent.mkdir(exist_ok=True)
    cmd = ['g++', '-std=c++17', '-O2', '-Wall', '-Wextra', '-fno-ipa-modref', '-DBLK_FIELD=2', '-DBLK_HASH=1',
           '-I', 'blocks', f'{REL}/q24_handoff.cpp', '-o', str(BIN.relative_to(ROOT))]
    t = time.monotonic()
    p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True)
    secs = time.monotonic() - t
    if p.returncode:
        raise SystemExit(p.stderr[-3000:])
    gxx = subprocess.run(['g++', '--version'], text=True, capture_output=True).stdout.splitlines()[0]
    write(path, dict(command=' '.join(cmd), compile_s=round(secs, 2), warnings=p.stderr.count('warning:'), gxx=gxx,
                     source_sha256=sha(HERE / 'q24_handoff.cpp'), binary_sha256=sha(BIN), commit=head(), utc=utc()))


def one(seed, out):
    path = out / f'run-{seed}.json'
    refuse(path)
    start = utc()
    t = time.monotonic()
    p = subprocess.run(['taskset', '-c', '4', str(BIN), 'suite', str(seed), str(REL)], cwd=ROOT, text=True, capture_output=True)
    wall = time.monotonic() - t
    lines = [json.loads(x) for x in p.stdout.splitlines() if x.strip()]
    rec = dict(seed=seed, utc_start=start, utc_finish=utc(), wall_s=round(wall, 3), exit_code=p.returncode,
               stderr=p.stderr[-2000:], binary_sha256=sha(BIN), commit=head(), lines=lines)
    write(path, rec)
    return rec


def summarise(out, runs):
    def stat(xs):
        return dict(n=len(xs), median=statistics.median(xs), sample_sd=statistics.stdev(xs) if len(xs) > 1 else 0.0, min=min(xs), max=max(xs))
    honest = {k: [next(l for l in r['lines'] if l.get('case') == 'honest' and l['kind'] == k) for r in runs] for k in ('f512', 'boundary')}
    summary = [next(l for l in r['lines'] if l.get('case') == 'summary') for r in runs]
    controls = {}
    for c in CONTROLS:
        rows = [next((l for l in r['lines'] if l.get('case') == c), None) for r in runs]
        controls[c] = dict(rejected=sum(1 for x in rows if x and not x['accepted']), n=len(rows),
                           violated_relations=[x.get('violated_relations') for x in rows if x])
    ok_honest = all(h['accepted'] for v in honest.values() for h in v)
    ok_controls = all(v['rejected'] == v['n'] for v in controls.values())
    ok_complete = all(all(x and x > 0 for x in v['violated_relations']) for v in controls.values() if v['violated_relations'] and v['violated_relations'][0] is not None)
    deterministic = all(len({(h['columns'], h['relations'], h['proof_bytes']) for h in v}) == 1 for v in honest.values())
    clean = all(r['exit_code'] == 0 and s['not_as_registered'] == 0 for r, s in zip(runs, summary))
    verdict = 'PASS' if ok_honest and ok_controls and ok_complete and deterministic and clean else (
        'STOP' if not deterministic else 'FAIL')
    res = dict(verdict=verdict, n=len(runs), run_sha256={f'run-{r["seed"]}.json': sha(out / f'run-{r["seed"]}.json') for r in runs},
               honest={k: dict(accepted=sum(h['accepted'] for h in v), coordinates=v[0]['coordinates'], columns=v[0]['columns'],
                               relations=v[0]['relations'], log_length=v[0]['log_length'], padded_columns=v[0]['padded_columns'],
                               proof_bytes=v[0]['proof_bytes'], prove_s=stat([h['prove_s'] for h in v]), verify_s=stat([h['verify_s'] for h in v]))
                       for k, v in honest.items()},
               columns_per_token_f512=honest['f512'][0]['columns'] / 4, columns_per_coordinate_f512=honest['f512'][0]['columns'] / 512,
               controls=controls, vmhwm_kb=stat([s['vmhwm_kb'] for s in summary]), process_wall_s=stat([r['wall_s'] for r in runs]),
               checks_per_run=summary[0]['checks'], deterministic_sizes=deterministic)
    write(out / 'summary.json', res)
    return res


def main():
    if len(sys.argv) != 3 or sys.argv[1] not in ('build', 'runs'):
        raise SystemExit(__doc__)
    out = pathlib.Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if sys.argv[1] == 'build':
        build(out)
        return
    ref = subprocess.run([sys.executable, str(HERE / 'reference.py'), 'check'], text=True, capture_output=True)
    if ref.returncode:
        raise SystemExit('STOP: reference check failed\n' + ref.stdout + ref.stderr)
    write(out / 'reference-check.json', dict(utc=utc(), output=json.loads(ref.stdout), python=platform.python_version()))
    runs = [one(s, out) for s in SEEDS]
    res = summarise(out, runs)
    print(json.dumps(dict(verdict=res['verdict'], columns=res['honest']['f512']['columns'], proof_bytes=res['honest']['f512']['proof_bytes'],
                          vmhwm_kb=res['vmhwm_kb']['max'])))


if __name__ == '__main__':
    main()
