#!/usr/bin/env python3
"""Issue #301, NOT registered, disclosed post-hoc diagnostic after the STOP.

Runs seed 1 twice more in fresh processes and compares every receipt field except timings and
memory with registered runs/run-1.json, to separate seed dependence from nondeterminism.

  same_seed_diagnostic.py <registered runs dir> <fresh diagnostic dir>
"""
import json
import pathlib
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BIN = HERE / 'work' / 'q24_handoff.bin'
DROP = {'prove_s', 'verify_s', 'vmhwm_kb'}


def strip(lines):
    return [{k: v for k, v in l.items() if k not in DROP} for l in lines]


def main():
    reg, out = map(pathlib.Path, sys.argv[1:3])
    out.mkdir(parents=True, exist_ok=False)
    base = strip(json.loads((reg / 'run-1.json').read_text())['lines'])
    res = dict(note='Not registered. Disclosed post-hoc diagnostic after the registered STOP.', seed=1, repeats=[])
    for i in (1, 2):
        p = subprocess.run(['taskset', '-c', '4', str(BIN), 'suite', '1', str(HERE.relative_to(ROOT))], cwd=ROOT, text=True, capture_output=True)
        lines = [json.loads(x) for x in p.stdout.splitlines() if x.strip()]
        res['repeats'].append(dict(exit_code=p.returncode, identical_to_registered_run_1=strip(lines) == base,
                                   proof_bytes=[l['proof_bytes'] for l in lines if l.get('case') == 'honest'],
                                   utc=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())))
    res['registered_run_1_proof_bytes'] = [l['proof_bytes'] for l in base if l.get('case') == 'honest']
    path = out / 'same-seed.json'
    path.write_text(json.dumps(res, indent=1) + '\n')
    path.chmod(0o444)
    print(json.dumps(res))


if __name__ == '__main__':
    main()
