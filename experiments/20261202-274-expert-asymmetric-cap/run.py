"""Run once per process; refuse to overwrite any evidence file."""
import argparse
from datetime import datetime, timezone
from decimal import Decimal as D, getcontext
from hashlib import sha256
import json
from pathlib import Path
import resource
import signal
import time

from lowering import certified_table, lower
from oracles import deepseek, glm

UPS = [-8192, -2561, -2560, -2559, -256, -1, 0, 1, 256, 2559, 2560, 2561, 8191]
VARIANTS = ('candidate', 'gate_floor', 'missing_up_floor')
BAR = D('0.000244140625')
TOL = D('1e-50')


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def timeout(*_):
    raise TimeoutError('elapsed limit')


def observe(G, U, refs, drift):
    outputs = {}
    for name, (read60, read100) in refs.items():
        low, high = read60(G, U), read100(G, U)
        delta = abs(low[2] - high[2])
        require(low[:2] == high[:2] and delta <= TOL,
                f'unstable oracle: {name} {G,U} {low} {high}')
        drift[name] = max(drift[name], delta)
        outputs[name] = high
    ds, gl = outputs.values()
    diff = abs(ds[2] - gl[2])
    require(ds[:2] == gl[:2] and diff <= TOL,
            f'source disagreement: {G,U} {ds} {gl}')
    drift['between_sources'] = max(drift['between_sources'], diff)
    return outputs


def witness(G, U, row, oracle, error):
    k, v, word, y = row
    g, u, ref = oracle
    return dict(G=G, U=U, k=k, v=v, T=word, y_q12=y, gate_ref=str(g),
                up_ref=str(u), reference=str(ref), absolute_error=str(error))


def anchors(table, refs, drift):
    saved = []
    for G, U, expected, fault in [
        (0, 8191, (0, 2560, 0, 0), None),
        (-8192, 2560, (-8192, 2560, 0, 0), ('gate_floor', (-2560, 2560, -30, -19))),
        (2816, -3072, (2560, -2560, 655330, -409581),
         ('missing_up_floor', (2560, -3072, 655330, -491498))),
    ]:
        observations = observe(G, U, refs, drift)
        for variant, target in [('candidate', expected)] + ([fault] if fault else []):
            row = lower(table, G, U, variant)
            require(row == target, f'hand mismatch {variant} {G,U}: {row} vs {target}')
            for name, oracle in observations.items():
                cap_miss = (D(row[0])/256, D(row[1])/256) != oracle[:2]
                err = abs(D(row[3])/4096 - oracle[2])
                w = witness(G, U, row, oracle, err)
                if variant == 'candidate':
                    require(not cap_miss and err <= BAR, f'candidate anchor: {name} {w}')
                else:
                    require(cap_miss and err > BAR, f'control not detected: {name} {w}')
                saved.append(dict(variant=variant, source=name, **w))
    return saved


def fresh_counts():
    return dict(pairs=0, cap_misses=0, error_misses=0, failed_pairs=0,
                first_failure=None, first_nonzero_error=None, max_error=D(-1), worst=None)


def score(G, U, row, oracle, counts):
    err = abs(D(row[3])/4096 - oracle[2])
    cap_bad = D(row[0])/256 != oracle[0] or D(row[1])/256 != oracle[1]
    bad = cap_bad or err > BAR
    counts['pairs'] += 1
    counts['cap_misses'] += cap_bad
    counts['error_misses'] += err > BAR
    counts['failed_pairs'] += bad
    if bad and counts['first_failure'] is None:
        counts['first_failure'] = witness(G, U, row, oracle, err)
    if err and counts['first_nonzero_error'] is None:
        counts['first_nonzero_error'] = witness(G, U, row, oracle, err)
    if err > counts['max_error']:
        counts['max_error'] = err
        counts['worst'] = witness(G, U, row, oracle, err)


def measure():
    getcontext().prec = 180   # scores/differences, not the oracle contexts
    table, digest = certified_table()
    require(len(table) == 10753, 'wrong number of certified rows')
    refs = dict(deepseek=(deepseek(60), deepseek(100)), glm=(glm(60), glm(100)))
    drift = dict.fromkeys([*refs, 'between_sources'], D(0))
    hand = anchors(table, refs, drift)
    scores = {v: {name: fresh_counts() for name in refs} for v in VARIANTS}
    for G in range(-8192, 8192):
        for U in UPS:
            observations = observe(G, U, refs, drift)
            for v, source_counts in scores.items():
                row = lower(table, G, U, v)
                for name, oracle in observations.items():
                    score(G, U, row, oracle, source_counts[name])
    for source_counts in scores.values():
        for c in source_counts.values():
            require(c['pairs'] == 212992, f'incomplete grid: {c}')
            c['max_error'] = str(c['max_error'])
    passed = all(c['failed_pairs'] == 0 for c in scores['candidate'].values())
    return dict(grid_verdict='PASS' if passed else 'FAIL', certified_rows=len(table),
                table_sha256=digest, table_min=min(table), table_max=max(table),
                anchors=hand, scores=scores, max_oracle_difference={k:str(v) for k,v in drift.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt', type=Path)
    parser.add_argument('--expect-hash', help='require agreement with run 1')
    args = parser.parse_args()
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    if args.receipt.exists():
        parser.error('receipt already exists')
    started = time.monotonic()
    receipt = {'utc_start': datetime.now(timezone.utc).isoformat()}
    try:
        resource.setrlimit(resource.RLIMIT_AS, (1_000_000_000, 1_000_000_000))
        signal.signal(signal.SIGALRM, timeout)
        signal.alarm(120)
        payload = measure()
        digest = sha256(json.dumps(payload, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        receipt.update(payload=payload, result_sha256=digest)
        require(not args.expect_hash or digest == args.expect_hash, 'repeat digest differs')
        receipt['verdict'] = payload['grid_verdict']
    except Exception as e:
        receipt.update(verdict='STOP', reason=f'{type(e).__name__}: {e}')
    finally:
        signal.alarm(0)
        receipt['elapsed_seconds'] = time.monotonic() - started
        receipt['peak_rss_kib'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        with args.receipt.open('x') as out:
            json.dump(receipt, out, sort_keys=True, indent=2)
            out.write('\n')
    print(receipt['verdict'], receipt.get('reason') or receipt.get('result_sha256'))
    return int(receipt['verdict'] == 'STOP')


if __name__ == '__main__':
    raise SystemExit(main())
