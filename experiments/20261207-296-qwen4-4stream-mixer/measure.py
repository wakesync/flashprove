"""One fixture run; run five times via replay.py. No clock in receipt."""
import hashlib
import json
import numpy as np
from bounded import Machine, Refusal, S, div
from reference import eager, fixture


def digest(x):
    return hashlib.sha256(x.tobytes(order='C')).hexdigest()


def check(a, r):
    if set(a) != set(r):
        raise ValueError('output keys')
    metrics = {}
    for key, ref in r.items():
        if ref.shape != a[key].shape:
            raise ValueError('output shape')
        err = a[key]/S - ref
        rel = float(np.linalg.norm(err)/max(1e-12, np.linalg.norm(ref.astype(float))))
        absolute = float(abs(err).max())
        metrics[key] = dict(rel_l2=rel, abs_max=absolute,
                            ok=rel <= .04 and absolute <= (.05 if key == 'injection' else .30),
                            q_sha256=digest(a[key].astype('<i4')), bf_sha256=digest(ref.astype('<f4')))
    return metrics


def measure():
    report = {'arms': {}, 'negative': {}, 'range_controls': []}
    for arm in (1, 2, 3):
        data = fixture(arm)
        m = Machine()
        integer = tuple(map(m.quant, data))
        row = report['arms'][arm] = {}
        for combine in (False, True):
            ref = eager(data, combine)
            try:
                row['combine' if combine else 'final'] = check(m.run(integer, combine), ref)
            except Refusal as e:
                row['stop'] = str(e)
        row['peak'] = m.stats
        if arm == 2:
            for fault in ('global', 'offset', 'down_div', 'inj_div', 'two', 'swap'):
                scores = check(Machine().run(integer, True, fault), ref)
                report['negative'][fault] = {k: [v['rel_l2'], v['abs_max']] for k, v in scores.items() if not v['ok']}
    assert div(np.arange(-7, 8), 2).tolist() == [round(i/2) for i in range(-7, 8)]
    m = Machine()
    for kind, k in [('inv', -1), ('inv', 256*S+1), ('silu', -128*256-1), ('silu', 128*256+1),
                    ('sigmoid', -8192*256-1), ('sigmoid', 8192*256+1), ('i32', 2**31), ('i64', 2**63)]:
        try:
            if kind == 'i32':
                m.wire(np.array([k]))
            elif kind == 'i64':
                m.raw(k)
            else:
                m.lut(kind, np.array([k]))
        except Refusal as e:
            assert str(e) == kind
            report['range_controls'].append([kind, k])
    neg = all(report['negative'].values()) and len(report['range_controls']) == 8
    if any('stop' in row for row in report['arms'].values()):
        report['verdict'] = 'STOP'
    else:
        good = all(v['ok'] for row in report['arms'].values() for site in ('final', 'combine') for v in row[site].values())
        report['verdict'] = 'PASS' if neg and good else 'FAIL'
    return report


if __name__ == '__main__':
    print(json.dumps(measure(), sort_keys=True, indent=2, allow_nan=False))
