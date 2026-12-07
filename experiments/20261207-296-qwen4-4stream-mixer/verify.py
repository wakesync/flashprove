"""Independent integer output receipt replay: scalar Python ints and Decimal LUTs.

This is a numerical cross-check for the frozen fixtures, not a proof verifier.
"""
from decimal import Decimal as D, localcontext
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
from struct import pack
from reference import fixture

S = 2**16


def rn(n, d):
    q, rem = divmod(abs(n), d)
    q += rem*2 > d or (rem*2 == d and q % 2 == 1)
    return -q if n < 0 else q


@lru_cache(None)
def lookup(op, k):
    if op == 'inv':
        assert 0 <= k <= 256*S
        f = 1/(D(k)/S + D('0.000001')).sqrt()
    else:
        assert abs(k) <= (128 if op == 'silu' else 8192)*256
        x = D(k)/256
        f = 1/(1+(-x).exp())
        if op == 'silu':
            f *= x
    return round(S*f)


def q(x):
    return round(float(x)*S)


def project(matrix, vec, divisor):
    return [rn(sum(q(a)*b for a, b in zip(row, vec, strict=True)), S*divisor) for row in matrix]


def evaluate(data):
    x, w, branch, down, up, inj = data
    n = []
    for stream, row in enumerate(x):
        r = list(map(q, row))
        scale = lookup('inv', rn(sum(a*a for a in r), 2048*S))
        n.extend(rn(rn(a*scale, S)*(S+q(w[stream*2048+j])), S) for j, a in enumerate(r))
    hidden = [lookup('silu', rn(a, 256)) for a in project(down, n, 4)]
    gate = [lookup('sigmoid', rn(a, 256)) for a in project(up, hidden, 1)]
    mixed = [rn(sum(rn(n[k]*gate[k], S) for k in range(j, 8192, 2048)), 4) for j in range(2048)]
    injection = [2*lookup('sigmoid', rn(a, 256)) for a in project(inj, n, 4)]
    updated = [q(x[s, j]) + rn(injection[s]*q(branch[j]), S) for s in range(4) for j in range(2048)]
    return dict(mixed=mixed, injection=injection, updated=updated)


if __name__ == '__main__':
    here = Path(__file__).parent
    raw = (here/'one-run.json').read_bytes()
    assert json.loads((here/'repeats.json').read_text()) == [sha256(raw).hexdigest()]*5
    with localcontext() as ctx:
        ctx.prec = 64
        for arm, result in json.loads(raw)['arms'].items():
            outputs = evaluate(fixture(int(arm)))
            for site in ('final', 'combine'):
                for name, metadata in result[site].items():
                    values = outputs[name]
                    assert sha256(pack(f'<{len(values)}i', *values)).hexdigest() == metadata['q_sha256']
    print('Independent integer replay: all 12 output digests match.')
