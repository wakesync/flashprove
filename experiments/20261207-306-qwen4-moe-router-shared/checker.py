"""Independent integer equation checker. No candidate functions imported."""
from decimal import Decimal as D, localcontext
from functools import lru_cache
import numpy as np

S = 1 << 16


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def near(n, d):
    q, r = divmod(int(n), int(d))
    return q + (2*r > d or (2*r == d and q % 2 == 1))


def requant(a, d=S):
    return np.array([near(v, d) for v in a], dtype=np.int64)


def lin(w, x):
    # Use an independently ordered contraction, with a Python-int bound first.
    bound = max(abs(int(w.min())), abs(int(w.max()))) * max(abs(int(x.min())), abs(int(x.max()))) * x.size
    require(bound < 2**63, 'checker dot range')
    return requant(np.einsum('ij,j->i', w, x, optimize=False))


@lru_cache(maxsize=65536)
def table(op, key):
    k = int(key)
    lo, hi = (-512, 0) if op == 'exp' else (-256, 256)
    require(lo*S <= k <= hi*S, 'checker table domain')
    with localcontext() as ctx:
        ctx.prec = 48
        x = D(k)/S
        if op == 'exp':
            v = x.exp() * (1 << 24)
        else:
            v = S/(1+(-x).exp()) * (x if op == 'silu' else 1)
        return int(v.to_integral_value())


def route(z, ids, weights):
    require(len(ids) == len(set(ids)) == 8 and all(0 <= i < 256 for i in ids), 'invalid IDs')
    key = lambda i: (int(z[i]), -int(i))
    require(all(key(a) > key(b) for a,b in zip(ids,ids[1:])), 'rank')
    require(all(key(i) < key(ids[-1]) for i in set(range(256))-set(ids)), 'cutoff')
    e = [table('exp', int(z[i])-int(z[ids[0]])) for i in ids]
    require([near(v*S,sum(e)) for v in e] == list(weights), 'division')


def prod(x,y):
    return np.array([near(int(a)*int(b), S) for a,b in zip(x,np.broadcast_to(y,x.shape))])


def expert(mats, x):
    a,b,c = mats
    h = np.array([table('silu',int(v)) for v in lin(a,x)])
    return lin(c, prod(h,lin(b,x)))


def block(rows, weights, shared, scalar):
    # Per-coordinate reconstruction, not the candidate's expert-major reduction.
    return np.array([sum(near(int(v)*int(w), S) for v,w in zip(col,weights)) + near(int(s)*int(scalar),S) for col,s in zip(zip(*rows),shared)])
