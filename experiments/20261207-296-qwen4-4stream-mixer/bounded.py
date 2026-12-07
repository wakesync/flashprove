"""Signed Q16 interpreter. Bounds use Python ints before np.int64 operations."""
import numpy as np

S = 65536


class Refusal(ValueError):
    pass


def magnitude(a):
    return max(abs(int(a.min())), abs(int(a.max())))


def div(n, d):
    q, r = np.divmod(n, d)
    return q + ((2*r > d) | ((2*r == d) & ((q & 1) != 0)))


class Machine:
    def __init__(self):
        self.stats = {}

    def peak(self, key, v):
        self.stats[key] = max(v, self.stats.get(key, 0))

    def wire(self, a):
        if a.min() < -(1 << 31) or a.max() >= 1 << 31:
            raise Refusal('i32')
        self.peak('i32_abs', magnitude(a))
        return a

    def raw(self, bound):
        if bound >= 1 << 63:
            raise Refusal('i64')
        self.peak('i64_preflight', bound)

    def quant(self, a):
        q = np.rint(a.astype(np.float64) * S)
        if not np.isfinite(q).all() or q.min() < -2**31 or q.max() >= 2**31:
            raise Refusal('conversion')
        return self.wire(q.astype(np.int64))

    def product(self, a, b):
        self.raw(magnitude(a)*magnitude(b))
        return self.wire(div(a*b, S))

    def dot(self, a, b, factor=1):
        self.raw(a.shape[1]*magnitude(a)*magnitude(b))
        return self.wire(div(a @ b, S*factor))

    def lut(self, kind, key):
        lo, hi = {'inv': (0, 256*S), 'silu': (-128*256, 128*256),
                  'sigmoid': (-8192*256, 8192*256)}[kind]
        if key.min() < lo or key.max() > hi:
            raise Refusal(kind)
        self.peak(kind+'_key_abs', magnitude(key))
        # Public table construction only. Integer keys select identical entries.
        indices, inverse = np.unique(key, return_inverse=True)
        if kind == 'inv':
            v = 1/np.sqrt(indices/S + 1e-6)
        else:
            z = indices/256
            t = np.exp(-np.abs(z))
            v = np.where(z >= 0, 1/(1+t), t/(1+t))
            if kind == 'silu':
                v *= z
        return self.wire(np.rint(v*S).astype(np.int64)[inverse].reshape(key.shape))

    def run(self, data, combine, fault=None):
        x, w, branch, down, up, inj = data
        groups = x.reshape(-1, 8192 if fault == 'global' else 2048)
        width = groups.shape[1]
        self.raw(width*magnitude(groups)**2)
        inv = self.lut('inv', div((groups*groups).sum(1), width*S))
        gain = self.wire(w + (0 if fault == 'offset' else S))
        n = self.product(self.product(groups, inv[:, None]).ravel(), gain)
        z = self.dot(down, n, 1 if fault == 'down_div' else 4)
        h = self.lut('silu', div(z, S//256))
        g = self.lut('sigmoid', div(self.dot(up, h), S//256))
        p = self.product(n, g).reshape(4, -1)
        self.raw(4*magnitude(p))
        out = {'mixed': self.wire(div(p.sum(0), 4))}
        if combine:
            s = self.dot(inj, n, 1 if fault == 'inj_div' else 4)
            a = self.wire(self.lut('sigmoid', div(s, S//256)) * (1 if fault == 'two' else 2))
            out['injection'] = a
            order = a[::-1] if fault == 'swap' else a
            out['updated'] = self.wire(x + self.product(order[:, None], branch))
        return out
