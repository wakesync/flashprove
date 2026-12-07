"""Eager FP32 with BF16 round-to-even stores at native operator boundaries."""
import numpy as np


def bf(a):
    bits = np.asarray(a, dtype=np.float32).view(np.uint32)
    return ((bits + 32767 + ((bits >> 16) & 1)) & np.uint32(0xffff0000)).view(np.float32)


def fixture(arm):
    rng = np.random.default_rng(29600 + arm)
    x, w, b, d, u, i = [rng.standard_normal(shape) for shape in
                        [(4, 2048), 8192, 2048, (256, 8192), (8192, 256), (4, 8192)]]
    w *= .1
    if arm != 1:
        for m in (d, u, i):
            m /= np.sqrt(m.shape[1])
    if arm == 2:
        x *= np.array([.25, .5, 1, 2])[:, None]
        x[:, 0] = [8, -16, 32, -64]
    if arm == 3:
        x.fill(1)
        w.fill(0)
        d[0] = 1/16 - 1/2048
        u[:2] = 0
        u[:2, 0] = [64, -64]
        i[0], i[1] = 3.96875, -3.96875
    return tuple(map(bf, (x, w, b, d, u, i)))


def sigmoid(z):
    with np.errstate(over='ignore'):
        return 1 / (1 + np.exp(-z))


def eager(data, combine):
    x, w, b, d, u, i = data
    n = bf(((x * (1 / np.sqrt((x*x).mean(-1, keepdims=True) + 1e-6))).ravel()) * (1+w))
    z = bf(bf(d @ n) / 4)
    h = bf(z * sigmoid(z))
    gates = bf(sigmoid(bf(u @ h)))
    ans = {'mixed': bf(bf(gates*n).reshape(4, 2048).mean(0))}
    if combine:
        inj = bf(2 * bf(sigmoid(bf(bf(i @ n)/4))))
        ans.update(injection=inj, updated=bf(x + bf(b * inj[:, None])))
    return ans
