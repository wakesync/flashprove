"""Frozen BF16 fixtures and eager operator-boundary emulation."""
import numpy as np

H, C, L = 2048, 4, 12
NAMES = ['F1_scaled_normal', 'F2_zero_and_tiny_gate', 'F3_heavy_tail_outliers']


def bf(x):
    bits = np.asarray(x, dtype=np.float32).view(np.uint32)
    up = bits + np.uint32(0x7fff) + ((bits >> 16) & 1)
    return (up & np.uint32(0xffff0000)).view(np.float32)


def fixture(i):
    r = np.random.default_rng(30901 + i)
    e, h = r.normal(size=(L, H)), r.normal(size=(L, C, H))
    gain = r.normal(size=(3, C, H)) * .05
    conv = r.normal(size=(4, C, H)) * .25
    if i == 1:
        gain.fill(0)
        e.fill(0)
        e[:, 0] = 1
        h.fill(0)
        h[:, :, 1024:] = 1
        h[:, :, 1023] = [0, 1/256, -1/256, -1]
    if i == 2:
        e, h = np.sign(e)*abs(e)**3, np.sign(h)*abs(h)**3
        h *= np.array([.25, .5, 1, 2])[None, :, None]
        e[:, 0] = 32
        h[:, :, 0] = [8, -16, 32, -64]
    weights = np.empty(((C+1)*H, H), np.float32)
    for a in range(0, len(weights), 128):
        weights[a:a+128] = bf(r.normal(size=(128, H))/np.sqrt(H))
    if i == 1:
        k = weights[:C*H].reshape(C, H, H)
        k.fill(0)
        k[:, :1023, 0] = 1
        k[:, 1023, 0] = 1/256
    return tuple(map(bf, (e, h, gain, conv))) + (weights,)


def eager(data):
    e, h, gain, conv, w = data
    def norm(x, offset):
        inv = 1/np.sqrt((x*x).mean(-1, keepdims=True) + np.float32(1e-6))
        return bf(x*inv*(1+offset))
    p = bf(e @ w.T)
    k = norm(p[:, :C*H].reshape(-1, C, H), gain[0])
    q = norm(h, gain[1])
    raw = bf(bf(bf(k*q).sum(-1)) / np.float32(np.sqrt(H)))
    gate = bf(np.sign(raw)*bf(np.sqrt(np.maximum(abs(raw), bf(1e-6)))))
    value = bf(bf(1/(1+np.exp(-gate)))[:, :, None]*p[:, None, C*H:])
    n = norm(value, gain[2])
    acc = np.zeros_like(n)
    for j in range(4):
        lag = (3-j)*3
        acc[lag:] += n[:len(n)-lag]*conv[j]
    x = bf(acc)
    return raw, gate, bf(value + bf(x/(1+np.exp(-x))))
