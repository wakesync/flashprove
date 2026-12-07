"""Q16 datapath. Only public LUT construction and input encoding use float."""
import math
import numpy as np

S, H = 65536, 2048
DOM = {'rms': (0, 4096*S*S), 'root': (-128*S*S, 128*S*S),
       'sigmoid': (-16*S, 16*S), 'silu': (-64*S, 64*S)}


class RangeError(ValueError):
    pass


def check(x, lo, hi):
    if np.min(x) < lo or np.max(x) > hi:
        raise RangeError(f'value outside [{lo},{hi}]')
    return x


def wire(x):
    return check(x, -2**31, 2**31-1)


def encode(x):
    return wire(np.rint(x.astype(np.float64)*S)).astype(np.int64)


def peak(x):
    return max(abs(int(x.min())), abs(int(x.max())))


def budget(a, b, count):
    if peak(a)*peak(b)*count > 2**63-1:
        raise RangeError('unsafe signed-64 accumulator')


def div(n, d):
    q, r = np.divmod(n, d)
    return q + ((2*r > d) | ((2*r == d) & ((q % 2) != 0)))


def lut(kind, address, mutation=''):
    check(address, *DOM[kind])
    x = np.asarray(address, np.float64) / (S*S if kind in ('root','rms') else S)
    if kind == 'rms':
        y = 1/np.sqrt(x+1e-6)
    elif kind == 'root':
        floor = 0 if mutation == 'missing_clamp_floor' else 1e-6
        sign = np.where(x == 0, 1, np.sign(x)) if mutation == 'wrong_sign_at_zero' else np.sign(x)
        y = sign*np.sqrt(np.maximum(abs(x), floor))
    elif kind == 'sigmoid':
        y = 1/(1+np.exp(-x))
    else:
        y = x/(1+np.exp(-x))
    return wire(np.rint(y*S)).astype(np.int64)


def mul(a,b):
    budget(a,b,1)
    return wire(div(a*b,S))


def norm(x,w,m):
    groups = 1 if m == 'wrong_rms_grouping' else 4
    z = x.reshape(len(x), groups, -1)
    width = z.shape[-1]
    budget(z,z,width)
    adr = div((z*z).sum(-1,keepdims=True),width)
    g = wire(w + (0 if m == 'missing_gain_plus_one' else S))
    return mul(mul(z,lut('rms',adr)).reshape(x.shape),g)


def project(e,w):
    budget(e,w,H)
    return wire(div(e @ w.T,S))


def chunk(data, cache=None, mutation=''):
    e,h,w,c,matrix = data
    p = project(e,matrix)
    k = norm(p[:, :4*H].reshape(-1,4,H),w[0],mutation)
    q = norm(h,w[1],mutation)
    if mutation == 'swapped_stream_order':
        q = np.roll(q,1,axis=1)
    budget(k,q,H)
    dots = (k*q).sum(-1)
    # Widen before multiply; the bound is < 2^63 * 2^30 < 2^95.
    coef = round(2**30/math.sqrt(H))
    if peak(dots)*coef >= 2**95:
        raise RangeError('unsafe signed-96 product')
    raw = np.array([wide_div(int(d)*coef, 2**30)
                    for d in dots.flat], dtype=np.int64).reshape(dots.shape)
    gate = lut('root',raw,mutation)
    v = mul(lut('sigmoid',gate)[:,:,None],p[:,None,4*H:])
    n = norm(v,w[2],mutation)
    if cache is None or mutation == 'stale_conv_cache':
        cache = np.zeros((9,4,H),np.int64)
    hist = np.concatenate((cache,n))
    budget(hist,c,4)
    stride = 1 if mutation == 'wrong_dilation' else 3
    conv = sum(hist[9-(3-j)*stride:9-(3-j)*stride+len(e)]*c[j] for j in range(4))
    return raw, gate, wire(v + lut('silu',wire(div(conv,S)))), hist[-9:].copy(), n


def wide_div(n,d):
    q,r = divmod(n,d)
    return q + (2*r > d or (2*r == d and q%2))
