"""Independent whole-sequence interpreter. No candidate functions or LUTs."""
import math
import numpy as np


def reconstruct(data):
    s, h = 2**16, 2048
    e, x, g, c, w = data
    enc = lambda a: np.rint(a.astype('d')*s).astype('int64')
    # Blocked FP64 matmul is an exact integer oracle ONLY under this bound.
    e = enc(e).astype('d')
    projected = []
    for block in np.array_split(w, 80):
        b = enc(block).astype('d')
        if abs(b).max()*abs(e).max()*h >= 2**53:
            raise ValueError('inexact checker projection')
        projected.append(np.rint((e @ b.T)/s).astype('int64'))
    p = np.concatenate(projected, axis=1)
    x, g, c = map(enc, (x,g,c))

    def norm(a, offset):
        ss = sum(int(v)**2 for v in a)
        q, r = divmod(ss,h)
        key = q + int(2*r > h or (2*r == h and q%2))
        inv = round(s/math.sqrt(key/(s*s)+1e-6))
        def product(a,b):
            if float(abs(a).max()) * float(np.abs(b).max()) >= 2**53:
                raise ValueError('inexact checker norm')
            return np.rint(a.astype('d')*b/s).astype('int64')
        return product(product(a,inv),offset+s)

    raw, gates, out, rows = [], [], [], []
    for t, token in enumerate(p):
        ks = token[:4*h].reshape(4,h)
        normed, values, gs, rs = [], [], [], []
        for stream in range(4):
            k = norm(ks[stream], g[0,stream]); q = norm(x[t,stream],g[1,stream])
            z = sum(int(a)*int(b) for a,b in zip(k,q))*round(2**30/math.sqrt(h))
            a,r = divmod(z,2**30)
            address = a + int(r > 2**29 or (r == 2**29 and a%2))
            rs.append(address)
            root = round(s*math.sqrt(max(abs(address)/(s*s),1e-6)))
            y = root*((address>0)-(address<0))
            gs.append(y)
            sig = round(s/(1+math.exp(-y/s)))
            v = np.rint(token[4*h:].astype('d')*sig/s).astype('int64')
            values.append(v); normed.append(norm(v,g[2,stream]))
        raw.append(rs); gates.append(gs); rows.append(np.array(normed))
        acc = np.zeros((4,h),dtype='int64')
        for lag in (0,3,6,9):
            if t >= lag:
                acc += rows[t-lag]*c[3-lag//3]
        if abs(acc).max() >= 2**53:
            raise ValueError('inexact checker conv division')
        args = np.rint(acc.astype('d')/s)/s
        acts = [round(s*v/(1+math.exp(-v))) for v in args.flat]
        out.append(np.asarray(values)+np.reshape(acts,(4,h)))
    return tuple(np.asarray(z,dtype='int64') for z in (raw,gates,out,rows[-9:]))
