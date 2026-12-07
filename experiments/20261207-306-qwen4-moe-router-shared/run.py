"""One deterministic receipt on stdout. Run without -O."""
import hashlib
import json
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import numpy as np
import checker as ck

S, E = 65536, 1 << 24
N, D, F = 256, 2048, 512
peaks = {}


def bf(a):
    u = np.asarray(a,dtype='f4').view('u4')
    return ((u + np.uint32(32767) + ((u >> np.uint32(16)) & np.uint32(1))) & np.uint32(0xffff0000)).view('f4')


def sig(a):
    return np.exp(-np.logaddexp(np.float32(0),-a))


def checked(a):
    if int(np.min(a)) < -(1<<47) or int(np.max(a)) >= 1<<47:
        raise ValueError('wire overflow')
    return a


def fixed(a):
    return checked(np.rint(a.astype('f8')*S).astype('i8'))


def maxabs(a):
    return max(abs(int(np.min(a))),abs(int(np.max(a))))


def bound(m):
    peaks['accum_bound'] = max(m,peaks.get('accum_bound',0))
    if m >= 1<<63:
        raise ValueError('accumulator overflow')


def div(n,d):
    q,r = np.divmod(n,d)
    return checked(q + ((r > d-r) | ((r == d-r) & ((q & 1) != 0))))


def linear(a,x):
    bound(a.shape[1]*maxabs(a)*maxabs(x))
    return div(a @ x,S)


def product(a,b):
    bound(maxabs(a)*maxabs(b))
    return div(a*b,S)


def lut(op,k):
    lo,hi = (-512,0) if op == 'exp' else (-256,256)
    if int(k.min()) < S*lo or int(k.max()) > S*hi:
        raise ValueError('lookup domain')
    x = k.astype('f8')/S
    v = np.exp(x)*E if op == 'exp' else sig(x)*S*(x if op == 'silu' else 1)
    return checked(np.rint(v).astype('i8'))


def top(z):
    return np.argsort(-z,kind='stable')[:8].tolist()


def full(z):
    e = np.exp(z-z.max())
    p = e/e.sum()
    ids = top(p)
    norm = p[ids]/p[ids].sum()
    fast = e[ids]/e[ids].sum()
    pairs = sum(len(np.unique(z[p==v])) > 1 for v in np.unique(p))
    return ids,p,bf(norm),float(np.max(np.abs(norm-fast))),int(pairs)


def route(z):
    ids = top(z)
    e = lut('exp',z[ids]-z[ids[0]])
    return ids,div(e*S,e.sum())


def rand(f,c):
    return np.random.default_rng([306,f,c])


def matrix(r,shape,f):
    return bf(r.standard_normal(shape)/(1 if f == 1 else np.sqrt(shape[-1])))


def rejected(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return True
    return False


def rel(y,r):
    ref = r.astype('f8')
    return float(np.linalg.norm(y.astype('f8')/S-ref)/np.linalg.norm(ref))


def fixture(f):
    peaks.clear()
    x = bf(rand(f,0).standard_normal(D))
    router = matrix(rand(f,1),(N,D),f)
    if f == 2:
        x[:4] = [32,-24,16,-12]
    if f >= 3:
        x[0] = 1
        router.fill(0)
        router[:,0] = -1
        router[:7,0] = 2
        router[7:9,0] = [1,1+(f==3)/128]
    xq,rq = fixed(x),fixed(router)
    z = bf(router @ x)
    refids,p,refw,cancel,collapses = full(z)
    zq = linear(rq,xq)
    assert np.array_equal(zq,ck.lin(rq,xq))
    ids,w = route(zq)
    ck.route(zq,ids,w)
    controls = {}
    mutations = {'swap':[ids[1],ids[0],*ids[2:]], 'duplicate':ids[:-1]+ids[:1], 'invalid':ids[:-1]+[256]}
    if f == 3:
        mutations['strict cutoff'] = ids[:-1]+[7]
    if f == 4:
        mutations['tie cutoff'] = ids[:-1]+[8]
    for key,bad in mutations.items():
        controls[key] = rejected(ck.route,zq,bad,w)
    controls['lookup'] = rejected(lut,'exp',np.array([-512*S-1])) and rejected(ck.table,'exp',-512*S-1)
    gate = matrix(rand(f,2),(1,D),f)
    alpha = bf(sig(bf(gate @ x)))
    aq = lut('sigmoid',linear(fixed(gate),xq))
    ca = ck.table('sigmoid',int(ck.lin(fixed(gate),xq)[0]))
    assert ca == aq[0]
    ref = np.zeros(D,'f4')
    y = np.zeros(D,'i8'); early = y.copy()
    rows = {}
    for i in sorted(set(refids+ids+[256])):
        r = rand(f,3+i)
        mats = [matrix(r,shape,f) for shape in [(F,D),(F,D),(D,F)]]
        a,b,c = mats
        g = bf(a@x)
        h = bf(bf(g*sig(g))*bf(b@x))
        down = bf(c@h)
        if i in refids:
            ref = bf(ref+bf(down*refw[refids.index(i)]))
        elif i == 256:
            ref = bf(ref+bf(down*alpha))
        if i not in ids and i != 256:
            continue
        mq = list(map(fixed,mats)); a,b,c = mq
        hq = product(lut('silu',linear(a,xq)),linear(b,xq))
        dq = linear(c,hq)
        rows[i] = ck.expert(mq,xq)
        assert np.array_equal(dq,rows[i])
        if i in ids:
            wi = w[ids.index(i)]
            y = checked(y+product(dq,wi))
            early = checked(early+linear(c,product(hq,wi)))
        else:
            ungated = checked(y+dq)
            term = product(dq,aq)
            y = checked(y+term); early = checked(early+term)
    cy = ck.block([rows[i] for i in ids],w,rows[256],ca)
    assert np.array_equal(y,cy)
    ordered = np.argsort(-zq,kind='stable')
    return dict(ids=ids,ref_ids=refids,weights=w.tolist(),boundary_gap_q16=int(zq[ordered[7]]-zq[ordered[8]]),
                output_sha=hashlib.sha256(y.astype('<i8').tobytes()).hexdigest(),relative_l2=rel(y,ref),
                weight_abs=max(abs(float(v)/S-(float(refw[refids.index(i)]) if i in refids else 0)) for i,v in zip(ids,w)),
                sum_abs=abs(int(w.sum())-S)/S,cancel_abs=cancel,collapsed_probability_bins=collapses,
                fp32_topset_changed=set(top(z))!=set(refids),raw_weight_abs=float(np.max(abs(p[refids]-refw))),
                early_max_integer=maxabs(early-y),ungated_l2=rel(ungated,ref),controls=controls,**peaks)


def main():
    arms = [fixture(i) for i in range(1,5)]
    probe = np.full(256,-1,'f4'); probe[:7]=1; probe[7:9]=[0,2**-28]
    pi,_,_,_,bins = full(probe)
    gates = all(set(a['ids'])==set(a['ref_ids']) and a['relative_l2']<=.06 and a['weight_abs']<=.025 and a['sum_abs']<=4/S and a['cancel_abs']<=2e-7 and all(a['controls'].values()) for a in arms)
    controls = max(a['raw_weight_abs'] for a in arms)>.025 and max(a['early_max_integer'] for a in arms)>=1 and max(a['ungated_l2'] for a in arms)>.06
    print(json.dumps(dict(arms=arms,probe=dict(logit_ids=top(probe),prob_ids=pi,collapsed_bins=bins),verdict='PASS' if gates and controls and pi!=top(probe) else 'FAIL'),sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
