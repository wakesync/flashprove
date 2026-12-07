"""Run once per process; emit one JSON receipt to stdout (no grid files)."""
import os
import resource
import shutil
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, floor
from pathlib import Path

os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:2])
os.environ['OPENBLAS_NUM_THREADS'] = '1'
resource.setrlimit(resource.RLIMIT_AS, (10**9, 10**9))
import numpy as np

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / '20261202-274-expert-asymmetric-cap'
sys.path.insert(0, str(OLD))
from lowering import certified_table, lower
from oracles import deepseek, glm

BAR = F(198050379, 10**12)
S, DEN = 2**46, 2**54
RAW = range(-8192, 8192)
NAMES = ('deepseek', 'glm')


def baseline(words):
    pins = json.loads((OLD/'runs/run-1.json').read_text())['payload']['scores']['candidate']
    out = {}
    with localcontext(prec=180):
        for name, read in zip(NAMES, (deepseek(100), glm(100))):
            maximum, count, misses = -1, 0, 0
            for G in RAW:
                for U in (-8192,-2561,-2560,-2559,-256,-1,0,1,256,2559,2560,2561,8191):
                    k,v,_,y = lower(words,G,U,'candidate')
                    g,u,ref = read(G,U)
                    err = abs(D(y)/4096-ref)
                    misses += int(g*256 != k or u*256 != v or err > D(1)/4096)
                    if err > maximum:
                        maximum, first = err, [G,U,y]
                    count += 1
            assert count == 212992 and not misses and first == [-3092,-8192,2]
            assert maximum == D(pins[name]['max_error'])
            out[name] = dict(pairs=count, misses=misses, first=first, maximum=str(maximum))
    return out


def axes(name):
    # Source computations use real units. Compare original raw membership,
    # not just class histograms or equality of the final rounded products.
    kg,vu,first_g,first_u = Counter(),Counter(),{},{}
    for r in RAW:
        if name == 'deepseek':
            u = D(r)/256
            u = -10 if u < -10 else 10 if u > 10 else u
            g = D(r)/256
            if g > 10: g = 10
        else:
            g = min(D(r)*D('0.00390625'), 10)
            u = max(-10,min(10,D(r)*D('0.00390625')))
        k,v = int(g*256),int(u*256)
        assert g*256 == k == min(r,2560) and u*256 == v == max(-2560,min(r,2560))
        kg[k] += 1
        vu[v] += 1
        first_g.setdefault(k,r)
        first_u.setdefault(v,r)
    assert list(kg) == list(range(-8192,2561)) and list(vu) == list(range(-2560,2561))
    assert all(n == (5632 if k == 2560 else 1) for k,n in kg.items())
    assert all(n == (5633 if v == -2560 else 5632 if v == 2560 else 1) for v,n in vu.items())
    assert kg.total() == vu.total() == len(RAW)
    return kg,vu,first_g,first_u


def gates(name,raw):
    with localcontext(prec=100):
        if name == 'deepseek':
            g = D(raw)/256
            if g>D(10): g=D(10)
            z=(-g).exp()
            ends=[F(g)/(1+F(t)) for t in (z.next_minus(),z.next_plus())]
        else:
            g=min(D(10),D(raw)*D('0.00390625'))
            z=g.exp()
            ends=[F(g)*F(t)/(1+F(t)) for t in (z.next_minus(),z.next_plus())]
    return sorted(ends)


def exact(g,v,y):
    a,b=sorted(t*v/256 for t in g)
    c=F(y,4096)
    return [a,b], [max(0,a-c,c-b),max(abs(c-a),abs(c-b))]


def controls(words):
    for name in NAMES:
        k,v,t,y=lower(words,2816,2,'candidate')
        assert (k,v,t,y)==(2560,2,655330,320)
        ref,err=exact(gates(name,2816),v,y)
        assert F('0.0781214')<ref[0]<=ref[1]<F('0.0781215') and err[1]<F('0.0000036')
        assert t*v//4096==319 and exact(gates(name,2816),v,319)[1][0]>F('0.0002405')>BAR
        k,v,t,y=lower(words,0,-8192,'candidate')
        assert (k,v,t,y)==(0,-2560,0,0) and exact(gates(name,0),v,y)==([0,0],[0,0])
        reader=deepseek(100) if name=='deepseek' else glm(100)
        assert reader(0,-8192)[1]*256==v != -8192


def rne(product):
    q,r=np.divmod(product,4096)
    return q+((r>2048)|((r==2048)&((q&1)==1)))


def sweep(words):
    maps=[axes(n) for n in NAMES]
    v=np.arange(-2560,2561,dtype=np.int64)
    cuts=[floor(BAR*DEN),DEN//4096]
    assert cuts[0]==3567758452259
    assert 655360*2560<2**31 and 409600*2**42<2**61 and 10*S*2560<2**61
    ties=np.array([-6144,-2048,2048,6144],dtype=np.int64)
    assert list(rne(ties))==[round(F(int(a),4096)) for a in ties]
    stats=[dict(raw_misses=0,distinct_misses=0,old_bar_raw_misses=0,cap_misses=0,first_failure=None) for _ in NAMES]
    best=[None,None]
    hashes=[sha256(),sha256()]
    for k,t in zip(range(-8192,2561),words,strict=True):
        if k%256==0: assert shutil.disk_usage(HERE).free>=10**10
        y=rne(t*v)
        c=y*2**42
        gs=[gates(n,m[2][k]) for n,m in zip(NAMES,maps)]
        assert max(g[0] for g in gs)<=min(g[1] for g in gs)
        for s,(g,(kg,vu,fg,fu)) in enumerate(zip(gs,maps)):
            st=stats[s]
            L,H=floor(g[0]*S),ceil(g[1]*S)
            assert -10*S<=L<=H<=10*S
            a,b=L*v-c,H*v-c
            lo=np.maximum(0,np.maximum(np.minimum(a,b),-np.maximum(a,b)))
            hi=np.maximum(abs(a),abs(b))
            if k in (-8192,-3092,-2561,-2560,-2559,-1,0,1,2559,2560) or k%1024==0:
                for u in (-2560,-2559,-2,-1,0,1,2,2559,2560):
                    j=u+2560
                    scalar=round(F(t*u,4096))
                    aa,bb=sorted(p*u-scalar*2**42 for p in (L,H))
                    assert (int(y[j]),int(lo[j]),int(hi[j]))==(scalar,max(0,aa,-bb),max(abs(aa),abs(bb)))
            def witness(j):
                u=int(v[j]); yy=int(y[j]); ref,e=exact(g,u,yy)
                return dict(G=fg[k],U=fu[u],k=k,v=u,T=t,y_q12=yy,decoded=str(F(yy,4096)),oracle=list(map(str,ref)),error=list(map(str,e)))
            for i,(cut,bar) in enumerate(zip(cuts,(BAR,F(1,4096)))):
                mask=lo>cut
                for j in np.flatnonzero((~mask)&(hi>cut)):
                    _,e=exact(g,int(v[j]),int(y[j]))
                    assert e[0]>bar or e[1]<=bar
                    mask[j]=e[0]>bar
                hashes[s].update(np.packbits(mask).tobytes())
                indices=np.flatnonzero(mask)
                if indices.size:
                    n=kg[k]*sum(vu[int(v[j])] for j in indices)
                    if i==0:
                        st['raw_misses']+=n
                        st['distinct_misses']+=int(indices.size)
                        if st['first_failure'] is None: st['first_failure']=witness(indices[0])
                    else: st['old_bar_raw_misses']+=n
            threshold=int(lo.max())
            if best[s]: threshold=max(threshold,ceil(best[s][0]*DEN))
            for j in np.flatnonzero(hi>=threshold):
                u=int(v[j]); _,(low,high)=exact(g,u,int(y[j]))
                prev=best[s]
                if prev is None or low>prev[1]: best[s]=(low,high,witness(j))
                elif high>=prev[0]:
                    assert (low,high,k,abs(u))==(prev[0],prev[1],prev[2]['k'],abs(prev[2]['v']))
    for s,st in enumerate(stats):
        st['first_maximum']=best[s][2]
        st['comparison_mask_sha256']=hashes[s].hexdigest()
    return dict(zip(NAMES,stats))


def main():
    assert __debug__ and shutil.disk_usage(HERE).free>=10**10
    words,digest=certified_table()
    assert len(words)==10753 and digest=='12ba7d14215acc4c174805fef99f827de09430c6a46d07f617d5b57a1682150a'
    old=baseline(words)
    controls(words)
    full=sweep(words)
    return dict(table_sha256=digest,baseline=old,scored_distinct_per_source=55066113,scored_raw_per_source=268435456,controls='both rejected per source',full=full)


if __name__=='__main__':
    start=time.monotonic()
    receipt=dict(start=datetime.now(timezone.utc).isoformat())
    try:
        p=main()
        receipt.update(payload=p,payload_sha256=sha256(json.dumps(p,sort_keys=True,separators=(',',':')).encode()).hexdigest(),verdict='FAIL' if any(r['raw_misses'] for r in p['full'].values()) else 'PASS')
    except Exception as exc:
        import traceback
        receipt.update(verdict='STOP',fault=type(exc).__name__,reason=str(exc),line=traceback.extract_tb(exc.__traceback__)[-1].lineno)
    receipt.update(elapsed_seconds=time.monotonic()-start,peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print(json.dumps(receipt,sort_keys=True,indent=2))
    sys.exit(int(receipt['verdict']=='STOP'))
