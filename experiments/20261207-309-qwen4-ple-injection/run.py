"""Run from this directory. Writes canonical deterministic receipt to stdout."""
import os
os.environ['OPENBLAS_NUM_THREADS'] = os.environ['OMP_NUM_THREADS'] = '1'
import hashlib
import json
import numpy as np
import bounded as b
from fixture import fixture, eager, NAMES
from checker import reconstruct
from cost import counts


def digest(x):
    return hashlib.sha256(x.astype('<i8').tobytes()).hexdigest()


def sliced(data,start,stop):
    return (data[0][start:stop],data[1][start:stop],*data[2:])


def delta(x,y):
    return int(np.count_nonzero(x != y))


def edges(g):
    return bool(np.all((g[:,0]==0) & (g[:,1]>0) & (g[:,1]<1e-6) &
                       (g[:,2]<0) & (g[:,2]>-1e-6) & (g[:,3]<-1e-6)))


def arm(i):
    data = fixture(i)
    raw, root, ref = eager(data)
    oracle = reconstruct(data)
    fixed = tuple(map(b.encode,data))
    del data
    a, gate, out, state, n = b.chunk(fixed)
    oracle_diff = [delta(l,r) for l,r in zip((a,gate,out,state),oracle)]
    err = out/b.S-ref
    stats = dict(rel_l2=float(np.linalg.norm(err)/np.linalg.norm(ref.astype('d'))),
                 output_abs=float(abs(err).max()),gate_abs=float(abs(gate/b.S-root).max()))
    splits = []
    for s in range(1,len(n)):
        left = b.chunk(sliced(fixed,0,s))
        right = b.chunk(sliced(fixed,s,None),cache=left[3])
        pstate = np.concatenate((np.zeros((9,*n.shape[1:]),np.int64),n[:s]))[-9:]
        splits.append([s,delta(left[3],pstate),delta(np.concatenate((left[2],right[2])),out),delta(right[3],state)])
    mutations = {}
    if i == 1:
        for m in ['wrong_sign_at_zero','missing_clamp_floor']:
            mutations[m] = delta(b.chunk(fixed,mutation=m)[1],oracle[1])
    if i == 0:
        for m in ['wrong_rms_grouping','missing_gain_plus_one','swapped_stream_order','wrong_dilation']:
            mutations[m] = delta(b.chunk(fixed,mutation=m)[2],oracle[2])
        first = b.chunk(sliced(fixed,0,9))
        stale = b.chunk(sliced(fixed,9,None),cache=first[3],mutation='stale_conv_cache')
        mutations['stale_conv_cache'] = delta(stale[2],oracle[2][9:])
    edge = None if i != 1 else dict(eager=raw[0].tolist(),q32=a[0].tolist(),ok=edges(raw) and edges(a/b.S**2))
    passed = (not any(oracle_diff) and not any(any(row[1:]) for row in splits)
              and all(mutations.values()) and stats['rel_l2'] <= .02
              and stats['output_abs'] <= .20 and stats['gate_abs'] <= .06)
    return dict(verdict='STOP' if edge and not edge['ok'] else 'PASS' if passed else 'FAIL',
                errors=stats,oracle_diff_raw_gate_output_cache=oracle_diff,
                split_prefixcache_output_finalcache=splits,mutation_mismatches=mutations,
                f2_edges=edge,output_sha256=digest(out),state_sha256=digest(state))


def run():
    refused = {}
    for k,(lo,hi) in b.DOM.items():
        for label,n in [('low',lo-1),('high',hi+1)]:
            try:
                b.lut(k,np.array(n))
            except b.RangeError:
                refused[k+'_'+label] = True
            else:
                refused[k+'_'+label] = False
    try:
        b.budget(np.array([2**31-1]),np.array([2**31-1]),3)
    except b.RangeError:
        refused['accumulator'] = True
    else:
        refused['accumulator'] = False
    results = {name:arm(i) for i,name in enumerate(NAMES)}
    verdicts = [f['verdict'] for f in results.values()]
    return dict(verdict='STOP' if 'STOP' in verdicts else 'FAIL' if 'FAIL' in verdicts or not all(refused.values()) else 'PASS',
                fixtures=results,range_controls=refused,honest_range_violations=0,cost=counts())


if __name__ == '__main__':
    try:
        record = run()
    except b.RangeError as exc:
        record = {'verdict':'STOP','honest_range_error':str(exc)}
    print(json.dumps(record,indent=2,sort_keys=True,allow_nan=False))
