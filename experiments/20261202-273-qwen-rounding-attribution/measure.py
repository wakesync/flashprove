"""Fresh-process replay and attribution. Receipts contain no real factors or w."""
import contextlib
import hashlib
import json
from pathlib import Path
import resource
import signal
import sys

from prepare import OLD, HERE, pins, utc, save
from cells import cells, category, controls, factors, CATEGORIES

TOKENS = [760,6511,314,14898]
ARGS = ('xq','xk','xv','ar','br','z','Wc','A','dtb','gain')
CELLS = ('A_B','a_B','A_b','a_b')


class Stop(Exception):
    pass


def require(cond,msg):
    if not cond:
        raise Stop(msg)


def freeze(a):
    b = a.copy()
    b.flags.writeable = False
    return b


@contextlib.contextmanager
def capture(fn):
    """Observe actual calls/returns; never replace the norm or recompute its result."""
    seen = []
    def observer(frame,event,ret):
        if frame.f_code is fn.__code__ and event=='return' and ret is not None:
            y,w,extra = ret
            seen.append({k:freeze(v) for k,v in dict(zi=frame.f_locals['z_int'][0],
                gain=frame.f_locals['gain'], o=frame.f_locals['o'][0], y=y[0], w=w[0], cg=extra['cg'][0]).items()})
    prior = sys.getprofile()
    sys.setprofile(observer)
    try:
        yield seen
    finally:
        sys.setprofile(prior)


def canonical_hash(obj):
    return hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def same(x,y,label,ctx,np):
    require(x.shape==y.shape,label+' shape')
    bad = np.argwhere(x!=y)
    if len(bad):
        ctx['index'] = list(map(int,bad[0]))
        raise Stop(label)


def replay(cache,rec,ctx,np,old):
    hist = json.loads((OLD/'runs/run-1.json').read_text())
    require(old.WIDTH==4 and old.packed.F==12 and old.packed.TOKENS==TOKENS,'fixture layout')
    inp = old.inputs(cache)
    rh = old.RH
    with capture(rh.IntHead.gated_norm) as norm:
        frozen = [(freeze(S[0]),freeze(o[0]),freeze(y[0])) for S,o,y in
                  rh.run_int(rh.IntHead(12,12,H=1),*(inp[k] for k in ARGS),{})]
    require(len(frozen)==len(norm)==4,'oracle token count')
    with capture(rh.IntHead.gated_norm) as packed_norm:
        trace,checks = old.packed.trace(inp)
    # trace computes a run_int reference first, then its own token loop.
    require(len(trace)==len(checks)==4 and len(packed_norm)==8,'packed token count')
    data = []
    rec['historical_replay'] = []
    for t,tok in enumerate(TOKENS):
        ctx.update(stage='historical replay',token=tok)
        S,o,y = frozen[t]
        vals = trace[t][0]
        require(checks[t]['token']==t and hist['baseline'][t]['token']==hist['candidate'][t]['token']==tok,'token alignment')
        require((S.shape,o.shape,y.shape)==((128,128),(128,),(128,)),'oracle shape')
        same(S,vals['S'],'state',ctx,np)
        same(o,vals['o'],'pre norm',ctx,np)
        same(o,norm[t]['o'],'norm input',ctx,np)
        same(y,norm[t]['y'],'norm return',ctx,np)
        same(norm[t]['w'],vals['w'],'packed w',ctx,np)
        for k,arr in norm[t].items():
            require(arr.shape==(128,),'norm shape '+k)
            for i in (t,t+4):
                same(arr,packed_norm[i][k],'norm trace '+k,ctx,np)
        raw,hi = old.storage(vals['y'])
        legacy = old.decode(raw)
        same(legacy,vals['y'],'legacy storage',ctx,np)
        require(not hi.any(),'legacy width')
        c,p,q,r,raw,high = old.candidate(vals['s_gate'],inp['gain_int'],vals['w'])
        actual = old.decode(raw)
        require(old.valid(p,q,r,high,raw).all(),'gain-first decode/floor')
        row = dict(token=tok,state_sha256=old.sha(S),pre_norm_sha256=old.sha(o),oracle_y_sha256=old.sha(y),
                   legacy_y_sha256=old.sha(legacy),decoded_y_sha256=old.sha(actual),stored_bytes_sha256=hashlib.sha256(raw).hexdigest(),
                   legacy_count=int(np.count_nonzero(legacy!=y)),legacy_max=int(np.abs(legacy-y).max()),
                   count=int(np.count_nonzero(actual!=y)),max_abs=int(np.abs(actual-y).max()))
        rec['historical_replay'].append(row)
        for k in ('state_sha256','pre_norm_sha256','oracle_y_sha256','legacy_y_sha256'):
            require(row[k]==hist['baseline'][t][k],k)
        for k in ('decoded_y_sha256','stored_bytes_sha256'):
            require(row[k]==hist['candidate'][t][k],k)
        require((row['legacy_count'],row['legacy_max'],row['count'],row['max_abs'])==
                ([24,2,25,18][t],[10,3,10,9][t],[2,1,2,2][t],[3,2,3,1][t]),'historical counts and maxima')
        data.append((norm[t],vals['s_gate'],inp['gain_int'],freeze(c),freeze(actual)))
    witnessed = [(t,j,int(norm[t]['y'][j]),int(data[t][-1][j])) for t in range(4) for j in range(128)
                 if norm[t]['y'][j]!=data[t][-1][j]]
    require(len(witnessed)==7 and witnessed[0]==(0,113,-3,0),'historical first witness')
    rec['first_baseline_difference'] = [760,113,-3,0]
    return data,{(t,j) for t,j,_,_ in witnessed}


def counts(rows):
    out = {'positions':len(rows)}
    for index,name in ((2,'coefficient'),(3,'output')):
        arr = [row[index] for row in rows]
        out[name] = dict(categories={c:sum(category(v)==c for v in arr) for c in CATEGORIES},
                         joint_only=sum(category(v)=='neither' and v[0]!=v[3] for v in arr),
                         equal_to_M2={s:sum(v[i]==v[0] for v in arr) for i,s in enumerate(CELLS)},
                         equal_to_gain_first={s:sum(v[i]==v[3] for v in arr) for i,s in enumerate(CELLS)})
    out['unequal_K_equal_y_vs_M2'] = {s:sum(k[i]!=k[0] and y[i]==y[0] for _,_,k,y in rows) for i,s in enumerate(CELLS)}
    return out


def experiment(cache,rec,ctx):
    pins()
    sys.path.insert(0,str(OLD))
    import compare as old
    import numpy as np
    require(np.__version__=='2.4.3','numpy version')
    data,targets = replay(cache,rec,ctx,np,old)
    ctx.clear()
    ctx['stage'] = 'signed controls'
    rec['controls'] = []
    for result in controls():
        rec['controls'].append(result)
        require(result['ok'],'hand arithmetic or false floor accepted')
    rows = []
    for t,(oracle,s,G,c,actual_y) in enumerate(data):
        for j in range(128):
            ctx.update(stage='endpoint certification',token=TOKENS[t],channel=j)
            all_digits = [cells(*factors(int(oracle['zi'][j]), float(oracle['gain'][j]), precision),
                                int(oracle['w'][j])) for precision in (80,160)]
            require(all_digits[0]==all_digits[1],'cross-precision decision')
            (a,g),K,Y,_ = all_digits[0]
            for observed,target,label in ((a,s[j],'rounded gate'),(g,G[j],'rounded gain'),(K[0],oracle['cg'][j],'M2 K'),
                                          (Y[0],oracle['y'][j],'M2 y'),(K[3],c[j],'gain-first K'),(Y[3],actual_y[j],'decoded gain-first y')):
                require(observed==int(target),label)
            rows.append((t,j,K,Y))
    ctx.clear()
    ctx['stage'] = 'classification'
    original = [row for row in rows if row[:2] in targets]
    seven = [dict(token=TOKENS[t],channel=j,outputs=Y,output_category=category(Y),coefficient_category=category(K),
                  K_equal_M2=[v==K[0] for v in K],K_equal_gain_first=[v==K[3] for v in K],
                  gate_reaches_wrong=Y[1]==Y[3],gain_reaches_wrong=Y[2]==Y[3],gain_stays_M2=Y[2]==Y[0]) for t,j,K,Y in original]
    counterexamples = [v for v in seven if not (v['gate_reaches_wrong'] and v['gain_stays_M2'])]
    rec['table'] = dict(order=CELLS,all=counts(rows),seven=counts(original),sites=seven,
                        array_sha256={s:{key:old.sha([r[ix][i] for r in rows]) for ix,key in ((2,'K'),(3,'y'))} for i,s in enumerate(CELLS)},
                        satisfying_sites=7-len(counterexamples),first_counterexample=next(iter(counterexamples),None))
    rec['fixture_outcome'] = 'FAIL' if counterexamples else 'PASS'


def main(cache,out):
    rec = dict(utc_start=utc(), source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (HERE/'measure.py',HERE/'cells.py',HERE/'prepare.py')})
    ctx = dict(stage='setup')
    with out.open('x') as f:
        try:
            # This process does not fork. An address-space cap bounds its RSS as well.
            resource.setrlimit(resource.RLIMIT_AS,(3750000000,3750000000))
            def timeout(signum,frame):
                raise Stop('comparison wall limit')
            signal.signal(signal.SIGALRM,timeout)
            signal.alarm(120)
            experiment(cache,rec,ctx)
            payload = {k:v for k,v in rec.items() if k!='utc_start'}
            rec['substantive_sha256'] = canonical_hash(payload)
            if out.name!='run-1.json':
                ref = json.loads(out.with_name('run-1.json').read_text())
                require(rec['substantive_sha256']==ref['substantive_sha256'],'determinism')
        except BaseException as e:
            rec.pop('table',None)
            rec.pop('fixture_outcome',None)
            rec.update(status='STOP', location=ctx, error_type=type(e).__name__)
            if isinstance(e,Stop):
                rec['reason']=str(e)
            raise
        finally:
            signal.alarm(0)
            json.dump(rec,f,indent=2,allow_nan=False)
            f.write('\n')
    print(rec['fixture_outcome'],rec['substantive_sha256'])


if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
