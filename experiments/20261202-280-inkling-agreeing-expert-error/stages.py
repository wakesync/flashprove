"""Frozen baseline, hand controls and ordered path. No stage overwrites a receipt."""
import sys
from pathlib import Path
import signal
import numpy as np
from common import W, RUNS, PROMPTS, check, filehash, load, receipt
sys.path.insert(0,str(W))
import score
from score import widened as w
from candidate import base, convert, ic, ratios, value
from router import shift


def need(name):
    obj=load(RUNS/(name+'.json')); check(obj['status']=='PASS','previous gate'); return obj


def baseline(rec,d):
    need('inputs'); refsets=load(W/'runs/candidate-1.json')['sets']; t=score.table(); rec['sets']={}
    for key,(n,nflip) in {'original':(2426,26),'heldout':(199,2)}.items():
        expected=refsets[key]; frozen={}; rec['active_set']=key
        def observe(frame,event,arg):
            if event!='return' or frame.f_code is not w.compute.__code__ or arg is None:
                return
            local=frame.f_locals
            for pid,a,b in local['spans']:
                if pid not in PROMPTS[key]: continue
                check(b-a==PROMPTS[key][pid],'frozen span length')
                path=d/(pid+'.npz')
                # Copy only registered positions at the return of the unmodified computation.
                data={k:local[k][a:b] for k in ('U','m','sel','fsel','w','fw','oi','ref')}
                check(np.array_equal(data['sel'],data['fsel']),'frozen membership')
                with path.open('xb') as f: np.savez(f,**data)
                frozen[pid]=filehash(path); path.chmod(0o400)
        sys.setprofile(observe)
        try: measured=score.capture(w.compute,d,key,t)
        finally: sys.setprofile(None)
        row={k:measured[k] for k in ('hashes','reference_sha256','float_choice_sha256','mismatch_positions')}
        row.update(tokens=measured['historical']['tokens'],flips=measured['historical']['flips'],snapshots=frozen,prompts={})
        rec['sets'][key]=row
        check(all(measured[k]==expected[k] for k in ('hashes','reference_sha256','float_choice_sha256','mismatch_positions','weight_exponents','shifts')) and row['tokens']==expected['historical']['tokens']==n and row['flips']==expected['historical']['flips']==nflip,'baseline not reproduced')
        check(list(frozen)==list(PROMPTS[key]),'frozen prompt order')
        for p,q in zip(measured['prompts'],expected['prompts'],strict=True):
            check(p['id']==q['id'],'baseline prompt order')
            if p['id'] not in frozen: continue
            record={k:p[k] for k in ('n_tokens','flips','token_median','token_max')}; row['prompts'][p['id']]=record
            check(record=={k:q[k] for k in record} and p['flips']==0 and p['token_median']>.01,'baseline not reproduced')
    del rec['active_set']


def closed(a):
    return abs(sum(a)-1)<=1e-8


def project(path,ref):
    check(all(np.isfinite(v).all() for v in [*path,ref]),'nonfinite path')
    r=path[0]-ref; norm=np.linalg.norm(ref)
    check(np.linalg.norm(path[-1]-ref)<=1e-12*max(1,norm),'endpoint')
    if np.all(r==0): return [0.]*5,True
    den=np.dot(r,r); check(np.isfinite(den) and den>0,'projection denominator')
    a=[float(np.dot(old-new,r)/den) for old,new in zip(path[:-1],path[1:],strict=True)]
    check(all(np.isfinite(a)) and closed(a),'projection closure')
    return a,False


def fixtures(rec,d):
    need('baseline'); path=[np.array([x],float) for x in (4,3,5,3,2,0)]
    a,z=project(path,np.zeros(1)); check(not z and a==[.25,-.5,.5,.25,.5],'hand signed shares')
    bad=a.copy(); bad[1]=-bad[1]; rec.update(shares=a,correct_sum=sum(a),wrong_sum=sum(bad),wrong_accepted=bool(closed(bad)))
    check(not rec['wrong_accepted'],'wrong sign accepted')


def add_expert(Y,acc,x,i,ex,sh,gain,matrices):
    sel=x['sel']; ti,slot=np.nonzero(sel==i)
    if not ti.size: return
    fi,fslot=np.nonzero(x['fsel']==i); check(np.array_equal(ti,fi),'expert ID join')
    fw=x['fw'][fi,fslot,None]; m=x['m'][ti]; U=x['U'][ti]; gate,up,down=matrices
    G=convert(base.rn32_gain(gate,gain),ex['g'],'Wg'); V=convert(base.rn32_gain(up,gain),ex['u'],'Wu'); D=convert(down,ex['d'],'Wd')
    gw=shift(ic.imatmul(m,G.T,'gate'),sh['gate']); uw=shift(ic.imatmul(m,V.T,'up'),sh['up'])
    ka,_=ic.key_of(gw); kb,_=ic.key_of(uw); prod=ic.tab(ic.TA,ka)*ic.tab(ic.TB,kb)
    y=shift(ic.imatmul(prod,D.T,'down'),sh['down']); acc[ti]+=x['w'][ti,slot,None]*y
    Y[1][ti]+=fw*(y/4096.); Y[2][ti]+=fw*((prod/65536.)@down.T)
    Y[3][ti]+=fw*((ic.fA(gw/256.)*ic.fB(uw/256.))@down.T)
    for j,u in ((4,m/64.),(5,U)):
        v=u*gain; gg=v@gate.T; uu=v@up.T
        Y[j][ti]+=fw*((ic.fA(gg)*ic.fB(uu))@down.T)


def attribute(rec,d,index):
    b=need('baseline')['sets']; need('fixtures' if index==1 else f'path-{index-1}')
    expected=load(W/'runs/candidate-1.json')['sets']; rec['prompts']={}
    exs=base.Experts(d/'t'); gain=ic.bf16(base.rd(d/'t',base.L0+'mlp_norm.weight'),(2304,))
    for key,ps in PROMPTS.items():
        for pid,n in ps.items():
            rec['active_prompt']=pid; p=d/(pid+'.npz'); check(filehash(p)==b[key]['snapshots'][pid],'snapshot digest')
            with np.load(p,allow_pickle=False) as archive: x={k:archive[k] for k in archive.files}
            for arr in x.values(): arr.flags.writeable=False
            ref=x['ref']; Y=[x['oi']/4096.,*[np.zeros_like(ref) for _ in range(5)]]; acc=np.zeros_like(x['oi']); ids=x['sel']
            check(ref.shape==(n,2304) and ids.shape==(n,8) and np.array_equal(ids,x['fsel']) and (np.diff(ids,axis=1)>0).all(),'matching frozen IDs')
            for i in np.unique(ids):
                add_expert(Y,acc,x,i,expected[key]['weight_exponents'],expected[key]['shifts'],gain,exs.get(i))
            check(np.array_equal(shift(acc,13),x['oi']),'integer expert reconstruction')
            rel=ratios(np.linalg.norm(Y[0]-ref,axis=1),np.linalg.norm(ref,axis=1)); med=value(np.median(rel)); peak=value(np.max(rel)); old=b[key]['prompts'][pid]
            check((med,peak)==(old['token_median'],old['token_max']),'baseline token error')
            a=[]; nz=0
            for pos in range(n):
                line,zero=project([stage[pos] for stage in Y],ref[pos]); a.append(line); nz+=int(zero)
            a=np.asarray(a); combo=a[:,1]+a[:,3]
            rec['prompts'][pid]=dict(tokens=n,zero_error=nz,token_error_median=med,token_error_max=peak,median_shares=np.median(a,axis=0).tolist(),median_a2_plus_a4=float(np.median(combo)),hashes=dict(path=[base.sha(v) for v in Y],reference=base.sha(ref),ratios=base.sha(rel),shares=base.sha(a),combined=base.sha(combo),sorted_ids=base.sha(ids),float_weights=base.sha(x['fw'])))
    del rec['active_prompt']
    if index>1: check(rec['prompts']==need('path-1')['prompts'],'nondeterministic path')


def execute(rec,d,stage):
    def timeout(*_): raise TimeoutError('elapsed budget')
    signal.signal(signal.SIGALRM,timeout); signal.alarm(540)
    check(np.__version__=='2.3.5','NumPy version'); np.seterr(over='raise',invalid='raise',divide='raise',under='ignore')
    if stage=='baseline': baseline(rec,d)
    elif stage=='fixtures': fixtures(rec,d)
    else: attribute(rec,d,int(stage.split('-')[1]))
    signal.alarm(0)


if __name__=='__main__':
    stage=sys.argv[1]; check(stage in ('baseline','fixtures',*[f'path-{i}' for i in range(1,6)]),'stage name')
    receipt(stage,execute,Path(sys.argv[2]),stage)
