"""One stage per invocation. Never overwrite a receipt or skip a failed gate."""
from pathlib import Path
import sys
import numpy as np
from prepare import HERE, P, check, load, now, store
import candidate as baseline  # PR 256
from router import Reject, require, shift, table
import widened

RUNS=HERE/'runs'
STAGES=['baseline','fixtures-b',*[f'candidate-{i}' for i in range(1,6)]]
SETS={'original':(2426,90),'heldout':(199,3)}


def fixtures():
    m=np.array([[-7,-5,-3,-1,1,3,5,7]],dtype=float)/512
    r=widened.router_input(m).tolist(); e=baseline.convert(m,6,'expert').tolist()
    require(r==[[-4,-2,-2,0,0,2,2,4]] and e==[[-1,-1,0,0,0,0,1,1]],'conversion midpoints')
    s=shift(np.array([512,-512,1536,-1536],dtype='i8'),10).tolist(); require(s==[1,0,2,-1],'signed shift midpoints')
    edge=widened.router_input(np.array([[-8191,8191]],dtype=float)/256).tolist(); require(edge==[[-8191,8191]],'valid endpoints')
    bad=[]
    for i in [-8192,8192]:
        try: widened.router_input(np.array([[i]],dtype=float)/256)
        except Reject as err:
            require(err.site=='router input clip' and err.details==dict(token=0,channel=0,events=1,denominator=1),'wrong rejection'); bad.append(i)
        else: raise Reject('invalid fixture accepted',scaled_input=i)
    return dict(router=r,expert=e,shifted=s,valid=edge,rejected=bad)


def capture(compute,d,s,t):
    # Observe the two unchanged top-k calls, without changing either return value.
    orig=baseline.ic.topk_lowest; selections=[]
    def observe(scores,k):
        ids=orig(scores,k); selections.append(ids.copy()); return ids
    baseline.ic.topk_lowest=observe
    try: result=compute(d,s,t)
    finally: baseline.ic.topk_lowest=orig
    f,i=selections; mismatch=np.flatnonzero((f!=i).any(1)).tolist(); hist=result['historical']
    require(baseline.base.sha(i)==result['hashes']['sel_i'] and len(mismatch)==hist['flips'],'observed choices')
    result.update(mismatch_positions=mismatch,float_choice_sha256=baseline.base.sha(f))
    return result


def first_failure(r):
    h=r['historical']
    def number(x): return float('inf') if x=='infinity' else x
    for flag,ok in [('set_median',number(h['median'])<=.01),('set_max',number(h['maximum'])<=.05),('set_flips',100*h['flips']<=h['tokens'])]:
        if not ok:return flag
    for p in r['prompts']:
        for k in ('token_median','token_max','choice_changes','zero_events'):
            if not p['gates'][k]:return p['id']+':'+k
    return None


def execute(stage,d,rec):
    baseline_run=stage=='baseline'; i=STAGES.index(stage)
    check(load(RUNS/(('inputs' if i==0 else STAGES[i-1])+'.json'))['status']=='PASS','previous gate')
    check(np.__version__=='2.3.5','NumPy version'); np.seterr(over='raise',invalid='raise',divide='raise',under='ignore')
    if stage=='fixtures-b':
        check(load(RUNS/'inputs-b.json')['status']=='PASS','rebuilt input gate')
        rec['fixtures']=fixtures(); return
    t=table(); rec['sets']={}
    for s,(n,flips) in SETS.items():
        rec['active_set']=s; expected=[load(P/f'runs/{s}-{tag}.json') for tag in ('A','B')]
        res=capture(baseline.compute if baseline_run else widened.compute,d,s,t); rec['sets'][s]=res
        if baseline_run:
            for x in expected:
                require(x['status']=='PASS' and x['hashes']==res['hashes'] and x['reference_sha256']==res['reference_sha256'] and x['historical']['flips']==res['historical']['flips']==flips and x['historical']['tokens']==res['historical']['tokens']==n,'baseline not reproduced',dataset=s)
        else:
            b=load(RUNS/'baseline.json')['sets'][s]; hist=res['historical']
            require(res['reference_sha256']==expected[0]['reference_sha256'] and res['float_choice_sha256']==b['float_choice_sha256'] and hist['tokens']==n and res['hashes']['m_i']==b['hashes']['m_i'],'reference or expert input drift')
            before=set(b['mismatch_positions']); after=set(res['mismatch_positions']); res['transitions']=dict(recovered=len(before-after),introduced=len(after-before),retained=len(before&after))
            res['first_failure']=first_failure(res); require((res['first_failure'] is None)==res['passes'],'decision disagreement')
            for p in res['prompts']:p['ranges']['m_router_clip']=dict(events=0,denominator=p['n_tokens']*2304)
            if stage!='candidate-1':
                prior=load(RUNS/'candidate-1.json')['sets'][s]; require(res==prior,'nondeterministic result',dataset=s)
    del rec['active_set']


if __name__=='__main__':
    stage=sys.argv[1]; check(stage in STAGES,'unknown stage'); target=RUNS/(stage+'.json'); check(not target.exists(),'already run'); rec=dict(stage=stage,status='STOP',utc_start=now())
    try:
        execute(stage,Path(sys.argv[2]),rec); rec['status']='PASS'  # integrity, not fidelity
    except Reject as err:
        rec['reject']=dict(site=err.site,**err.details); raise
    except Exception as err:
        rec['error_type']=type(err).__name__; raise
    finally:
        rec['utc_end']=now(); store(target,rec)
