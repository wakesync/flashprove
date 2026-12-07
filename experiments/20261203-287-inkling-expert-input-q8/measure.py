"""One exclusive-create, fail-closed stage per invocation; see README.md."""
import argparse
import hashlib
import json
import os
import re
import resource
import signal
import statistics
import subprocess
import sys
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
A = HERE.parent / '20261202-280-inkling-agreeing-expert-error'
sys.path.insert(0, str(A))
from common import F, R, W, check, dump, load, now

RUNS = HERE / 'runs'
STAGES = ['inputs', 'baseline', 'fixtures', *(f'candidate-{i}' for i in range(1, 6)), 'summary']
FOUR = {'original': ['p02-ordinary-paragraph'], 'heldout': ['h02', 'h07', 'h08']}
PIN = 'ed40e7da625f594fc9c4990f5f66be24873c22d7'
REPO = 'thinkingmachines/Inkling-2-Mini'


def audit_fetch(label):
    if script := os.environ.get('DISK_AUDIT'):
        subprocess.run([sys.executable, script, label], check=True)


def inputs(rec, args):
    import validate
    audit_fetch('before pinned revision metadata')
    url = f'https://huggingface.co/api/models/{REPO}/revision/{PIN}'
    with urllib.request.urlopen(url, timeout=40) as res:
        rec['pinned_resolution'] = json.load(res)['sha']
    check(rec['pinned_resolution'] == PIN, 'revision resolution')
    audit_fetch('before current ref pointer metadata')
    with urllib.request.urlopen(f'https://huggingface.co/api/models/{REPO}/refs', timeout=40) as res:
        refs = json.load(res)['branches']
    current, = [b['targetCommit'] for b in refs if b['ref'] == 'refs/heads/main']
    check(re.fullmatch('[a-f0-9]{40}', current), 'current ref')
    rec['current_revision'] = current
    validate.inputs(rec, args.view, args.base, args.optional)
    for p in load(args.view/'original-prompts.json')['prompts']:
        ids = p['token_ids']
        check(len(ids) == p['n_tokens'] and hashlib.sha256(json.dumps(ids).encode()).hexdigest() == p['ids_sha256'], 'original IDs')


def fixtures(rec, q, np):
    u = np.array([[-7,-5,-3,-1,1,3,5,7]], dtype=float)/512
    eight = q.expert_input(u)[0].tolist()[0]; six = q.convert(u, 6, 'hand Q6').tolist()[0]
    rec.update(q8=eight, q6=six)
    check(eight == [-4,-2,-2,0,0,2,2,4] and six == [-1,-1,0,0,0,0,1,1], 'signed halves and eighths')
    u = np.zeros((1,2304)); u[0,0] = 3/512
    gate = np.zeros((1,2304), dtype='i8'); gate[0,0] = 2048
    m = q.expert_input(u)[0]
    ds = [q.ic.imatmul(m, w.T, name) for w,name in [(gate,'gate'),(-gate,'up')]]
    rec['dots'] = [int(x.item()) for x in ds]
    pair = [int(q.dot(m,w,13,name).item()) for w,name in [(gate,'gate'),(-gate,'up')]]
    def expected(x): return x == [1,0]
    rec['pair'] = pair
    check(m[0,0] == 2 and rec['dots'] == [4096,-4096] and expected(pair), 'signed projected keys')
    wrong = [int(q.shift(x,11).item()) for x in ds]; rec['wrong_pair'] = wrong
    check(not expected(wrong), 'wrong shift accepted'); check(wrong == [2,-2], 'wrong shift fixture')
    rec['endpoints'] = []
    for i, exp, events in [(-8188,-8188,0),(8188,8188,0),(-8189,-8188,1),(8189,8188,1)]:
        m,bad = q.expert_input(np.array([[i]], dtype=float)/256)
        rec['endpoints'].append([int(m.item()),int(bad.sum()),bad.size]); check(rec['endpoints'][-1] == [exp,events,1], 'endpoint clip')


def comparison(rec, args, score, q):
    baseline = args.stage == 'baseline'
    expected = load(W/'runs/candidate-1.json')['sets']
    t = score.table(); rec['sets'] = {}
    for s, n, flips in [('original',2426,26), ('heldout',199,2)]:
        rec['active_set'] = s
        r = score.capture(score.widened.compute if baseline else q.compute, args.view, s, t)
        r['first_failure'] = score.first_failure(r)
        for p in r['prompts']:
            p['ranges']['m_router_clip'] = dict(events=0, denominator=p['n_tokens']*2304)
        e = expected[s]
        if baseline:
            # transitions were computed against #256, not a numerical output of W.
            fields = {k:v for k,v in e.items() if k != 'transitions'}
            check(r == fields, 'baseline not reproduced')
        else:
            for k,v in e['hashes'].items():
                if k not in ('out_i','m_i'): check(r['hashes'][k] == v, 'fixed router drift: '+k)
            for k in ('mismatch_positions','reference_sha256','float_choice_sha256','weight_exponents','weight_range','router_input_range'):
                check(r[k] == e[k], 'fixed baseline drift: '+k)
            check(r['shifts'] == dict(router=10,gate=13,up=13,down=17) and r['Em']==8, 'candidate shifts')
        h = r['historical']; check(h['tokens']==n and h['flips']==flips, 'baseline not reproduced' if baseline else 'changed membership')
        selected = {p['id']:p for p in r['prompts'] if p['id'] in FOUR[s]}
        check(list(selected)==FOUR[s] and all(not p['flips'] for p in selected.values()), 'frozen four membership')
        check((r['first_failure'] is None) == r['passes'], 'decision mismatch')
        r['four_token_median_pass'] = {pid:p['gates']['token_median'] for pid,p in selected.items()}
        for p in r['prompts']:
            del p['gap_float'],p['gap_integer']  # do not publish raw score differences
        rec['sets'][s] = r
        if not baseline and args.stage != 'candidate-1':
            check(load(RUNS/'candidate-1.json')['sets'][s] == r, 'nondeterministic result')
    del rec['active_set']


def summary(rec):
    processes = [load(RUNS/f'candidate-{i}.json')['sets'] for i in range(1,6)]
    def spread(vals):
        return dict(n=len(vals),median=statistics.median(vals),sample_sd=statistics.stdev(vals),minimum=min(vals),maximum=max(vals))
    rec['sets'] = {}
    for s in FOUR:
        rs = [a[s] for a in processes]; h = rs[0]['historical']
        out = dict(passes=rs[0]['passes'],first_failure=rs[0]['first_failure'],four=rs[0]['four_token_median_pass'],prompts={})
        out['set_statistics'] = {k:spread([r['historical'][k] for r in rs]) for k in ('median','maximum','flips','tokens')}
        for j,p in enumerate(rs[0]['prompts']):
            out['prompts'][p['id']] = {k:spread([r['prompts'][j][k] for r in rs]) for k in ('rel_y','token_median','token_max','flips','worst_position')}
        rec['sets'][s] = out
    rec['overall_pass'] = all(r['passes'] for r in rec['sets'].values()); rec['four_pass'] = all(all(r['four'].values()) for r in rec['sets'].values())


def main():
    p = argparse.ArgumentParser(); p.add_argument('stage', choices=STAGES); p.add_argument('view',type=Path); p.add_argument('--base',type=Path); p.add_argument('--optional',type=Path); args=p.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(3_800_000_000,3_800_000_000))
    def timeout(*_): raise TimeoutError('stage elapsed budget')
    signal.signal(signal.SIGALRM,timeout); signal.alarm(540)
    RUNS.mkdir(exist_ok=True)
    with (RUNS/(args.stage+'.json')).open('x') as out:
        rec = dict(stage=args.stage,utc_start=now(),status='STOP')
        try:
            i=STAGES.index(args.stage)
            check(not i or load(RUNS/(STAGES[i-1]+'.json'))['status']=='PASS','previous gate')
            if args.stage=='inputs': inputs(rec,args)
            elif args.stage=='summary': summary(rec)
            else:
                sys.path.insert(0,str(W)); import score, q8
                check(score.np.__version__=='2.3.5','NumPy version'); score.np.seterr(over='raise',invalid='raise',divide='raise',under='ignore')
                if args.stage=='fixtures': fixtures(rec,q8,score.np)
                else: comparison(rec,args,score,q8)
            rec['status']='PASS'  # execution integrity, not the fidelity decision
        except Exception as err:
            rec['error_type']=type(err).__name__
            if hasattr(err,'code'): rec['http_status']=err.code
            if hasattr(err,'site'): rec['site']=err.site
            trace=err.__traceback__
            while trace.tb_next: trace=trace.tb_next
            if trace.tb_frame.f_code is check.__code__: rec['site']=str(err)
            raise
        finally:
            rec.update(utc_end=now(),peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
            json.dump(rec,out,indent=2,allow_nan=False); out.write('\n')


if __name__=='__main__': main()
