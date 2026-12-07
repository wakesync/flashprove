"""Summarize existing immutable receipts. Does not read model data or recompute a path."""
from statistics import median, stdev
from common import PROMPTS, RUNS, check, filehash, load, receipt


def summarize(rec):
    paths=[RUNS/f'path-{i}.json' for i in range(1,6)]
    runs=[load(p) for p in paths]; check(all(r['status']=='PASS' for r in runs),'incomplete runs')
    rec.update(path_receipt_sha256=[filehash(p) for p in paths],prompts={})
    for group in PROMPTS.values():
        for pid,n in group.items():
            rows=[r['prompts'][pid] for r in runs]; check(all(row==rows[0] and row['tokens']==n for row in rows),'nonidentical results')
            stats={}
            for i,key in enumerate(['a1','a2','a3','a4','a5','median_a2_plus_a4','token_error_median','token_error_max','zero_error']):
                values=[row['median_shares'][i] if i<5 else row[key] for row in rows]
                stats[key]=dict(median=median(values),sd=stdev(values),min=min(values),max=max(values))
            rec['prompts'][pid]=dict(tokens=n,stats=stats)
    misses=[pid for pid,p in rec['prompts'].items() if p['stats']['a5']['min']<.5]
    rec['verdict']='DOES NOT HOLD' if misses else 'HOLDS'; rec['first_miss']=next(iter(misses),None)
    rec['other_common_stages']=[j for j in range(1,5) if all(p['stats'][f'a{j}']['min']>=.5 for p in rec['prompts'].values())]


if __name__=='__main__': receipt('summary',summarize)
