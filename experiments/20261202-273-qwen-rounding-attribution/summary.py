"""Summarize five existing receipts, without touching the model or any run file."""
import hashlib
import json
from pathlib import Path
import statistics
import sys
from prepare import save, utc


def flatten(value, prefix=''):
    if isinstance(value,dict):
        for k,v in value.items():
            yield from flatten(v, (prefix+'.'+k).lstrip('.'))
    elif type(value) is int:
        yield prefix,value


def main(folder):
    result = dict(utc_start=utc())
    docs = [json.loads((folder/f'run-{i}.json').read_text()) for i in range(1,6)]
    hashes = []
    counts = []
    for doc in docs:
        obj = {k:v for k,v in doc.items() if k not in ('utc_start','substantive_sha256')}
        hashes.append(hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(',',':')).encode()).hexdigest())
        if hashes[-1]!=doc['substantive_sha256'] or hashes[-1]!=hashes[0]:
            result.update(status='STOP', reason='substantive records disagree',run=len(hashes))
            save(folder/'summary.json',result)
            raise ValueError('determinism')
        tab=doc['table']
        counts.append(dict(flatten({key:tab[key] for key in ('all','seven','satisfying_sites')})))
    result.update(verdict=docs[0]['fixture_outcome'], n=len(counts),substantive_sha256=hashes,
                  counts={k:dict(median=statistics.median(v),sample_sd=statistics.stdev(v),min=min(v),max=max(v))
                          for k in counts[0] for v in [[c[k] for c in counts]]})
    save(folder/'summary.json', result)
    print(result['verdict'],result['counts']['satisfying_sites'])


if __name__=='__main__':
    main(Path(sys.argv[1]))
