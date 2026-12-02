"""Validate the two frozen manifests; build a private, disposable input view."""
from pathlib import Path
import hashlib
import importlib.metadata
import json
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
P = HERE.parent / '20261202-254-inkling-router-repair'
sys.path.insert(0, str(P))
from inputs import BASE, FILE, OLD, check, load, now, sha, store


def prepare(d, cache256, cache230, rec):
    from tokenizers import Tokenizer  # generic JSON tokenizer; no model code
    check(importlib.metadata.version('tokenizers') == '0.22.1', 'tokenizer version')
    d.mkdir(exist_ok=False); t = d/'t'; t.mkdir(); h = d/'held-t'; h.mkdir()
    m = load(P/'runs/original-inputs-b.json'); mh = load(P/'runs/heldout-inputs-b.json')
    reqs = [json.loads(x) for x in (OLD/'runs/requests.jsonl').read_text().splitlines()]
    tensors = {r['name']: r for r in load(OLD/'runs/manifest-tensors.json')['tensors']}
    check(m['status'] == mh['status'] == 'PASS', 'source manifests')
    check(sum(r['bytes'] for r in m['log']) == 655588670 and sum(r['bytes'] for r in mh['log'][1:]) == 433152, 'byte totals')
    total = 19526019168

    def fetch(url, lo, hi, digest):
        n = hi-lo+1; size = total if url == BASE+FILE else 26178678
        check(url in (BASE+FILE, BASE+'tokenizer.json') and 0 <= lo <= hi < size and (n < size or url.endswith('/tokenizer.json')), 'registered range only')
        check(rec['bytes_requested']+n <= 660000000, 'fetch budget'); rec['bytes_requested'] += n
        row = dict(range_inclusive=[lo,hi],sha256=digest); rec['network'].append(row)
        q = urllib.request.Request(url+f'?download=true&slice={lo}-{hi}', headers={'Range':f'bytes={lo}-{hi}', 'Accept-Encoding':'identity'})
        with urllib.request.urlopen(q,timeout=45) as f:
            row.update(status=f.status,content_range=f.headers.get('Content-Range'))
            check(f.status == 206 and row['content_range'] == f'bytes {lo}-{hi}/{size}' and f.headers.get('Content-Encoding','identity')=='identity', 'range response')
            b = f.read(n+1); check(len(b)==n and sha(b)==digest, 'response hash or size'); return b

    def link_or_fetch(target, paths, row, fallback):
        for tag,path in paths:
            if not path.is_file(): continue
            with path.open('rb') as f: digest = hashlib.file_digest(f,'sha256').hexdigest()
            if digest == row['sha256'] and path.stat().st_size == row['bytes']:
                target.symlink_to(path.resolve()); rec['inputs'].append(dict(name=target.name,source=tag,sha256=digest)); return
            rec['mismatches'].append(dict(name=target.name,source=tag)); break
        b=fallback(); check(len(b)==row['bytes'] and sha(b)==row['sha256'],'reconstructed bytes')
        target.write_bytes(b); rec['inputs'].append(dict(name=target.name,source='ranges',sha256=sha(b)))

    def exact_row(r): return fetch(r['url'], *r['range_inclusive'],r['sha256'])
    entries = {r['cache_file']:r for r in m['log']}; shard = BASE+FILE
    check(set(entries)=={'hdr8.bin','header.json','embed_rows.bin','tokenizer.json'}|{name+'.bin' for name in tensors},'exact names')
    for key, alt in [('hdr8.bin','header8'),('header.json','header.json'),('tokenizer.json','tokenizer.json')]:
        r=entries[key]; check(r['url']==(BASE+key if key=='tokenizer.json' else shard),'pinned URL')
        link_or_fetch(d/key,[('254',cache256/alt),('228',cache230/key)],r,lambda:exact_row(r))
    header=load(d/'header.json'); n=int.from_bytes((d/'hdr8.bin').read_bytes(),'little'); check(n==entries['header.json']['bytes'],'header length')
    for name,r0 in tensors.items():
        key=name+'.bin'; r=entries[key]; info=header[name]; lo,hi=[x+8+n for x in info['data_offsets']]
        check(r['url']==shard and [lo,hi-1]==r['range_inclusive'] and [lo,hi]==r0['file_range'] and r['shape']==info['shape']==r0['shape'] and r['dtype']==info['dtype']==r0['dtype'] and hi-lo==r['bytes']==r0['bytes'] and r['sha256']==r0['sha256'],'tensor '+name)
        link_or_fetch(t/key,[('254',cache256/'t'/key),('228',cache230/'t'/key)],r,lambda:exact_row(r)); (h/key).symlink_to((t/key).resolve())
    rows=load(OLD/'runs/embed_rows.json'); ids=rows['ids']; w=4608; emb=header['model.llm.embed.weight']; base=n+8+emb['data_offsets'][0]
    check(emb['dtype']=='BF16' and emb['shape']==[201024,2304] and ids==sorted(set(ids)) and len(ids)*w==rows['bytes'] and base==entries['embed_rows.bin']['base'],'embedding layout')
    def orig_rows():
        # Original retrieval coalesced adjacent IDs; only accept ranges tiled by required IDs.
        needed={base+i*w:i for i in ids}; byid={}
        for rr in reqs:
            if rr['url']!=shard or rr['status']!=206 or not rr['range']: continue
            lo,hi=rr['range']; starts=list(range(lo,hi+1,w)) if lo in needed else []
            if starts and hi+1==starts[-1]+w and all(x in needed for x in starts):
                b=fetch(shard,lo,hi,rr['sha256']); byid.update({needed[x]:b[x-lo:x-lo+w] for x in starts})
        return b''.join(byid[i] for i in ids)
    r=entries['embed_rows.bin']; check(rows['sha256']==r['sha256'] and rows['bytes']==r['bytes'],'embedding manifest')
    link_or_fetch(t/'embed_rows.bin',[('254',cache256/'t/embed_rows.bin'),('228',cache230/'t/embed_rows.bin')],r,orig_rows); store(t/'embed_rows.json',rows)
    (d/'original-prompts.json').symlink_to(OLD/'prompts-inkling.json')
    texts=json.loads((P/'PREREG.md').read_text().split('```json\n')[1].split('```')[0]); tk=Tokenizer.from_file(str(d/'tokenizer.json'))
    held=[]
    for i,(text,hist) in enumerate(zip(texts,mh['log'][0]['holdout'],strict=True),1):
        token_ids=tk.encode(text,add_special_tokens=False).ids; pid=f'h{i:02}'
        check(hist==dict(id=pid,tokens=len(token_ids),text_sha256=sha(text.encode()),ids_sha256=sha(json.dumps(token_ids).encode())),'heldout order/IDs')
        held.append(dict(id=pid,token_ids=token_ids))
    store(d/'heldout.json',dict(prompts=held)); needed=sorted({i for p in held for i in p['token_ids']}); missing=sorted(set(needed)-set(ids)); index=mh['log'][0]['new_embedding_ids']; check(index==missing,'new IDs')
    ob=(t/'embed_rows.bin').read_bytes(); byid={i:ob[j*w:(j+1)*w] for j,i in enumerate(ids)}
    for i,r in zip(missing,mh['log'][1:],strict=True):
        lo=base+i*w; hi=lo+w-1; check(0<=i<emb['shape'][0] and r['range_inclusive']==[lo,hi] and r['status']==206 and r['content_range']==f'bytes {lo}-{hi}/{total}' and r['url']==shard and r['dtype']=='BF16' and r['shape']==[1,2304],'heldout range')
        byid[i]=exact_row(r)
    packed=b''.join(byid[i] for i in needed); (h/'embed_rows.bin').write_bytes(packed); store(h/'embed_rows.json',dict(ids=needed,n=len(needed),sha256=sha(packed)))
    rec.update(registered_bytes=656021822,heldout_tokens=sum(len(p['token_ids']) for p in held),heldout_embedding_sha256=sha(packed))


if __name__=='__main__':
    out=HERE/'runs/inputs-b.json'; out.parent.mkdir(exist_ok=True); check(not out.exists(),'already run'); rec=dict(utc_start=now(),status='STOP',inputs=[],network=[],mismatches=[],bytes_requested=0)
    try:
        prepare(*(Path(s) for s in sys.argv[1:]),rec); rec['status']='PASS'
    except Exception as e:
        rec['error']=type(e).__name__+': '+str(e).split('http')[0]; raise
    finally:
        rec['utc_end']=now(); store(out,rec)
