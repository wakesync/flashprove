"""Read-only base, optional packed held-out cache, otherwise only 94 exact ranges."""
import importlib.metadata
import json
import os
import shutil
import sys
import urllib.request
from pathlib import Path
from common import F, R, W, check, digest, dump, filehash, load, receipt


def inputs(rec, d, base, optional=None):
    from tokenizers import Tokenizer
    check(importlib.metadata.version('tokenizers') == '0.22.1', 'generic tokenizer version')
    d.mkdir(mode=0o700, exist_ok=False)
    t, h = d/'t', d/'held-t'
    t.mkdir(); h.mkdir()
    model = load(F/'ENV.json')['model']
    uri = 'https://huggingface.co/' + model['repo'] + '/resolve/' + model['revision'] + '/'
    shard = uri + model['file']
    hist = [json.loads(s) for s in (F/'runs/requests.jsonl').read_text().splitlines()]
    orig = load(R/'runs/original-inputs-b.json'); held = load(R/'runs/heldout-inputs-b.json')
    check(orig['status'] == held['status'] == 'PASS', 'source input receipts')
    rows = load(F/'runs/embed_rows.json'); mf = load(F/'runs/manifest-tensors.json')['tensors']
    entries = {x['cache_file']: x for x in orig['log']}
    check(len(mf)==28 and len(entries)==32 and sum(e['bytes'] for e in entries.values())==655588670,'base manifest totals')
    rec.update(base={}, network=[], requested_bytes=0)

    def verified(name, src, dst):
        e = entries[name]; rec['active_input'] = name
        check(src.is_file() and src.stat().st_size==e['bytes'], 'missing or wrong size')
        actual = filehash(src)
        check(actual==e['sha256'], 'base digest mismatch')
        dst.symlink_to(src.resolve()); rec['base'][name] = actual

    for name in ('hdr8.bin','header.json','tokenizer.json'):
        e=entries[name]; target=uri+'tokenizer.json' if name=='tokenizer.json' else shard
        check(e['url']==target and any(a['url']==target and a['sha256']==e['sha256'] and a['bytes']==e['bytes'] and (a['range']==e['range_inclusive'] or (name=='tokenizer.json' and a['range'] is None)) for a in hist),'pinned header/tokenizer')
        verified(name,base/name,d/name)
    header=load(d/'header.json'); n=int.from_bytes((d/'hdr8.bin').read_bytes(),'little')
    check(n==model['header_len']==entries['header.json']['bytes'] and entries['header.json']['sha256']==model['header_json_sha256'] and entries['tokenizer.json']['sha256']==model['tokenizer_json_sha256'],'source ENV')
    for row in mf:
        name=row['name']; key=name+'.bin'; e=entries[key]; info=header[name]
        lo,hi=[x+8+n for x in info['data_offsets']]
        check([lo,hi]==row['file_range'] and [lo,hi-1]==e['range_inclusive'] and e['url']==shard and info['dtype']==row['dtype']==e['dtype'] and info['shape']==row['shape']==e['shape'] and hi-lo==row['bytes']==e['bytes'] and e['sha256']==row['sha256'],'tensor layout')
        verified(key,base/'t'/key,t/key); (h/key).symlink_to((t/key).resolve())
    ids=rows['ids']; w=4608; emb=header['model.llm.embed.weight']; offset=n+8+emb['data_offsets'][0]; e=entries['embed_rows.bin']
    check(offset==e['base'] and emb['dtype']=='BF16' and emb['shape']==[201024,2304] and ids==sorted(set(ids)) and len(ids)*w==rows['bytes']==e['bytes'] and e['sha256']==rows['sha256'] and e['url']==shard,'original embedding layout')
    ranges=[r['range'] for r in hist if r['url']==shard and r['status']==206 and r['range']]
    check(all(any(lo<=offset+i*w and offset+(i+1)*w-1<=hi for lo,hi in ranges) for i in ids),'original row range coverage')
    verified('embed_rows.bin',base/'t/embed_rows.bin',t/'embed_rows.bin'); (t/'embed_rows.json').symlink_to(F/'runs/embed_rows.json')
    (d/'original-prompts.json').symlink_to(F/'prompts-inkling.json')
    spans=held['log'][0]; texts=json.loads((R/'PREREG.md').read_text().split('```json\n')[1].split('```')[0]); tk=Tokenizer.from_file(str(d/'tokenizer.json'))
    prompts=[]
    for j,(s,ex) in enumerate(zip(texts,spans['holdout'],strict=True),1):
        seq=tk.encode(s,add_special_tokens=False).ids; pid=f'h{j:02}'
        check(ex==dict(id=pid,tokens=len(seq),text_sha256=digest(s.encode()),ids_sha256=digest(json.dumps(seq).encode())),'heldout IDs')
        prompts.append(dict(id=pid,token_ids=seq))
    dump(d/'heldout.json',dict(prompts=prompts))
    need=sorted({i for p in prompts for i in p['token_ids']}); missing=sorted(set(need)-set(ids)); extra=held['log'][1:]
    check(missing==spans['new_embedding_ids'] and len(missing)==len(extra)==94 and sum(r['bytes'] for r in extra)==433152,'supplemental manifest')
    packed_digest=load(W/'runs/inputs-b.json')['heldout_embedding_sha256']
    if optional is not None:
        check(optional.is_file() and optional.stat().st_size==len(need)*w and filehash(optional)==packed_digest,'supplemental cache digest')
        (h/'embed_rows.bin').symlink_to(optional.resolve())
    else:
        raw=(t/'embed_rows.bin').read_bytes(); byid={i:raw[j*w:(j+1)*w] for j,i in enumerate(ids)}
        for i,r in zip(missing,extra,strict=True):
            lo=offset+i*w; hi=lo+w-1; cr=f'bytes {lo}-{hi}/19526019168'
            check(r['url']==shard and r['range_inclusive']==[lo,hi] and r['bytes']==w and r['shape']==[1,2304] and r['dtype']=='BF16' and r['status']==206 and r['content_range']==cr,'supplemental range manifest')
            free=shutil.disk_usage(d).free//(1024**2)
            check(free>=10000 and rec['requested_bytes']+w<=433152,'fetch budget')
            # Optional admission log belongs to the calling lane, not the experiment.
            if os.environ.get('DISK_AUDIT'):
                import subprocess
                subprocess.run([sys.executable,os.environ['DISK_AUDIT'],f'before supplemental range {i}'],check=True,stdout=subprocess.DEVNULL)
            entry={'id':i,'range_inclusive':[lo,hi]}; rec['network'].append(entry); rec['requested_bytes']+=w
            q=urllib.request.Request(shard+f'?download=true&slice={lo}-{hi}', headers={'Range':f'bytes={lo}-{hi}','Accept-Encoding':'identity'})
            with urllib.request.urlopen(q,timeout=45) as f:
                entry['status']=f.status; entry['content_range']=f.headers.get('Content-Range')
                check(f.status==206 and entry['content_range']==cr and f.headers.get('Content-Encoding','identity')=='identity','range response')
                b=f.read(w+1)
            entry['sha256']=digest(b); check(len(b)==w and entry['sha256']==r['sha256'],'supplemental row digest')
            byid[i]=b
        packed=b''.join(byid[i] for i in need); check(digest(packed)==packed_digest,'packed heldout digest')
        (h/'embed_rows.bin').write_bytes(packed)
    dump(h/'embed_rows.json',dict(n=len(need),ids=need,sha256=packed_digest))
    del rec['active_input']; rec.update(base_bytes=655588670,supplemental_bytes=433152,logical_bytes=656021822,heldout_sha256=packed_digest)


if __name__=='__main__':
    receipt('inputs',inputs,*map(Path,sys.argv[1:]))
