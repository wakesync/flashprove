"""Validate the frozen data (cache, new directory); fetch only registered missing bytes."""
import datetime as dt
import hashlib
import json
from pathlib import Path
import sys
import urllib.error
import urllib.request

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / '20261121-228-inkling-layer0-fidelity'
PIN = 'ed40e7da625f594fc9c4990f5f66be24873c22d7'
BASE = 'https://huggingface.co/thinkingmachines/Inkling-2-Mini/resolve/' + PIN + '/'
FILE = 'model-00001-of-00001.safetensors'

def now(): return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')
def sha(b): return hashlib.sha256(b).hexdigest()
def load(p): return json.loads(p.read_bytes())
def store(p, obj):
    with p.open('x') as out: json.dump(obj,out,indent=1,allow_nan=False)

def check(ok, msg):
    if not ok: raise ValueError(msg)

class Inputs:
    def __init__(self, data, receipt):
        self.data, self.receipt = data, receipt
        self.total = 0
        self.logs = []

    def get(self, url, lo, hi, shape, dtype):
        size = hi-lo
        check(0 < size and self.total+size < 4_000_000_000, 'byte budget')
        row = dict(url=url,range_inclusive=[lo,hi-1],utc_start=now(),shape=shape,dtype=dtype)
        self.logs.append(row)
        req=urllib.request.Request(url+'?download=true&slice='+str(lo)+'-'+str(hi-1), headers={'Range':f'bytes={lo}-{hi-1}','Accept-Encoding':'identity'})
        try:
            with urllib.request.urlopen(req,timeout=60) as f:
                row.update(status=f.status,content_range=f.headers.get('Content-Range'))
                check(f.status==206 and (row['content_range'] or '').startswith(f'bytes {lo}-{hi-1}/') and f.headers.get('Content-Encoding','identity')=='identity','invalid range response')
                b=f.read(size+1)
                check(len(b)==size,'invalid response length')
        except urllib.error.HTTPError as e:
            row['status']=e.code
            raise
        finally: row['utc_end']=now()
        self.total+=size
        row.update(bytes=size,sha256=sha(b))
        return b

    def cached(self, src, dst, digest, url, lo, hi, shape, dtype):
        start=now()
        b=src.read_bytes() if src.is_file() else b''
        if sha(b)!=digest or len(b)!=hi-lo:
            self.logs.append(dict(cache_file=src.name,cache_match=False,utc_start=start))
            b=self.get(url,lo,hi,shape,dtype)
        else:
            self.total+=len(b)
            self.logs.append(dict(cache_file=src.name,url=url,range_inclusive=[lo,hi-1],utc_start=start,utc_end=now(),bytes=len(b),sha256=digest,shape=shape,dtype=dtype))
        check(sha(b)==digest and self.total<4_000_000_000,'digest or byte budget')
        with dst.open('xb') as f: f.write(b)
        return b

    def original(self, cache):
        env=load(OLD/'ENV.json')['model']; rows=load(OLD/'runs/embed_rows.json'); mf=load(OLD/'runs/manifest-tensors.json')
        hist=[json.loads(line) for line in (OLD/'runs/requests.jsonl').read_text().splitlines()]
        d=self.data; t=d/'t'; t.mkdir(parents=True,exist_ok=False)
        raw=self.cached(cache/'hdr8.bin',d/'header8',hist[1]['sha256'],BASE+FILE,0,8,[8],'U8')
        n=int.from_bytes(raw,'little'); check(n==env['header_len'],'header length')
        header=self.cached(cache/'header.json',d/'header.json',env['header_json_sha256'],BASE+FILE,8,8+n,[n],'JSON'); h=json.loads(header)
        for r in mf['tensors']:
            name=r['name']; info=h[name]; lo,hi=[x+8+n for x in info['data_offsets']]
            check([lo,hi]==r['file_range'] and hi-lo==r['bytes'] and (info['shape'],info['dtype'])==(r['shape'],r['dtype']),'header '+name)
            self.cached(cache/'t'/(name+'.bin'),t/(name+'.bin'),r['sha256'],BASE+FILE,lo,hi,r['shape'],r['dtype'])
        info=h['model.llm.embed.weight']
        check(info['dtype']=='BF16' and info['shape']==[201024,2304],'embedding layout')
        base=info['data_offsets'][0]+8+n
        ids=rows['ids']; w=4608
        first_request=hist[41]  # 228 requests.jsonl, line 42: first embedding range
        check(first_request['url']==BASE+FILE and base+w==first_request['range'][0]==1144416,'embedding row 1 offset')
        check(ids==sorted(set(ids)) and len(ids)*w==rows['bytes'] and max(ids)<info['shape'][0],'embedding manifest')
        b=(cache/'t/embed_rows.bin').read_bytes() if (cache/'t/embed_rows.bin').is_file() else b''
        reuse=sha(b)==rows['sha256'] and len(b)==rows['bytes']; self.logs.append(dict(cache_file='embed_rows.bin',cache_match=reuse,sha256=rows['sha256'],bytes=rows['bytes'],dtype='BF16',shape=[len(ids),2304],url=BASE+FILE,original_requests='228 runs/requests.jsonl',utc_start=now(),range_rule='for sorted ids in 228 runs/embed_rows.json: [base+4608*id,base+4608*(id+1))',base=base))
        if reuse: self.total+=len(b)
        else: b=b''.join(self.get(BASE+FILE,base+i*w,base+(i+1)*w,[1,2304],'BF16') for i in ids)
        check(sha(b)==rows['sha256'],'embedding rows'); (t/'embed_rows.bin').write_bytes(b); store(t/'embed_rows.json',rows)
        tok=next(r for r in hist if r['url']==BASE+'tokenizer.json'); self.cached(cache/'tokenizer.json',d/'tokenizer.json',env['tokenizer_json_sha256'],BASE+'tokenizer.json',0,tok['bytes'],[tok['bytes']],'JSON')
        store(d/'layout.json',dict(base=base,vocab=info['shape'][0],total=self.total))

    def heldout(self):
        from tokenizers import Tokenizer
        d=self.data; layout=load(d/'layout.json'); self.total=layout['total']; base=layout['base']; w=4608
        texts=json.loads((HERE/'PREREG.md').read_text().split('```json\n')[1].split('```')[0]); oldtexts=[p['text'] for p in load(HERE.parent/'20261109-8-qwen-real-weights/prompts.json')['prompts']]; check(len(set(texts+oldtexts))==len(texts)+len(oldtexts),'text overlap')
        tk=Tokenizer.from_file(str(d/'tokenizer.json')); ps=[dict(id=f'h{i:02}',token_ids=tk.encode(x,add_special_tokens=False).ids,text_sha256=sha(x.encode())) for i,x in enumerate(texts,1)]
        store(d/'heldout.json',dict(prompts=ps)); t=d/'t'; ids=load(t/'embed_rows.json')['ids']; b=(t/'embed_rows.bin').read_bytes(); byid={i:b[j*w:(j+1)*w] for j,i in enumerate(ids)}
        required=sorted({i for p in ps for i in p['token_ids']}); missing=sorted(set(required)-set(ids)); self.logs.append(dict(new_embedding_ids=missing,holdout=[dict(id=p['id'],tokens=len(p['token_ids']),text_sha256=p['text_sha256'],ids_sha256=sha(json.dumps(p['token_ids']).encode())) for p in ps]))
        for i in missing:
            check(0<=i<layout['vocab'],'invalid id'); byid[i]=self.get(BASE+FILE,base+i*w,base+(i+1)*w,[1,2304],'BF16')
        h=d/'held-t'; h.mkdir();
        for f in t.glob('model.*.bin'): (h/f.name).symlink_to(f.resolve())
        packed=b''.join(byid[i] for i in required); (h/'embed_rows.bin').write_bytes(packed); store(h/'embed_rows.json',dict(ids=required,n=len(required),sha256=sha(packed)))

if __name__=='__main__':
    mode,cache,data,receipt=sys.argv[1:]; start=now(); obj=Inputs(Path(data),Path(receipt)); status='STOP'
    try:
        if mode=='original': obj.original(Path(cache))
        elif mode=='heldout': obj.heldout()
        else: raise ValueError(mode)
        status='PASS'
    finally: store(Path(receipt),dict(utc_start=start,utc_end=now(),status=status,total_bytes=obj.total,log=obj.logs))
