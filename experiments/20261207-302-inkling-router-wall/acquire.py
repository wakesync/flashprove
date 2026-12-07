"""Fetch only the non-expert layer-0 inputs as exact pinned HTTP 206 ranges into a private cache.

Usage: acquire.py CACHE_DIR RECEIPT_JSON
Every tensor digest comes from F runs/manifest-tensors.json; original embedding rows are fetched one
row per request and must pack to F runs/embed_rows.json; held-out rows must match R
runs/heldout-inputs-b.json row by row and W runs/inputs.json packed. Expert tensors are refused.
"""
from concurrent.futures import ThreadPoolExecutor
import datetime as dt
import hashlib
import json
from pathlib import Path
import shutil
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
F = EXP/'20261121-228-inkling-layer0-fidelity'
R = EXP/'20261202-254-inkling-router-repair'
W = EXP/'20261202-262-inkling-router-input'
PIN = 'ed40e7da625f594fc9c4990f5f66be24873c22d7'
BASE = 'https://huggingface.co/thinkingmachines/Inkling-2-Mini/resolve/'+PIN+'/'
SHARD = BASE+'model-00001-of-00001.safetensors'
TOTAL = 19526019168
TOK_SIZE = 26178678
ROW = 4608
BUDGET = 100_000_000  # attempt 1 used 80 MB and stopped: tokenizer 26.2 MB + attention 53.7 MB exceed it


def now(): return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')
def sha(b): return hashlib.sha256(b).hexdigest()
def load(p): return json.loads(Path(p).read_bytes())


def check(ok, msg):
    if not ok: raise ValueError(msg)


class Fetcher:
    def __init__(self):
        self.log = []; self.total = 0

    def get(self, url, lo, hi, digest, label):
        n = hi-lo+1; size = TOTAL if url == SHARD else TOK_SIZE
        check(url in (SHARD, BASE+'tokenizer.json') and 0 <= lo <= hi < size, 'registered url/range')
        check('experts' not in label, 'expert tensor refused')
        check(self.total+n <= BUDGET, 'byte budget'); self.total += n
        q = urllib.request.Request(url+f'?download=true&slice={lo}-{hi}', headers={'Range': f'bytes={lo}-{hi}', 'Accept-Encoding': 'identity'})
        with urllib.request.urlopen(q, timeout=60) as f:
            cr = f.headers.get('Content-Range'); st = f.status; enc = f.headers.get('Content-Encoding', 'identity')
            b = f.read(n+1)
        check(st == 206 and cr == f'bytes {lo}-{hi}/{size}' and enc == 'identity', 'range response '+label)
        check(len(b) == n, 'length '+label)
        if digest is not None: check(sha(b) == digest, 'digest '+label)
        self.log.append(dict(label=label, url=url.rsplit('/', 1)[1], range_inclusive=[lo, hi], status=st, content_range=cr, bytes=n, sha256=sha(b)))
        return b


def acquire(d, rec):
    check(shutil.disk_usage('/').free >= 18*10**9, 'free space below 18 GB')
    d.mkdir(mode=0o700, exist_ok=False); t = d/'t'; t.mkdir(); h = d/'held-t'; h.mkdir()
    env = load(F/'ENV.json')['model']; winputs = {r['name']: r['sha256'] for r in load(W/'runs/inputs.json')['inputs']}
    fx = Fetcher()
    raw = fx.get(SHARD, 0, 7, winputs['hdr8.bin'], 'hdr8'); n = int.from_bytes(raw, 'little'); check(n == env['header_len'], 'header length')
    hb = fx.get(SHARD, 8, 8+n-1, env['header_json_sha256'], 'header.json'); check(sha(hb) == winputs['header.json'], 'header vs W')
    header = json.loads(hb)
    tok = fx.get(BASE+'tokenizer.json', 0, TOK_SIZE-1, env['tokenizer_json_sha256'], 'tokenizer.json')
    (d/'tokenizer.json').write_bytes(tok)
    tensors = [r for r in load(F/'runs/manifest-tensors.json')['tensors'] if '.mlp.experts.' not in r['name']]
    check(len(tensors) == 20, 'non-expert tensor count')
    for r in tensors:
        name = r['name']; info = header[name]; lo, hi = [x+8+n for x in info['data_offsets']]
        check([lo, hi] == r['file_range'] and hi-lo == r['bytes'] and info['shape'] == r['shape'] and info['dtype'] == r['dtype'], 'layout '+name)
        check(winputs[name+'.bin'] == r['sha256'], 'W digest '+name)
        b = fx.get(SHARD, lo, hi-1, r['sha256'], name); (t/(name+'.bin')).write_bytes(b); (h/(name+'.bin')).symlink_to((t/(name+'.bin')).resolve())
    emb = header['model.llm.embed.weight']; base = emb['data_offsets'][0]+8+n
    check(emb['dtype'] == 'BF16' and emb['shape'] == [201024, 2304], 'embedding layout')
    rows = load(F/'runs/embed_rows.json'); ids = rows['ids']; check(ids == sorted(set(ids)), 'ids')

    def row(i): return fx.get(SHARD, base+i*ROW, base+(i+1)*ROW-1, None, f'embed_row_{i}')
    with ThreadPoolExecutor(6) as ex: got = list(ex.map(row, ids))
    packed = b''.join(got); check(sha(packed) == rows['sha256'] == winputs['embed_rows.bin'] and len(packed) == rows['bytes'], 'original packed rows')
    (t/'embed_rows.bin').write_bytes(packed); (t/'embed_rows.json').write_text(json.dumps(dict(ids=ids, n=len(ids), bytes=len(packed), sha256=rows['sha256'])))
    shutil.copyfile(F/'prompts-inkling.json', d/'original-prompts.json')
    # Held-out: tokenize R's frozen texts, check ids against R's manifest, fetch the 94 missing rows.
    from tokenizers import Tokenizer
    mh = load(R/'runs/heldout-inputs-b.json'); texts = json.loads((R/'PREREG.md').read_text().split('```json\n')[1].split('```')[0])
    tk = Tokenizer.from_file(str(d/'tokenizer.json')); held = []
    for i, (text, hist) in enumerate(zip(texts, mh['log'][0]['holdout'], strict=True), 1):
        tids = tk.encode(text, add_special_tokens=False).ids; pid = f'h{i:02}'
        check(hist == dict(id=pid, tokens=len(tids), text_sha256=sha(text.encode()), ids_sha256=sha(json.dumps(tids).encode())), 'heldout ids '+pid)
        held.append(dict(id=pid, token_ids=tids))
    (d/'heldout.json').write_text(json.dumps(dict(prompts=held)))
    needed = sorted({i for p in held for i in p['token_ids']}); missing = sorted(set(needed)-set(ids)); check(missing == mh['log'][0]['new_embedding_ids'], 'new ids')
    regs = mh['log'][1:]; check(len(regs) == len(missing) == 94, 'heldout row count')
    for i, r in zip(missing, regs): check(r['range_inclusive'] == [base+i*ROW, base+(i+1)*ROW-1], 'heldout range')

    def hrow(pair):
        i, r = pair; return fx.get(SHARD, *r['range_inclusive'], r['sha256'], f'heldout_row_{i}')
    with ThreadPoolExecutor(6) as ex: hgot = list(ex.map(hrow, zip(missing, regs)))
    byid = {i: packed[j*ROW:(j+1)*ROW] for j, i in enumerate(ids)}; byid.update(dict(zip(missing, hgot)))
    hp = b''.join(byid[i] for i in needed); check(sha(hp) == load(W/'runs/inputs.json')['heldout_embedding_sha256'], 'heldout packed rows')
    (h/'embed_rows.bin').write_bytes(hp); (h/'embed_rows.json').write_text(json.dumps(dict(ids=needed, n=len(needed), sha256=sha(hp))))
    fx.log.sort(key=lambda x: x['range_inclusive'][0] + (0 if x['url'].endswith('.safetensors') else 10**12))
    rec.update(requests=fx.log, n_requests=len(fx.log), bytes_requested=fx.total, expert_bytes_requested=0,
               tensors=[r['name'] for r in tensors], original_rows=len(ids), heldout_new_rows=len(missing),
               heldout_tokens=sum(len(p['token_ids']) for p in held), heldout_embedding_sha256=sha(hp), original_embedding_sha256=sha(packed))


if __name__ == '__main__':
    d, out = Path(sys.argv[1]), Path(sys.argv[2]); check(not out.exists(), 'receipt exists')
    rec = dict(utc_start=now(), status='STOP', pinned_revision=PIN)
    try:
        acquire(d, rec); rec['status'] = 'PASS'
    except Exception as e:
        rec['error'] = type(e).__name__+': '+str(e).split('http')[0]; raise
    finally:
        rec['utc_end'] = now(); rec['free_bytes_root_after'] = shutil.disk_usage('/').free
        with out.open('x') as f: json.dump(rec, f, indent=1)
