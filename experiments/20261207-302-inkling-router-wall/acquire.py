"""Fetch ONLY the non-expert layer-0 inputs by pinned HTTP 206 ranges; verify every byte.
Usage: acquire.py PRIVATE_DIR   (directory must not exist; never fetches mlp.experts.*)
Writes runs/acquisition.json once.
"""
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
TOKSIZE = 26178678
BUDGET = 100_000_000
ROW = 4608


def now(): return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')
def sha(b): return hashlib.sha256(b).hexdigest()
def load(p): return json.loads(Path(p).read_bytes())


def check(ok, msg):
    if not ok: raise ValueError(msg)


def main(d, rec):
    check(shutil.disk_usage('/').free >= 18*10**9, 'disk free < 18 GB')
    env = load(F/'ENV.json')['model']
    mf = {t['name']: t for t in load(F/'runs/manifest-tensors.json')['tensors']}
    pinned = {x['name']: x['sha256'] for x in load(W/'runs/inputs.json')['inputs']}
    experts = [(t['file_range'][0], t['file_range'][1]) for n, t in mf.items() if '.mlp.experts.' in n]

    def fetch(url, lo, hi, digest=None):
        n = hi-lo+1; size = TOTAL if url == SHARD else TOKSIZE
        check(url in (SHARD, BASE+'tokenizer.json') and 0 <= lo <= hi < size, 'registered url/range')
        check(url != SHARD or all(hi < a or lo >= b for a, b in experts), 'expert range refused')
        check(rec['bytes_requested']+n <= BUDGET, 'fetch budget'); rec['bytes_requested'] += n
        q = urllib.request.Request(url+f'?download=true&slice={lo}-{hi}', headers={'Range': f'bytes={lo}-{hi}', 'Accept-Encoding': 'identity'})
        with urllib.request.urlopen(q, timeout=60) as f:
            row = dict(url='tokenizer.json' if url != SHARD else 'model-00001-of-00001.safetensors', range_inclusive=[lo, hi], status=f.status, content_range=f.headers.get('Content-Range'))
            check(f.status == 206 and row['content_range'] == f'bytes {lo}-{hi}/{size}' and f.headers.get('Content-Encoding', 'identity') == 'identity', 'range response')
            b = f.read(n+1)
        check(len(b) == n, 'response length'); row['sha256'] = sha(b); rec['network'].append(row)
        if digest: check(row['sha256'] == digest, 'response hash')
        return b

    d.mkdir(exist_ok=False); t = d/'t'; t.mkdir()
    h8 = fetch(SHARD, 0, 7, pinned['hdr8.bin']); n = int.from_bytes(h8, 'little'); check(n == env['header_len'], 'header length')
    hj = fetch(SHARD, 8, 8+n-1, pinned['header.json']); check(sha(hj) == env['header_json_sha256'], 'header digest')
    header = json.loads(hj); (d/'header.json').write_bytes(hj)
    for name, r in mf.items():
        if '.mlp.experts.' in name or name.endswith('mlp_sconv.weight'): continue
        info = header[name]; lo, hi = [x+8+n for x in info['data_offsets']]
        check([lo, hi] == r['file_range'] and info['shape'] == r['shape'] and info['dtype'] == r['dtype'] and r['sha256'] == pinned[name+'.bin'], 'manifest '+name)
        b = fetch(SHARD, lo, hi-1, r['sha256']); (t/(name+'.bin')).write_bytes(b)
        rec['inputs'].append(dict(name=name, bytes=len(b), sha256=r['sha256']))
    emb = header['model.llm.embed.weight']; base = n+8+emb['data_offsets'][0]
    check(emb['dtype'] == 'BF16' and emb['shape'] == [201024, 2304], 'embedding layout')
    rows = load(F/'runs/embed_rows.json'); ids = rows['ids']; check(ids == sorted(set(ids)), 'ids')
    byid = {}; i = 0
    while i < len(ids):  # coalesce consecutive IDs into one range
        j = i
        while j+1 < len(ids) and ids[j+1] == ids[j]+1: j += 1
        b = fetch(SHARD, base+ids[i]*ROW, base+(ids[j]+1)*ROW-1)
        for k in range(i, j+1): byid[ids[k]] = b[(k-i)*ROW:(k-i+1)*ROW]
        i = j+1
    packed = b''.join(byid[x] for x in ids)
    check(sha(packed) == rows['sha256'] == pinned['embed_rows.bin'] and len(packed) == rows['bytes'], 'original embedding rows')
    (t/'embed_rows.bin').write_bytes(packed); (t/'embed_rows.json').write_text(json.dumps(rows))
    mh = load(R/'runs/heldout-inputs-b.json'); check(mh['status'] == 'PASS', 'heldout manifest')
    missing = mh['log'][0]['new_embedding_ids']
    for x, r in zip(missing, mh['log'][1:], strict=True):
        lo = base+x*ROW; check(r['range_inclusive'] == [lo, lo+ROW-1], 'heldout range')
        byid[x] = fetch(SHARD, lo, lo+ROW-1, r['sha256'])
    tok = fetch(BASE+'tokenizer.json', 0, TOKSIZE-1, env['tokenizer_json_sha256']); check(sha(tok) == pinned['tokenizer.json'], 'tokenizer')
    (d/'tokenizer.json').write_bytes(tok)
    from tokenizers import Tokenizer
    texts = json.loads((R/'PREREG.md').read_text().split('```json\n')[1].split('```')[0])
    tk = Tokenizer.from_file(str(d/'tokenizer.json')); held = []
    for k, (text, hist) in enumerate(zip(texts, mh['log'][0]['holdout'], strict=True), 1):
        tids = tk.encode(text, add_special_tokens=False).ids; pid = f'h{k:02}'
        check(hist == dict(id=pid, tokens=len(tids), text_sha256=sha(text.encode()), ids_sha256=sha(json.dumps(tids).encode())), 'heldout ids')
        held.append(dict(id=pid, token_ids=tids))
    need = sorted({x for p in held for x in p['token_ids']}); check(sorted(set(need)-set(ids)) == missing, 'new ids')
    hp = b''.join(byid[x] for x in need); hs = sha(hp)
    check(hs == load(W/'runs/inputs.json')['heldout_embedding_sha256'], 'heldout embedding digest')
    (d/'heldout-rows.bin').write_bytes(hp); (d/'heldout.json').write_text(json.dumps(dict(prompts=held, ids=need)))
    (d/'tokenizer.json').unlink()  # no longer needed
    rec.update(heldout_tokens=sum(len(p['token_ids']) for p in held), heldout_embedding_sha256=hs, original_embedding_sha256=rows['sha256'],
               expert_bytes_fetched=0, expert_ranges_refused_by_guard=len(experts))


if __name__ == '__main__':
    out = HERE/'runs/acquisition.json'; out.parent.mkdir(exist_ok=True); check(not out.exists(), 'already run')
    rec = dict(stage='acquisition', utc_start=now(), status='STOP', pinned=PIN, inputs=[], network=[], bytes_requested=0)
    try:
        main(Path(sys.argv[1]), rec); rec['status'] = 'PASS'
    except Exception as e:
        rec['error'] = type(e).__name__+': '+str(e).split('http')[0]; raise
    finally:
        rec['utc_end'] = now()
        with out.open('x') as f: json.dump(rec, f, indent=1)
