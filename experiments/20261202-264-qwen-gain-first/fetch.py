"""Fetch only the 13 registered byte ranges. No remote code, retries or shard headers."""
import datetime as dt
import hashlib
import json
from pathlib import Path
import shutil
import sys
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
EXPS = HERE.parent
MAN = EXPS / '20261129-240-qwen-packed-trace-ref/runs/inputs.json'
STREAM = EXPS / '20261109-8-qwen-real-weights/runs/stream-stock.json'
REV = '37561816e66b5b9153b1b64c10968c18c1e6f4a0'
REPO = 'Qwen/Qwen3.8-27B'
TOTAL = 168888768


def plan():
    m, stock = [json.loads(p.read_text()) for p in (MAN, STREAM)]
    if (m['repo'], m['rev']) != (REPO, REV) or (stock['repo'], stock['rev']) != (REPO, REV):
        raise ValueError('manifest revision')
    one, three = [f'model-{i:05d}-of-00018.safetensors' for i in (1, 3)]
    shard = stock['shards'][one]
    ranges = []
    for name, spec in m['tensors'].items():
        t = shard['tensors'][name]
        if (t['dtype'], t['shape'], t['sha256']) != ('BF16', spec['shape'], spec['sha256']):
            raise ValueError('tensor manifest mismatch')
        start = 8 + shard['header_len']
        ranges.append((name + '.bin', one, start+t['begin'], start+t['end']-1, shard['file_bytes'], t['sha256']))
    shard = stock['shards'][three]
    e = shard['tensors']['model.language_model.embed_tokens.weight']
    for tok in (760, 6511, 314, 14898):
        lo = 8 + shard['header_len'] + e['begin'] + tok*10240
        hi = lo + 10239
        spec = m['embedding_rows'][str(tok)]
        if spec['range'] != f'bytes={lo}-{hi}':
            raise ValueError('embedding offset')
        ranges.append((f'embed_row_{tok}.bin', three, lo, hi, shard['file_bytes'], spec['sha256']))
    if len(ranges) != 13 or sum(hi-lo+1 for _, _, lo, hi, _, _ in ranges) != TOTAL:
        raise ValueError('payload scope')
    return ranges


def fetch(cache, receipt):
    if cache.resolve().is_relative_to(EXPS.parent) or receipt.exists():
        raise ValueError('use a fresh external cache and receipt')
    cache.mkdir(mode=0o700, exist_ok=False)
    record = dict(utc_start=dt.datetime.now(dt.timezone.utc).isoformat(), payload_bytes_read=0, verified=[])
    try:
        for name, shard, lo, hi, size, expected in plan():
            record['at'] = name
            url = f'https://huggingface.co/{REPO}/resolve/{REV}/{shard}?range={lo}-{hi}'
            req = Request(url, headers={'Range': f'bytes={lo}-{hi}', 'Accept-Encoding': 'identity'})
            digest = hashlib.sha256()
            with urlopen(req, timeout=90) as r:
                cr = r.headers.get('Content-Range')
                if r.status != 206 or cr != f'bytes {lo}-{hi}/{size}' or r.headers.get('Content-Encoding', 'identity') != 'identity':
                    raise ValueError('incorrect HTTP range response')
                remaining = hi-lo+1
                if r.headers.get('Content-Length') and int(r.headers['Content-Length']) != remaining:
                    raise ValueError('wrong content length')
                with (cache/name).open('xb') as f:
                    while remaining:
                        data = r.read(min(remaining, 1 << 20))
                        if not data:
                            raise ValueError('short body')
                        digest.update(data)
                        f.write(data)
                        remaining -= len(data)
                        record['payload_bytes_read'] += len(data)
                    if r.read(1):
                        raise ValueError('long body')
            if digest.hexdigest() != expected:
                raise ValueError('SHA-256 mismatch')
            record['verified'].append(dict(file=name, content_range=cr, sha256=expected))
        del record['at']
        record['status'] = 'PASS'
    except BaseException as exc:
        shutil.rmtree(cache)
        record.update(status='STOP', error_type=type(exc).__name__, reason=str(exc) if isinstance(exc, ValueError) else None,
                      http_status=getattr(exc, 'code', None))
        raise
    finally:
        with receipt.open('x') as f:
            json.dump(record, f, indent=2)
            f.write('\n')


if __name__ == '__main__':
    fetch(Path(sys.argv[1]), Path(sys.argv[2]))
