"""Check pins, record revision metadata, then fetch exactly the authorized ranges."""
import datetime as dt
import hashlib
import json
import os
import subprocess
from pathlib import Path
import platform
import re
import shutil
import sys
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / '20261202-264-qwen-gain-first'
BASE = 'b8c087dbea19c15faf0d98090b71e93d658c23c1'
REG = 'd6dabcdef0424f31b7ec24096d43fd225ce1f957'
REPO = 'Qwen/Qwen3.8-27B'
REV = '37561816e66b5b9153b1b64c10968c18c1e6f4a0'


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def save(path, obj):
    with path.open('x') as out:
        json.dump(obj, out, indent=2, allow_nan=False)
        out.write('\n')


def pins():
    text = (HERE / 'PREREG.md').read_text()
    pairs = [(OLD / name, h) for h, name in re.findall(r'^([0-9a-f]{64}) (\S+)$', text, re.M)]
    pairs += [(HERE.parents[1] / name, h) for name, h in re.findall(r'`((?:experiments|research)/[^`]+\.py)`: `([0-9a-f]{64})`', text)]
    if len(pairs) != 8 or any(hashlib.sha256(p.read_bytes()).hexdigest() != h for p, h in pairs):
        raise ValueError('registration source pin mismatch')
    return {str(p.relative_to(HERE.parents[1])): h for p,h in pairs}


def disk_gate(stage, location):
    report = subprocess.check_output(['df','-BM',location],text=True).splitlines()[-1].split()[3]
    if state := os.getenv('PROGRESS_LOG'):
        stamp = subprocess.check_output(['date','-u','+%Y-%m-%dT%H:%M:%SZ'],text=True).strip()
        with open(state,'a') as f:
            print(stamp, report, 'available before', stage, file=f)
    if int(report[:-1]) < 10000:
        raise ValueError('disk gate')


def prepare(cache, outdir):
    if cache.exists() or cache.resolve().is_relative_to(HERE.parents[1]) or outdir.exists():
        raise ValueError('need fresh external cache and receipt directory')
    outdir.mkdir(parents=True)
    env = dict(utc_start=utc(), commits=dict(main=BASE, prereg=REG, checkpoint_pin=REV),
               model=dict(repository=REPO), seeds=[], toolchain=dict(python=platform.python_version(),
               numpy='2.4.3 required', OPENBLAS_NUM_THREADS=1, OMP_NUM_THREADS=1, cuda=None),
               hardware=dict(cpu='AMD EPYC-Rome', host='shared and loaded', affinity='4-6', gpu=False))
    rec = dict(utc_start=utc(), payload_bytes_read=0, verified=[])
    try:
        env['sha256'] = pins()
        sys.path.insert(0, str(OLD))
        import fetch as prev
        rec['stage'] = 'revision metadata'
        api = f'https://huggingface.co/api/models/{REPO}'
        # Read revision identifiers only. No file on the default branch is accessed.
        disk_gate('revision query',cache.parent)
        with urlopen(f'{api}/revision/{REV}', timeout=45) as r:
            env['model']['resolved_pin'] = json.load(r)['sha']
        disk_gate('refs query',cache.parent)
        with urlopen(f'{api}/refs', timeout=45) as r:
            branches = json.load(r)['branches']
        env['model']['current_revision'] = next(b['targetCommit'] for b in branches if b['name'] == 'main')
        if env['model']['resolved_pin'] != REV:
            raise ValueError('wrong revision')
        rec['stage'] = 'authorized range plan'
        historical = json.loads((OLD / 'runs/inputs.json').read_text())
        ranges = prev.plan()
        expected = [dict(file=n, content_range=f'bytes {lo}-{hi}/{size}', sha256=h) for n,_,lo,hi,size,h in ranges]
        if expected != historical['verified'] or sum(hi-lo+1 for _,_,lo,hi,_,_ in ranges) != 168888768:
            raise ValueError('range plan does not match historical receipt')
        cache.mkdir(mode=0o700)
        for (name, shard, lo, hi, size, h), row in zip(ranges, expected, strict=True):
            rec['stage'] = name
            disk_gate(name,cache)
            req = Request(f'https://huggingface.co/{REPO}/resolve/{REV}/{shard}?range={lo}-{hi}',
                          headers={'Range':f'bytes={lo}-{hi}', 'Accept-Encoding':'identity'})
            with urlopen(req, timeout=90) as r:
                rem = hi-lo+1
                if (r.status != 206 or r.headers.get('Content-Range') != row['content_range'] or
                    int(r.headers.get('Content-Length',rem)) != rem or r.headers.get('Content-Encoding','identity') != 'identity'):
                    raise ValueError('range response')
                sha = hashlib.sha256()
                with (cache/name).open('xb') as f:
                    while rem:
                        chunk = r.read(min(rem,2**20))
                        if not chunk:
                            raise ValueError('short response')
                        sha.update(chunk)
                        f.write(chunk)
                        rem -= len(chunk)
                        rec['payload_bytes_read'] += len(chunk)
                    if r.read(1) or sha.hexdigest() != h:
                        raise ValueError('length or digest')
            rec['verified'].append(row)
        rec['status'] = 'PASS'
    except BaseException as e:
        rec.update(status='STOP', error_type=type(e).__name__, http_status=getattr(e,'code',None))
        if cache.exists():
            shutil.rmtree(cache)
        raise
    finally:
        save(outdir/'inputs.json',rec)
        save(outdir.parent/'ENV.json',env)


if __name__ == '__main__':
    prepare(*map(Path,sys.argv[1:]))
