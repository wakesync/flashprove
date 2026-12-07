"""Run once per process. Never overwrite a receipt, including on STOP."""
import hashlib
import json
from pathlib import Path
import re
import resource
import shutil
import struct
import sys

import finite

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREV = HERE.parent / '20261202-273-qwen-rounding-attribution'
sys.path.insert(0,str(PREV))
import measure as baseline
from prepare import OLD, utc


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def check(ok, label):
    if not ok:
        raise ValueError(label)


def historical(cache, out, loc):
    for h, path in re.findall(r'^([0-9a-f]{64})  (\S+)$', (HERE/'PREREG.md').read_text(), re.M):
        check(digest((ROOT/path).read_bytes()) == h, 'source pin: '+path)
    ref = json.loads((PREV/'runs/run-1.json').read_text())
    replay = {}
    baseline.experiment(cache,replay,loc)
    for k,v in replay.items():
        check(json.loads(json.dumps(v)) == ref[k], 'historical #276 '+k)
    out['replayed_276_table_sha256'] = baseline.canonical_hash(replay['table'])
    import compare as old
    import numpy as np
    # Separate unchanged oracle execution with read-only captures, re-anchored
    # against every historical hash, including the actual M2 y per token.
    data,_ = baseline.replay(cache,out,loc,np,old)
    check(out['historical_replay'] == ref['historical_replay'], 'second replay')
    frozen = [row[0] for row in data]
    out['frozen'] = [{k:old.sha(f[k]) for k in ('cg','w','zi','y')} for f in frozen]
    return frozen,old


def score(cache,out,loc):
    check(shutil.disk_usage('/').free >= 15_000_000_000,'disk gate')
    acquired = json.loads((outdir/'acquisition.json').read_text())
    inputs = (outdir/'inputs.json').read_bytes()
    check(digest(inputs) == '190a0d5e8ee26b9a4a2d011f6c327d29396f0a313b19c4e8b2b86521f5ec664e','fixture pin')
    for k in ('verified','status','payload_bytes_read'):
        check(acquired[k] == json.loads(inputs)[k], 'acquisition '+k)
    frozen,old = historical(cache,out,loc)
    loc.clear(); loc['stage'] = 'Q24 controls'
    out['hand_P_C_y_r'] = finite.controls()
    bits = struct.unpack('<128H',(cache/'model.language_model.layers.0.linear_attn.norm.weight.bin').read_bytes())
    words, maxima = {}, {}
    def observe(**values):
        for k,v in values.items():
            maxima[k] = max(maxima.get(k,0),abs(v))
    out.update(tokens=[],first_difference=None,domain=[-131072,131071])
    for tok,f in zip(baseline.TOKENS,frozen,strict=True):
        targets, high = old.storage(f['y'])
        check(not high.any(), 'M2 target packing')
        row = dict(token=tok,differences=0,packed_differences=0,outside=0,max_abs_difference=0,equal_coefficients=0,
                   target_planes_sha256=digest(targets))
        out['tokens'].append(row)
        packed, decoded = [], []
        for j in range(128):
            loc.update(stage='Q24 comparison',token=tok,channel=j)
            z,w,target = int(f['zi'][j]),int(f['w'][j]),int(f['y'][j])
            try:
                addr = finite.address(z)
                if addr not in words:
                    words[addr] = finite.word(z)
                p = words[addr]
                c, prod = finite.coeff(z,p,bits[j])
                y,r = divmod(c*w,4096)
                raw = finite.encode(y)
            except finite.Outside as exc:
                if out['first_difference'] is None:
                    out['first_difference'] = dict(token=tok,channel=j,reason=str(exc),target=target)
                row['outside'] += 1
                continue
            actual = finite.decode(raw)
            check(actual == y and finite.valid(c*w,raw,r),'signed storage/remainder')
            check(abs(prod) < 2**53,'pre-shift bound')
            sig,exp = finite.gain(bits[j])
            check(sig*2.0**exp == f['gain'][j], 'raw BF16 alignment')
            packed.append(raw); decoded.append(actual)
            bad_bytes = raw != targets[j::128]
            check(bad_bytes == (actual != target),'byte/decoded scoring disagreement')
            row['packed_differences'] += bad_bytes
            row['equal_coefficients'] += int(c == int(f['cg'][j]))
            if actual != target:
                row['differences'] += 1
                row['max_abs_difference'] = max(row['max_abs_difference'],abs(actual-target))
                if out['first_difference'] is None:
                    out['first_difference'] = dict(token=tok,channel=j,target=target,actual=actual)
            observe(z=z,P=p,significand_product=prod,C=c,C_times_w=c*w,decoded=actual,remainder=r)
        if not row['outside']:
            row['planes_sha256'] = digest(b''.join(bytes(col) for col in zip(*packed,strict=True)))
            row['decoded_sha256'] = old.sha(decoded)
    out.update(queried_words=len(words),addr_word_le32_sha256=digest(b''.join(struct.pack('<II',a,p) for a,p in sorted(words.items()))),
               max_absolute=maxima,magnitude_bits={k:v.bit_length() for k,v in maxima.items()},
               verdict='FAIL' if out['first_difference'] is not None else 'PASS')
    check(shutil.disk_usage('/').free >= 15_000_000_000,'disk gate')


if __name__ == '__main__':
    cache,path = map(Path,sys.argv[1:]); outdir = path.parent
    rec,location = {},{'stage':'historical replay'}
    stamp = utc()
    with path.open('x') as out:
        try:
            resource.setrlimit(resource.RLIMIT_AS,(3750000000,3750000000))
            score(cache,rec,location)
            rec['substantive_sha256'] = baseline.canonical_hash(rec)
            if path.name != 'run-1.json':
                check(rec['substantive_sha256'] == json.loads((outdir/'run-1.json').read_text())['substantive_sha256'],'nondeterminism')
        except BaseException as exc:
            rec.update(verdict='STOP',location=location,error_type=type(exc).__name__,reason=str(exc) if isinstance(exc,(ValueError,baseline.Stop,AssertionError,ArithmeticError)) else None)
            raise
        finally:
            rec.update(utc_start=stamp,utc_finish=utc(),maxrss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
            json.dump(rec,out,indent=2); out.write('\n'); path.chmod(0o444)
