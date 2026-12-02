"""One fresh M2/legacy/candidate comparison, including the registered baseline gate."""
import datetime as dt
import hashlib
import json
import math
from pathlib import Path
import sys
import numpy as np
from fetch import HERE, EXPS, MAN, plan

sys.path.insert(0, str(EXPS.parent / 'research/operators/qwen_packed_ref'))
import packed_ref as packed
from packed_ref import RH

WIDTH = next(n for name, _, n, *_ in packed.LAYOUT if name == 'y')


def inputs(cache):
    m = json.loads(MAN.read_text())
    for name, _, lo, hi, _, digest in plan():
        path = cache / name
        with path.open('rb') as f:
            if path.stat().st_size != hi-lo+1 or hashlib.file_digest(f, 'sha256').hexdigest() != digest:
                raise ValueError('input no longer matches pinned digest')
    layer = {k.removeprefix('model.language_model.layers.0.'): RH.load_bf16(cache / (k+'.bin'), s['shape'])
             for k, s in m['tensors'].items()}
    emb = {t: RH.load_bf16(cache / f'embed_row_{t}.bin', (5120,)) for t in packed.TOKENS}
    _, _, *projected = RH.inproj(layer, emb, packed.TOKENS)
    xq, xk, xv, ar, br, z, wc, a, dtb, gain = RH.heads(layer, *projected)
    h = slice(0, 1)
    return dict(xq=xq[:, h], xk=xk[:, h], xv=xv[:, h], ar=ar[:, h], br=br[:, h], z=z[:, h],
                Wc=wc[:, h], A=a[h], dtb=dtb[h], gain=gain,
                gain_int=np.rint(gain * math.sqrt(128) * 256).astype(np.int64))


def sha(x, dtype='<i8'):
    return hashlib.sha256(np.asarray(x, dtype=dtype).tobytes(order='C')).hexdigest()


def storage(y):
    digits, high = packed.limbs(np.asarray(y), WIDTH)
    # Store signed bytes limb-major; comparison and checking consume the decoded buffer.
    raw = digits.astype(np.int8).tobytes(order='C')
    return raw, high


def decode(raw):
    digits = np.frombuffer(raw, dtype=np.int8).reshape(WIDTH, -1)
    return packed.recompose(digits)


def valid(product, quotient, remainder, high, raw):
    decoded = decode(raw)
    return ((decoded == quotient) & (high == 0) & (product == 4096*decoded.astype(object) + remainder)
            & (remainder >= 0) & (remainder < 4096))


def candidate(s, G, w):
    # Exact unbounded integer operations, including negative ties and floors.
    c, p, y, r = [], [], [], []
    for si, gi, wi in zip(s, G, w, strict=True):
        q, mod = divmod(int(si)*int(gi), 256)
        ci = q + int(mod > 128 or (mod == 128 and q % 2 == 1))
        prod = ci*int(wi)
        yi, ri = divmod(prod, 4096)
        c.append(ci)
        p.append(prod)
        y.append(yi)
        r.append(ri)
    c, p, y, r = (np.array(a, dtype=object) for a in (c, p, y, r))
    raw, high = storage(y)
    return c, p, y, r, raw, high


def controls():
    rows = []
    for s, g, w, want in [(1,128,4096,[0,0,0]), (3,128,4096,[2,2,0]), (-1,128,4096,[0,0,0]),
                          (-3,128,4096,[-2,-2,0]), (1,256,-1,[1,-1,4095])]:
        c, p, y, r, raw, hi = candidate([s], [g], [w])
        got = [int(c[0]), int(decode(raw)[0]), int(r[0])]
        ok = got == want and bool(valid(p, y, r, hi, raw).all())
        rows.append(dict(input=[s,g,w], expected=want, actual=got, pass_check=ok))
        if not ok:
            return rows, False
    for label, args, wrong_y, wrong_r in [('negative remainder', (1,256,-1), 0,-1),
                                          ('changed low digit', (3,128,4096), 3,0)]:
        _, p, _, _, _, _ = candidate(*([v] for v in args))
        raw, hi = storage([wrong_y])
        accepted = bool(valid(p, wrong_y, wrong_r, hi, raw).all())
        rows.append(dict(wrong_answer=label, input=args, stored=wrong_y, remainder=wrong_r, accepted=accepted))
        if accepted:
            return rows, False
    return rows, True


def compare(cache, record):
    if WIDTH != 4 or packed.F != 12 or packed.TOKENS != [760,6511,314,14898] or np.__version__ != '2.4.3':
        raise ValueError('fixture/toolchain mismatch')
    inp = inputs(cache)
    oracle = []
    for state, o, y in RH.run_int(RH.IntHead(12, 12, H=1), *(inp[k] for k in ('xq','xk','xv','ar','br','z','Wc','A','dtb','gain')), {}):
        frozen = [v[0].copy() for v in (state, o, y)]
        for v in frozen:
            v.flags.writeable = False
        oracle.append(frozen)
    toks, _ = packed.trace(inp)
    baseline = record['baseline'] = []
    for tok, (vals, _), (state, o, y) in zip(packed.TOKENS, toks, oracle, strict=True):
        raw, hi = storage(vals['y'])
        stored = decode(raw)
        if (state.shape, o.shape, y.shape) != ((128,128),(128,),(128,)) or any(vals[k].shape != sh for k,sh in [('S',state.shape),('o',o.shape),('y',y.shape),('s_gate',y.shape),('w',y.shape)]) or inp['gain_int'].shape != y.shape:
            raise ValueError('trace shape mismatch')
        d = stored-y
        baseline.append(dict(token=tok, state_diff=int(np.count_nonzero(vals['S'] != state)),
                             pre_norm_diff=int(np.count_nonzero(vals['o'] != o)), mismatches=int(np.count_nonzero(d)),
                             max_abs=int(np.abs(d).max()), bad_storage=int(np.count_nonzero((hi != 0) | (stored != vals['y']))),
                             state_sha256=sha(state), pre_norm_sha256=sha(o), oracle_y_sha256=sha(y), legacy_y_sha256=sha(stored)))
    if ([v['mismatches'] for v in baseline] != [24,2,25,18] or [v['max_abs'] for v in baseline] != [10,3,10,9]
        or any(v['state_diff'] or v['pre_norm_diff'] or v['bad_storage'] for v in baseline)):
        return 'STOP: baseline not reproduced'
    record['controls'], ok = controls()
    if not ok:
        return 'FAIL: signed control, stop'
    rows = record['candidate'] = []
    first = None
    for tok, (vals, _), (_, _, expected) in zip(packed.TOKENS, toks, oracle, strict=True):
        c, p, y, r, raw, high = candidate(vals['s_gate'], inp['gain_int'], vals['w'])
        actual = decode(raw)
        invalid = ~valid(p, y, r, high, raw)
        d = actual - expected
        different = np.flatnonzero(d)
        if len(different) and first is None:
            j = int(different[0])
            first = dict(token=tok, channel=j, expected=int(expected[j]), actual=int(actual[j]),
                         synthetic_analogue=dict(token='synthetic', channel=0, s=1, G=512, w=4096, expected=3, actual=2,
                                                 unrounded_scaled_gate='149/100', gain_multiplier=2))
        rows.append(dict(token=tok, coordinates=len(actual), mismatches=len(different), max_abs=int(np.abs(d).max()),
                         invalid=int(np.count_nonzero(invalid)), high_nonzero=int(np.count_nonzero(high)),
                         recompose_bad=int(np.count_nonzero(actual!=y)), remainder_bad=int(np.count_nonzero((p!=4096*actual.astype(object)+r)|(r<0)|(r>=4096))),
                         stored_bytes_sha256=hashlib.sha256(raw).hexdigest(), decoded_y_sha256=sha(actual)))
    record['first_difference'] = first
    record['total_mismatches'] = sum(v['mismatches'] for v in rows)
    return 'FAIL: candidate' if any(v['invalid'] or v['mismatches'] for v in rows) else 'PASS'


if __name__ == '__main__':
    cache, out = map(Path, sys.argv[1:])
    with out.open('x') as f:
        rec = dict(utc_start=dt.datetime.now(dt.timezone.utc).isoformat(), source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        try:
            rec['verdict'] = compare(cache, rec)
        except Exception as exc:
            rec.update(verdict='STOP: comparison incomplete', error_type=type(exc).__name__)
            raise
        finally:
            json.dump(rec, f, indent=2)
            f.write('\n')
    print(rec['verdict'], rec.get('total_mismatches'))
    sys.exit(0 if rec['verdict'] in ('PASS', 'FAIL: candidate') else 1)
