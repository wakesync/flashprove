"""One write-once comparison. Run from any directory; see README.md."""
import argparse
import datetime as dt
import hashlib
import importlib.util
import json
from decimal import Decimal as Dec, ROUND_FLOOR, ROUND_HALF_EVEN, localcontext
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / '20261202-263-sink-denominator'
FIX_HASH = 'ed62e92322ea5107b70324327531bc7aa072bfb50d47265962d0d39d30c9e58f'
TABLE16 = '904959ea04a91ddb4da46b20119f8943ef9e9515bf135ceeeb605d69737cebe0'
BAR = Dec('0.0009765625')
HAND = {'A1': 2048, 'A2': 1024, 'A3': 683}
MISSES = [[p, 'BANK-1024', r, 0] for p in ('DS', 'INK') for r in (0, 1)]
NEEDED = ('C1/DS', 'C1/INK', 'C2/DS', 'C2/INK', 'C3/INK')


def require(ok, message):
    if not ok:
        raise ValueError(str(message))


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_module(name):
    spec = importlib.util.spec_from_file_location('frozen_' + name, OLD / (name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def operands(sup):
    block = (HERE / 'PREREG.md').read_text().split('```jsonl\n', 1)[1].split('\n```', 1)[0]
    fixed = [json.loads(line) for line in block.splitlines()]
    require(fixed == sup['fixtures'], 'registered operands differ from pinned supplement')
    fixtures = []
    for x in fixed:
        f = {k: x[k] for k in ('profile', 'group', 'dv', 'values')}
        f['id'] = x['fixture']
        f['rows'] = []
        for i, row in enumerate(x['rows']):
            require(row['row'] == i, ('row order', f['id'], i))
            f['rows'].append({k: row[k] for k in ('logits', 'mask', 'sink')})
        if f['id'] in HAND:
            f['anchors'] = [[HAND[f['id']]]]
        require(sha(canonical(f)) == x['fixture_sha256'], ('fixture hash', f['profile'], f['id']))
        fixtures.append(f)
    require(FIX_HASH == sha(canonical(fixtures)) == sup['fixtures_sha256_set'], 'set hash')
    module = load_module('fixtures')
    require(module.registered() == fixtures, 'literal / frozen generation mismatch')
    module.check_ranges(fixtures)
    require(sum(len(f['rows']) for f in fixtures) == 86, 'row count')
    return fixtures


def direct_mean(f, row, digits):
    # Separate path: no table, no maximum, no candidate inputs except original operands.
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = digits, ROUND_HALF_EVEN
        slots = [(score, val) for score, keep, val in zip(row['logits'], row['mask'], f['values'], strict=True) if keep]
        slots.append((row['sink'], [0] * f['dv']))
        denominator = Dec(0)
        numerators = [Dec(0)] * f['dv']
        for logit, values in slots:
            weight = (Dec(logit) / 256).exp()
            denominator += weight
            for c, v in enumerate(values):
                numerators[c] += weight * (Dec(v) / 4096)
        return [v / denominator for v in numerators]


def oracle(fixtures, sup, rec):
    out = []
    max_gap = Dec(0)
    for f in fixtures:
        for i, row in enumerate(f['rows']):
            near, far = (direct_mean(f, row, d) for d in (50, 100))
            for c, (a, b) in enumerate(zip(near, far, strict=True)):
                key = [f['profile'], f['id'], i, c]
                stored = sup['coords'][len(out)]
                require([stored[k] for k in ('profile', 'fixture', 'row', 'coord')] == key, ('oracle order', key))
                require([str(a), str(b)] == [stored['y_O50'], stored['y_O100']], ('oracle string mismatch', key, str(a), str(b), stored))
                max_gap = max(max_gap, abs(a-b))
                out.append({'key': key, 'O50': str(a), 'O100': str(b)})
    require(len(out) == len(sup['coords']) == 234 and max_gap <= Dec('1e-45'), ('oracle stability/count', str(max_gap), len(out)))
    rec.update(oracle=out, oracle_stability_max=str(max_gap))
    return out


def table(scale):
    tables, gaps = [], []
    for digits in (60, 100):
        with localcontext() as ctx:
            ctx.prec = digits
            entries, minimum = [], Dec(1)
            for d in range(4097):
                x = Dec(scale) * (Dec(-d) / 256).exp()
                integer = x.to_integral_value(rounding=ROUND_FLOOR)
                frac = x - integer
                entries.append(int(integer) + int(frac >= Dec('0.5')))
                if d:
                    minimum = min(minimum, abs(frac-Dec('0.5')))
            gaps.append(minimum)
            tables.append(entries)
    t = tables[0]
    require(t == tables[1] and t[0] == scale and min(gaps) > Dec('1e-30') and min(t) >= 0 and max(t) == scale, ('table guard', scale, list(map(str, gaps))))
    return t, {'sha256': sha(json.dumps(t).encode()), 'length': len(t), 'scale': scale, 'equal_at_60_and_100': True,
               'min_half_gap_60': str(gaps[0]), 'min_half_gap_100': str(gaps[1]), 'first_zero_d': next((i for i, x in enumerate(t) if x == 0), None)}


def baseline(fx, refs, frozen, rec):
    t, guard = table(65536)
    pinned = json.loads((OLD / 'runs/run-1.json').read_text())
    rows = pinned['variants']['R']['coords']
    require(guard['sha256'] == TABLE16 == pinned['table_sha256'] and len(rows) == len(refs), 'baseline table hash/count')
    result = rec['baseline'] = {'guard': guard, 'coordinates': [], 'misses': []}
    for f in fx:
        for i, row in enumerate(f['rows']):
            y, den, m, _ = frozen.rule_row(t, row['logits'], row['mask'], f['values'], f['dv'], row['sink'])
            for c, value in enumerate(y):
                k = len(result['coordinates'])
                key = [f['profile'], f['id'], i, c]
                ref, old = refs[k], rows[k]
                err = abs(Dec(value)/4096 - Dec(ref['O100']))
                saved = {'key': key, 'y': value, 'D': den, 'M': m, 'error': str(err)}
                result['coordinates'].append(saved)
                require(key == ref['key'] == [old[s] for s in ('profile', 'fixture', 'row', 'coord')], ('baseline order', key))
                require([value, den, m, err <= BAR] == [old[s] for s in ('y_int', 'D', 'M', 'ok_tol')], ('baseline not reproduced', saved, old))
                if f['id'] in HAND:
                    require((value == HAND[f['id']]) == old['ok_anchor'] and old['anchor'] == HAND[f['id']], ('baseline anchor', key))
                if err > BAR:
                    result['misses'].append(key)
    require(result['misses'] == MISSES and len(result['coordinates']) == 234, ('baseline not reproduced', result['misses']))
    result['verdict'] = 'reproduced'


S = 2**21
B = 1025*S


def width_witness(t, f, row, variant, stale):
    # Bounds also cover the negative controls, including C2's extra valued term.
    keys = [j for j, b in enumerate(row['mask']) if b]
    slots = [(row['logits'][j], f['values'][j]) for j in keys]
    cap = 1024*S*4096
    if variant != 'C1':
        sink_value = [0]*f['dv']
        if variant == 'C2':
            sink_value = f['values'][keys[0]] if keys else sink_value
            cap = B*4096
        slots.append((stale if variant == 'C3' else row['sink'], sink_value))
    if not slots:
        require(variant == 'C1', 'no slots for non-drop rule')
        return [None]*f['dv'], 0, None, [0]*f['dv'], []
    m = max(logit for logit, _ in slots)
    num, den = [0]*f['dv'], 0
    for logit, values in slots:
        addr = m-logit
        require(0 <= addr <= 4096, ('address outside table', addr))
        w = t[addr]
        require(0 <= w <= S, ('entry width', w))
        den += w
        require(0 <= den <= B < 2**32, ('partial D', den))
        for c, v in enumerate(values):
            product = w*v
            require(abs(product) <= 2**33, ('term product', product))
            num[c] += product
            require(abs(num[c]) <= cap < 2**44, ('partial N', num[c]))
    require(S <= den <= B, ('final denominator', den))
    ys, witness = [], []
    for n in num:
        q, r = divmod(n, den)
        require(abs(q) <= 4096 and 0 <= r < den and abs(q*den) <= 4096*B and q*den+r == n, ('floor decomposition', n, den, q, r))
        require(0 <= 2*r <= 2*(B-1) < 2**33, ('twice remainder', r))
        y = q + int(2*r > den or (2*r == den and q % 2 != 0))
        require(abs(y) <= 4096 and abs(y*den) <= 4096*B < 2**44, ('rounded product', y, den))
        ys.append(y)
        witness.append({'q_floor': q, 'r': r, 'twice_r': 2*r, 'rounded_times_D': y*den})
    return ys, den, m, num, witness


def score(fx, refs, frozen, rec):
    t, guard = table(S)
    rec['q21_table'] = guard
    rec['bounds'] = {'max_term_abs': S*4096, 'max_D': B, 'max_R_abs_N': 1024*S*4096, 'max_C2_abs_N': B*4096,
                     'max_r': B-1, 'max_twice_r': 2*(B-1), 'max_abs_quotient_product': B*4096}
    streams = rec['variants'] = {}
    controls = rec['controls'] = {}
    for variant in ('R', 'C1', 'C2', 'C3'):
        coords = streams[variant] = []
        for f in fx:
            for i, row in enumerate(f['rows']):
                stale = f['rows'][max(0, i-1)]['sink']
                y, den, m, max_n = frozen.rule_row(t, row['logits'], row['mask'], f['values'], f['dv'], row['sink'], variant, stale)
                wy, wd, wm, n, witness = width_witness(t, f, row, variant, stale)
                require((y, den, m, max_n) == (wy, wd, wm, max(map(abs,n))), ('frozen integer rule / witness disagree', variant, f['profile'], f['id'], i))
                for c, value in enumerate(y):
                    key = [f['profile'], f['id'], i, c]
                    ref = refs[len(coords)]
                    require(key == ref['key'], ('score order', variant, key))
                    err = None if value is None else abs(Dec(value)/4096 - Dec(ref['O100']))
                    fails = []
                    if f['id'] in HAND and value != HAND[f['id']]:
                        fails.append('anchor')
                    if err is None or err > BAR:
                        fails.append('tolerance')
                    coords.append({'key': key, 'group': f['group'], 'D': den, 'M': m, 'N': n[c], 'y': value,
                                   'division': witness[c] if witness else None, 'error': str(err) if err is not None else None, 'failures': fails})
        require(len(coords) == 234, ('score count', variant))
        if variant == 'R':
            by = {}
            for x in coords:
                for bucket in (x['key'][0], x['key'][0]+'/'+x['group']):
                    if bucket not in by or Dec(x['error']) > Dec(by[bucket]['error']):
                        by[bucket] = {'error': x['error'], 'key': x['key']}
            bad = [x for x in coords if x['failures']]
            anchors = [x for x in coords if x['key'][1] in HAND]
            rec['candidate'] = {'maxima': by, 'tolerance_misses': sum('tolerance' in x['failures'] for x in coords),
                                'anchors_exact': sum(x['y'] == HAND[x['key'][1]] for x in anchors), 'first_miss': next(iter(bad), None),
                                'coordinates': len(coords), 'min_D': min(x['D'] for x in coords), 'max_abs_N': max(abs(x['N']) for x in coords)}
        else:
            for profile in ('DS','INK'):
                cell = variant+'/'+profile
                failed, new = [], []
                for x, good in zip(coords, streams['R'], strict=True):
                    if x['key'][0] != profile:
                        continue
                    for test in x['failures']:
                        at = [x['key'],test]
                        failed.append(at)
                        if test not in good['failures']:
                            new.append(at)
                controls[cell] = {'required': cell in NEEDED, 'failed_checks': len(failed), 'first': next(iter(failed),None),
                                  'beyond_R': len(new), 'first_beyond_R': next(iter(new),None)}
                if cell in NEEDED and not failed:
                    rec.update(verdict='FAIL', finding='accepted required wrong-answer control: '+cell)
                    return
    rec['verdict'] = 'FAIL' if rec['candidate']['first_miss'] else 'PASS'


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', required=True, type=Path)
    ap.add_argument('--previous', type=Path, help='immediately preceding immutable receipt, absent on run 1')
    args = ap.parse_args()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open('x') as out:
        started = dt.datetime.now(dt.timezone.utc).isoformat()
        tick = time.monotonic()
        rec = {'experiment':'20261202-278-sink-exp21'}
        stage = 'operands'
        try:
            with localcontext() as ctx:
                ctx.prec = 400  # lossless subtraction of these stored 50/100-digit values
                sup = json.loads((OLD / 'runs/post-review-oracle-precision.json').read_text())
                fx = operands(sup)
                rec.update(fixtures_sha256=FIX_HASH, per_fixture_sha256=[x['fixture_sha256'] for x in sup['fixtures']], rows=sum(len(f['rows']) for f in fx))
                stage = 'independent oracle'
                refs = oracle(fx, sup, rec)
                stage = 'baseline not reproduced'
                frozen = load_module('candidate')
                baseline(fx, refs, frozen, rec)
                stage = 'Q21'
                score(fx, refs, frozen, rec)
                stage = 'repeat integrity'
                digest = sha(canonical(rec))
                if args.previous:
                    prev = json.loads(args.previous.read_text())
                    require(prev['verdict'] == 'PASS' and prev['record_sha256'] == digest, ('record mismatch', prev['record_sha256'], digest))
        except Exception as exc:
            rec.update(verdict='STOP', stage=stage, reason=f'{type(exc).__name__}: {exc}')
            digest = sha(canonical(rec))
        receipt = dict(rec, started_utc=started, elapsed_seconds=round(time.monotonic()-tick, 6), record_sha256=digest)
        json.dump(receipt, out, sort_keys=True, separators=(',',':'))
        out.write('\n')
    print(json.dumps({k:receipt.get(k) for k in ('started_utc','elapsed_seconds','record_sha256','verdict','stage','reason','finding')}))
    return 0 if rec['verdict'] == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())
