"""One registered replay; refuses to replace an existing report."""
import argparse
from array import array
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import resource
import signal
import sys

from arrival import Arrivals
from selection import deepseek, glm

ROOT = Path(__file__).resolve().parent


def utc():
    return datetime.now(timezone.utc).isoformat()


class Disagreement(Exception):
    pass


def require(condition, reason, expected, actual):
    if not condition:
        raise Disagreement({'reason': reason, 'expected': expected, 'observed': actual})


def check_equal(reason, expected, actual):
    require(expected == actual, reason, expected, actual)


def positions(mask):
    return [i for i, bit in enumerate(mask) if bit]


def mask_from_arrivals(ledger, width):
    out = bytearray(width)
    for i in ledger.glm_positions():
        out[i] = 1
    return bytes(out)


def logical_compressed(slots, base):
    # Keep order and multiplicity. There is only one invalid sentinel.
    return [v-base for v in slots if v != -1]


def raw_tokens(storage, slots):
    return [storage[i] if 0 <= i < len(storage) else 'invalid-slot' for i in slots if i != -1]


def difference(expected, actual):
    # Same comparator for honest rows and both wrong-answer controls. The
    # fast path is sequence equality, never length or set equality alone.
    if expected == actual:
        return [], []
    e, a = Counter(expected), Counter(actual)
    return sorted((e-a).elements()), sorted((a-e).elements())


def mask_diff(expected, actual):
    if expected == actual:
        return [], []
    return difference(positions(expected), positions(actual))


def hand(report, context):
    ledger = Arrivals()
    scores = list(range(8))
    for n in range(1, 6):
        ledger.arrive(n-1)
        if n < 4:
            continue
        context.update(profile='pair', ratio=2, mode='hand-prefill', n=n, order='ascending')
        store, raw, comp = deepseek(0, 8, n-1, 'pair', scores)
        check_equal('physical latent slots', [8, 9, -1, -1], comp)
        check_equal('physical raw slots', list(range(n)) + [-1]*(8-n), raw)
        check_equal('arrival raw', list(ledger.window), raw_tokens(store, raw))
        check_equal('honest latent row', ledger.pairs, logical_compressed(comp, 8))
        context.update(profile='glm', ratio=None)
        mask = glm(0, 8, n-1, scores)
        bits = ''.join(str(b) for b in mask)
        check_equal('hand consumer bits', '11110000' if n == 4 else '11111000', bits)
        check_equal('honest mask', ([], []), mask_diff(mask_from_arrivals(ledger, 8), mask))
        report['hand'][str(n)] = {'raw': raw, 'compressed': comp, 'glm_bits': bits}
    context.update(profile='pair', ratio=2, fault='ceil-query-length')
    _, _, wrong = deepseek(0, 8, 4, 'pair', scores, early=True)
    got = logical_compressed(wrong, 8)
    loss, gain = difference(ledger.pairs, got)
    require(ledger.pairs != got, 'accepted incomplete pair', ledger.pairs, got)
    check_equal('extra ID', ([], [2]), (loss, gain))
    check_equal('mutant physical', [8, 9, 10, -1], wrong)
    report['controls']['early_pair'] = {'observed_physical': wrong, 'missing': loss, 'extra': gain}
    context.update(profile='glm', ratio=None, fault='omit-tail')
    expected = mask_from_arrivals(ledger, 8)
    wrong = glm(0, 8, 4, scores, drop_tail=True)
    loss, gain = mask_diff(expected, wrong)
    require(expected != wrong, 'accepted omitted tail', positions(expected), positions(wrong))
    check_equal('missing ID', ([4], []), (loss, gain))
    report['controls']['omit_tail'] = {'observed_bits': ''.join(str(b) for b in wrong), 'missing': loss, 'extra': gain}
    context.clear()


def digest_ids(h, ids):
    a = array('i', [len(ids), *ids])
    assert a.itemsize == 4
    if sys.byteorder != 'little':
        a.byteswap()
    h.update(a.tobytes())


def counters():
    return dict(rows=0, positive=0, exact_outside=0, invariant_only=0, missing=0, extra=0,
                future=0, multiplicity_mismatches=0, raw_window_mismatches=0, mismatch_rows=0)


def sweep(manifest, report, context):
    limit = manifest['max_prefix']
    seq = list(range(limit))
    scores = dict(zip(manifest['score_patterns'],
                      [seq, [-j for j in seq], [0]*limit, [(17*j+17)%1031 for j in seq],
                       [(73*j+73)%1031 for j in seq]], strict=True))
    h = sha256()
    for mode in manifest['modes']:
        ledger = Arrivals()
        for n in range(1, limit+1):
            ledger.arrive(n-1)
            start, length, row = (0, limit, n-1) if mode == 'prefill' else (n-1, 1, 0)
            base = length if start == 0 else 128
            expected_mask = mask_from_arrivals(ledger, start+length)
            for profile in manifest['profiles']:
                c = report['counters'].setdefault(mode+'/'+profile, counters())
                ratio = {'pair': 2, 'producer': 1, 'filtered': 1, 'glm': None}[profile]
                for order, s in scores.items():
                    context.update(profile=profile, ratio=ratio, mode=mode, n=n, order=order)
                    c['rows'] += 1
                    if profile == 'glm':
                        actual_mask = glm(start, length, row, s)
                        h.update(actual_mask)
                        c['positive'] += 1
                        if expected_mask != actual_mask:
                            loss, gain = mask_diff(expected_mask, actual_mask)
                            c['missing'] += len(loss)
                            c['extra'] += len(gain)
                            c['future'] += sum(k >= n for k in gain)
                            c['mismatch_rows'] += 1
                            raise Disagreement(dict(reason='consumer mask', expected=positions(expected_mask),
                                                    observed=positions(actual_mask), width=len(actual_mask)))
                        continue
                    store, window, slots = deepseek(start, length, row, profile, s)
                    raw = raw_tokens(store, window)
                    if raw != list(ledger.window):
                        c['raw_window_mismatches'] += 1
                        c['mismatch_rows'] += 1
                        raise Disagreement(dict(reason='window IDs', expected=list(ledger.window), observed=raw))
                    obs = logical_compressed(slots, base)
                    digest_ids(h, window)
                    digest_ids(h, slots)
                    eligible = ledger.pairs if ratio == 2 else ledger.singles
                    if len(eligible) <= 512:
                        c['positive'] += 1
                        exp = eligible
                    elif order in ('ascending', 'descending'):
                        c['exact_outside'] += 1
                        exp = eligible[-512:] if order == 'ascending' else eligible[:512]
                    else:
                        c['invariant_only'] += 1
                        exp = None
                    future = sum(j >= len(eligible) for j in obs)
                    duplicates = len(obs) != len(set(obs))
                    c['future'] += future
                    c['multiplicity_mismatches'] += int(duplicates)
                    if exp is not None and exp != obs:
                        loss, gain = difference(exp, obs)
                        c['missing'] += len(loss)
                        c['extra'] += len(gain)
                        c['mismatch_rows'] += 1
                        raise Disagreement(dict(reason='ordered latent IDs incl multiplicity', expected=exp, observed=obs))
                    if exp is None:
                        valid = len(obs) == 512 and not duplicates and not future and obs[0] >= 0 and sorted(obs) == obs
                        require(valid, 'outside capacity invariants', '512 sorted distinct eligible IDs', obs)
                    if ratio == 1 and n == 513 and order in ('ascending', 'descending'):
                        report['omitted_at_513']['/'.join((mode, profile, order))] = sorted(set(eligible)-set(obs))
                    if mode == 'continuation' and n in (128, 129) and profile == 'pair' and order == 'ascending':
                        expect_slots = list(range(128)) if n == 128 else [*range(1, 128), 0]
                        check_equal('wrap hand label', expect_slots, window)
                        report['ring'][str(n)] = {'slots': window, 'logical': raw, 'compressed_base': base}
    report['address_digest'] = h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    path = parser.parse_args().output
    resource.setrlimit(resource.RLIMIT_AS, (1_000_000_000, 1_000_000_000))
    signal.alarm(360)
    manifest_file = ROOT/'inputs.json'
    data = manifest_file.read_bytes()
    context = {}
    result = dict(utc_start=utc(), manifest_sha256=sha256(data).hexdigest(), hand={}, controls={},
                  counters={}, omitted_at_513={}, ring={})
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x') as out:
        try:
            hand(result, context)
            sweep(json.loads(data), result, context)
        except Disagreement as e:
            result.update(verdict='FAIL', first_disagreement={**context, **e.args[0]})
        except Exception as e:
            result.update(verdict='STOP', location=context, error=type(e).__name__+': '+str(e))
        else:
            result.update(verdict='PASS')
        result.update(utc_end=utc(), peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        json.dump(result, out, sort_keys=True, indent=2)
        out.write('\n')
    print(result['verdict'], result.get('address_digest', result.get('first_disagreement', result.get('error'))))
    return 0 if result['verdict'] == 'PASS' else 1


if __name__ == '__main__':
    raise SystemExit(main())
