#!/usr/bin/env python3
"""Independent rational reference for Issue #255 (public top-k IDs + integer routing weights,
three research profiles). Written separately from the C++ prover/verifier in test.cpp.

Selection: Python sort on (-(score + bias), id), first k.
Weights: exact fractions.Fraction value C * s / S with C = 2^q * a / b; half-up adds exactly
1/2 before rounding down (floor), the floor policy only rounds down. S = sum of selected
ORIGINAL scores; S = 0 is rejected (no epsilon).

  python3 research/operators/topk_profiles/reference.py <out_dir>

writes one text fixture per profile and case (valid fixtures + invalid controls) and
expected.json. Deterministic; no seeds. Text fixture format (one item per line):
  profile <name>
  kind valid|control
  case <case name>
  baseline <case name or ->
  s <E ints>
  bias <E ints>
  ids <k ints>        (reference outputs for valid cases, the wrong claim for controls)
  w <k ints>
The fixture carries no profile constants: the verifier looks them up by the profile name.
"""
import json
import math
import pathlib
import sys
from fractions import Fraction

# name: (E, k, a, b, q, half, score_max), run order as registered.
PROFILES = [('inkling', (128, 8, 8, 1, 13, 1, 65536)),
            ('deepseek', (384, 6, 3, 2, 12, 0, 65535)),
            ('glm', (288, 8, 5, 2, 12, 0, 65535))]
VALID = ['uniform', 'straddle', 'bias', 'below', 'half', 'above', 'dominant']
CONTROLS = [('c1-straddle-last-id', 'straddle'), ('c2-bias-corrected-weights', 'bias'),
            ('c3-half-other-rounding', 'half'), ('c4-uniform-zero-selected-mass', 'uniform')]


def C_of(p):
    E, k, a, b, q, half, M = p
    return Fraction(2 ** q * a, b)


def route(s, bias, k):
    return sorted(range(len(s)), key=lambda i: (-(s[i] + bias[i]), i))[:k]


def weights(p, s, ids, half=None, mass=None):
    h = p[5] if half is None else half
    sel = [s[i] for i in ids] if mass is None else mass
    S = sum(sel)
    if S <= 0:
        raise ValueError('S = 0: selected original mass is zero, statement rejected')
    return [math.floor(C_of(p) * x / S + (Fraction(1, 2) if h else 0)) for x in sel]


def inputs(p, case):
    E, k, a, b, q, half, M = p
    C = C_of(p)
    assert C.denominator == 1
    C = int(C)
    s = [0] * E
    bias = [0] * E
    if case == 'uniform':
        s = [M] * E
    elif case in ('straddle', 'bias'):
        for i in range(k - 1):
            s[i] = 10
        s[k - 1] = 5
        s[k] = 5
        if case == 'bias':
            s[k] = 4
            bias[k] = 2
    elif case in ('below', 'half', 'above'):
        d = {'below': 1, 'half': 0, 'above': -1}[case]
        T = 2 * C + d
        s[k - 1] = 1
        base, extra = divmod(T - 1, k - 1)
        for i in range(k - 1):
            s[i] = base + (1 if i < extra else 0)
        assert sum(s) == T
    elif case == 'dominant':
        s[E - 1] = M
        bias[E - 1] = 32767
        bias[E - 2] = -32768
    else:
        raise KeyError(case)
    return s, bias


def admissible(p, s, bias, ids, w):
    E, k, a, b, q, half, M = p
    C = int(C_of(p))
    return (len(s) == E and len(bias) == E and len(ids) == k and len(w) == k
            and all(isinstance(x, int) for x in s + bias + ids + w)
            and all(0 <= x <= M for x in s) and all(-32768 <= x <= 32767 for x in bias)
            and len(set(ids)) == k and all(0 <= i < E for i in ids) and all(0 <= x <= C for x in w))


def write(path, name, kind, case, baseline, s, bias, ids, w):
    path.write_text(f'profile {name}\nkind {kind}\ncase {case}\nbaseline {baseline}\n'
                    f's {" ".join(map(str, s))}\nbias {" ".join(map(str, bias))}\n'
                    f'ids {" ".join(map(str, ids))}\nw {" ".join(map(str, w))}\n')


def frac_vs_half(x):
    f = x - math.floor(x)
    return 'below' if f < Fraction(1, 2) else 'equal' if f == Fraction(1, 2) else 'above'


def main(out):
    out = pathlib.Path(out)
    out.mkdir(parents=True, exist_ok=True)
    exp = dict(note='Independent rational reference (fractions.Fraction). Committed before any verifier run.',
               profiles={})
    for name, p in PROFILES:
        E, k, a, b, q, half, M = p
        C = int(C_of(p))
        pe = dict(E=E, k=k, a=a, b=b, q=q, half=half, score_max=M, C=C, valid={}, controls={})
        ref = {}
        for case in VALID:
            s, bias = inputs(p, case)
            ids = route(s, bias, k)
            w = weights(p, s, ids)
            assert admissible(p, s, bias, ids, w), (name, case)
            ref[case] = (s, bias, ids, w)
            S = sum(s[i] for i in ids)
            last = Fraction(C * s[ids[-1]], S)
            pe['valid'][case] = dict(ids=ids, w=w, S=S, last_slot_exact=str(last),
                                     last_slot_fraction_vs_half=frac_vs_half(last),
                                     floor_w=weights(p, s, ids, half=0), half_up_w=weights(p, s, ids, half=1))
            write(out / f'{name}-{case}.txt', name, 'valid', case, '-', s, bias, ids, w)
        # registered fixture intent
        assert ref['bias'][2][-1] == k and k - 1 not in ref['bias'][2], 'bias: ID k must displace k-1'
        assert pe['valid']['half']['last_slot_fraction_vs_half'] == 'equal'
        assert pe['valid']['below']['last_slot_fraction_vs_half'] == 'below'
        assert pe['valid']['above']['last_slot_fraction_vs_half'] == 'above'
        d = ref['dominant']
        assert d[2][0] == E - 1 and d[3][0] == C and d[0][E - 1] == M
        for cname, base in CONTROLS:
            s, bias, ids, w = [list(x) for x in ref[base]]
            rec = dict(baseline=base)
            if cname.startswith('c1'):
                old = ids[-1]
                ids = ids[:-1] + [k]
                assert s[k] == s[old]
                w = weights(p, s, ids)  # same original score, so the same weights
            elif cname.startswith('c2'):
                w = weights(p, s, ids, mass=[s[i] + bias[i] for i in ids])
            elif cname.startswith('c3'):
                other = weights(p, s, ids, half=1 - half)
                w = w[:-1] + [other[-1]]
                assert abs(w[-1] - ref[base][3][-1]) == 1
            elif cname.startswith('c4'):
                s = [0] * E
                bias = [0] * E
                s[E - 1] = 1
                bias[E - 1] = -2
                ids = list(range(k))
                w = [0] * k
            if cname.startswith('c4'):
                rr = route(s, bias, k)
                try:
                    weights(p, s, rr)
                    raise AssertionError('reference must reject S = 0')
                except ValueError as e:
                    rec['reference'] = f'rejected: {e}'
                rec['reference_ids'] = rr
                rec['total_input_mass'] = sum(s)
            else:
                ri = route(s, bias, k)
                rw = weights(p, s, ri)
                assert (ids, w) != (ri, rw), (name, cname)
                rec['reference'] = dict(ids=ri, w=rw)
            rec['claim'] = dict(ids=ids, w=w)
            rec['claim_differs_from_reference'] = True
            rec['admissible'] = admissible(p, s, bias, ids, w)
            pe['controls'][cname] = rec
            write(out / f'{name}-{cname}.txt', name, 'control', cname, base, s, bias, ids, w)
        exp['profiles'][name] = pe
    (out / 'expected.json').write_text(json.dumps(exp, indent=1) + '\n')
    for name, pe in exp['profiles'].items():
        for c, v in pe['valid'].items():
            print(name, c, v['ids'], v['w'], v['S'], v['last_slot_fraction_vs_half'])
        for c, v in pe['controls'].items():
            print(name, c, 'admissible' if v['admissible'] else 'NOT admissible', v['claim'], v['reference'])


if __name__ == '__main__':
    main(sys.argv[1])
