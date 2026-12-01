#!/usr/bin/env python3
"""Unit tests U1 to U6 of the PREREG (issue #222). Small synthetic ranges and the registered unit
points only. Writes unit_tests.json; exit status 0 only if every test passes.

usage: python3 unit_tests.py [out.json]
"""
import importlib.util
import json
import math
import sys
import time
from fractions import Fraction

import ledger
import relation
import silu_core as sc


# ---------------------------------------------------------------------------------------------- U1
def indep_exp_small(g, terms=34):
    """Rationals (lo, hi) with lo <= exp(-g/4096) <= hi, g <= 4096, by the Taylor series at
    x = g/4096 <= 1 directly (alternating, terms decreasing): not the recurrence."""
    x = Fraction(g, 4096)
    term, s, part = Fraction(1), Fraction(1), [Fraction(1)]
    for k in range(1, terms + 1):
        term = term * x / k
        s = s - term if k % 2 else s + term
        part.append(s)
    return part[terms - 1], part[terms]


def indep_exp_pow2(k, bits=640):
    """Integers (lo, hi) at scale 2^bits enclosing exp(-2^(k-12)), k >= 12: exp(-1) by its Taylor
    series, then k - 12 squarings with outward rounding."""
    lo_f, hi_f = indep_exp_small(4096, terms=120)
    S = 1 << bits
    lo = lo_f.numerator * S // lo_f.denominator
    hi = -((-hi_f.numerator * S) // hi_f.denominator)
    for _ in range(k - 12):
        lo = lo * lo // S
        hi = hi * hi // S + 1
    return lo, hi, S


def u1():
    want = set(range(0, 2049)) | {1 << k for k in range(12, 21)}
    bad, n = [], 0
    for g, lo, hi in sc.exp_enclosures(1 << 20):
        if g not in want:
            continue
        n += 1
        if g <= 2048:
            a, b = indep_exp_small(g)
            ilo, ihi, S = a.numerator * (1 << 640) // a.denominator, -((-b.numerator * (1 << 640)) // b.denominator), 1 << 640
        else:
            ilo, ihi, S = indep_exp_pow2(g.bit_length() - 1)
        # intersect: lo/Q <= ihi/S and ilo/S <= hi/Q
        meet = lo * S <= ihi * sc.Q and ilo * sc.Q <= hi * S
        mine = sc.silu_pair(g, lo, hi)
        theirs = sc.silu_pair(g, ilo, ihi, q=S)
        if not meet or mine != theirs or None in mine:
            bad.append(dict(g=g, meet=meet, mine=mine, theirs=theirs))
    return dict(name='U1 enclosure recurrence vs independent enclosure', points=n, expected_points=len(want),
                mismatches=bad[:5], pass_=not bad and n == len(want))


# ---------------------------------------------------------------------------------------------- U2
def u2(built):
    pos, neg = built['pos'], built['neg']
    sym_bad = [g for g in range(1, 4097) if pos[g] - neg[g] != g]
    skipped, disagree, checked = 0, [], 0
    for gw in range(-4096, 4097):
        x = gw / 4096.0
        y = 4096.0 * x / (1.0 + math.exp(-x))
        fr = y - math.floor(y)
        if abs(fr - 0.5) < 2.0 ** -20:
            skipped += 1
            continue
        checked += 1
        f = int(round(y))
        t = pos[gw] if gw >= 0 else neg[-gw]
        if f != t:
            disagree.append(dict(gw=gw, exact=t, float64=f))
    return dict(name='U2 T(0), antisymmetry identity, float64 cross-check on |gw| <= 4096', T0=pos[0],
                identity_failures=sym_bad[:5], float_checked=checked, float_skipped_near_half=skipped,
                float_disagreements=disagree[:5],
                note='float64 is used here only as a cross-check that must agree; it decides no reported number',
                pass_=pos[0] == 0 and neg[0] == 0 and not sym_bad and not disagree)


# ---------------------------------------------------------------------------------------------- U3
def u3(built):
    pinned = sc.pinned_rows()
    diff = []
    for i in range(4096):
        g = 16 * (i - 2048)
        t = built['pos'][g] if g >= 0 else built['neg'][-g]
        if pinned[i] != t:
            diff.append(dict(row=i, gw=g, pinned=pinned[i], exact=t))
    return dict(name='U3 the 4,096 pinned v1 rows vs T(16 (i - 2048))', rows=4096, differing=len(diff), first=diff[:5],
                row0=pinned[0], row4095=pinned[4095], max_abs=max(map(abs, pinned)), min_row=min(pinned),
                pass_=not diff)


# ---------------------------------------------------------------------------------------------- U4
def toy_target(G0):
    """A synthetic integer target on [-G0, G0] (not SiLU), identity / zero tails."""
    vals = []
    for g in range(-G0, G0 + 1):
        vals.append(g - (g * g * 3 + 7 * g) % 11 + 5 if g >= 0 else -((g * g + 5 * g) % 13))
    return sc.Target(all_list=vals, gmax=G0, tail_pos=lambda g: g, tail_neg=lambda g: 0)


def u4():
    R, G0 = 1 << 10, 1 << 8
    t = toy_target(G0)
    bad, n = [], 0
    wins = [('all', -(R - 1), R - 1), ('mid', -40, 40), ('hi', 32, R - 1), ('hi2', 300, 700), ('lo', -(R - 1), -33),
            ('lo2', -900, -200), ('cross', -300, 500), ('pt', 17, 17)]
    for H, w in ((32, 4), (64, 8), (32, 1)):
        for index in ('floor', 'mid'):
            for outside, C in (('clip', None), ('branch', 0), ('branch', 'row0'), ('excess', None)):
                if w == 1 and index == 'mid':
                    continue
                c = sc.Cand(f'toy-{H}-{w}-{index}-{outside}-{C}', H, w, index, outside, C=C)
                c.set_table(sc.exact_rows(H, w, t))
                f = sc.Finder(c, t, R)
                for nm, a, b in wins:
                    n += 1
                    got = f.window(a, b)
                    best = None
                    for g in range(a, b + 1):
                        v = abs(c.s_point(g) - t.at(g))
                        if best is None or v > best[0] or (v == best[0] and (abs(g), g < 0) < (abs(best[1]), best[1] < 0)):
                            best = (v, g)
                    if (got['max_abs_err'], got['at_gw']) != best:
                        bad.append(dict(cand=c.name, window=nm, finder=[got['max_abs_err'], got['at_gw']], naive=list(best)))
                # the segment builder against the point definition, the mean, the image bound, the tails
                n += 1
                sl = c.s_list(-G0, G0)
                if sl != [c.s_point(g) for g in range(-G0, G0 + 1)]:
                    bad.append(dict(cand=c.name, what='s_list != s_point'))
                m = f.mean(-20, 31)
                if m['sum'] != sum(c.s_point(g) - t.at(g) for g in range(-20, 32)):
                    bad.append(dict(cand=c.name, what='mean'))
                if f.image_bound() != max(abs(c.s_point(g)) for g in range(-(R - 1), R)):
                    bad.append(dict(cand=c.name, what='image bound'))
                if not all(v['affine'] for v in f.tail_checks.values()):
                    bad.append(dict(cand=c.name, what='tail not affine', tails=f.tail_checks))
    return dict(name='U4 worst-case finder (enumeration + tail ends) vs a naive loop over a whole toy class',
                toy_class='|gw| < 2^10, enumeration to 2^8, synthetic integer target', comparisons=n,
                mismatches=bad[:5], pass_=not bad)


# ---------------------------------------------------------------------------------------------- U5
def u5():
    path = sc.REPO / 'research' / 'operators' / 'qwen_m3' / 'bounds.py'
    spec = importlib.util.spec_from_file_location('bounds_main', path)
    b = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(b)
    main = {r['relation']: r for r in b.ROWS}
    mine = ledger.copied_rows(ledger.SILU_V1, 16, 4096)
    bad = []
    for r in mine:
        m = main.get(r['relation'])
        if m is None or m['bound'] != r['bound'] or m['below_2_63'] != r['below_2_63'] or m['control'] != r['control']:
            bad.append(dict(relation=r['relation'], mine=r['bound'], main=None if m is None else m['bound']))
    # PREREG Amendment 2: which rows of bounds.py contain the SiLU image bound is decided by
    # arithmetic. The source is evaluated in memory as it is and with SILU one larger; the file on
    # disk is not written. A row whose exact bound moves contains the bound.
    src = path.read_text()
    line = 'SILU = 32741'
    assert src.count(line) == 1
    ns0, ns1 = {'__name__': 'bounds_asis'}, {'__name__': 'bounds_silu_plus_1'}
    exec(compile(src, 'bounds.py (in memory, as is)', 'exec'), ns0)
    exec(compile(src.replace(line, 'SILU = 32742'), 'bounds.py (in memory, SILU + 1)', 'exec'), ns1)
    asis_equal = [r['bound'] for r in ns0['ROWS']] == [r['bound'] for r in b.ROWS]
    moved = [r0['relation'] for r0, r1 in zip(ns0['ROWS'], ns1['ROWS']) if r0['bound'] != r1['bound']]
    not_copied = sorted(set(moved) - {r['relation'] for r in mine})
    copied_not_moved = sorted({r['relation'] for r in mine} - set(moved))
    return dict(name='U5 copied ledger rows vs bounds.ROWS at S = 32,741', copied=len(mine), main_rows=len(b.ROWS),
                main_SILU=b.SILU, mismatches=bad, in_memory_copy_equals_import=asis_equal,
                main_rows_whose_bound_moves_with_SILU=moved, of_those_not_copied=not_copied,
                copied_rows_that_do_not_contain_the_image_bound=copied_not_moved,
                note='the SiLU key row contains the table shape, not the image bound; it is copied as well',
                pass_=not bad and b.SILU == ledger.SILU_V1 and asis_equal and not not_copied)


# ---------------------------------------------------------------------------------------------- U6
def u6():
    fmt = relation.Fmt(1 << 6, 3)
    H, w = 8, 4
    tab = [-3, -1, 2, 5]
    cases, bad, total = [], [], 0
    for index in ('floor', 'mid'):
        for outside, C in (('clip', None), ('excess', None), ('branch', 0), ('branch', 'row0')):
            c = sc.Cand(f'toy-{index}-{outside}-{C}', H, w, index, outside, C=C)
            c.set_table(tab)
            for variant in ('full', 'no_bits', 'no_R2'):
                acc, n_assign = relation.accepted_sets(fmt, c, variant)
                total += n_assign
                mism, larger, widest = 0, 0, 0
                for gw, got in acc.items():
                    want = relation.stated_set(fmt, c, gw, variant)
                    honest = c.s_point(gw)
                    if got != want or (variant == 'full' and got != {honest}):
                        mism += 1
                        if len(bad) < 5:
                            bad.append(dict(cand=c.name, variant=variant, gw=gw, enumerated=sorted(got)[:8], stated=sorted(want)[:8]))
                    if got != {honest}:
                        larger += 1
                    if got:
                        widest = max(widest, max(abs(x - honest) for x in got))
                    # the honest witness itself must be accepted in every variant
                    if relation.check(fmt, c, relation.honest_cells(fmt, c, gw), variant):
                        mism += 1
                        if len(bad) < 5:
                            bad.append(dict(cand=c.name, variant=variant, gw=gw, what='honest witness refused'))
                cases.append(dict(cand=c.name, variant=variant, assignments=n_assign, gw_values=len(acc), mismatches=mism,
                                  gw_with_a_set_other_than_the_honest_value=larger, largest_abs_s_minus_honest=widest))
    return dict(name='U6 relation model, exhaustive on a toy format',
                toy_format='class |gw| < 2^6, H = 2^3, w = 4 (rows -3, -1, 2, 5), two 3-bit limbs for p and for n',
                assignments_checked=total, cases=cases, first_mismatches=bad, pass_=not bad)


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else str(sc.HERE / 'unit_tests.json')
    t0 = time.time()
    points = set(range(0, 4097)) | {16 * i for i in range(0, 2049)}     # U2 and U3: the registered unit points only
    built = sc.build_target(1 << 15, want=points)
    res = dict(experiment='20261129-222-silu-repairs', what='unit tests U1 to U6, before the registered computation',
               T_decided_only_at='|gw| <= 4,096 and the grid 16 i, |gw| <= 2^15 (U2, U3), and the points of U1',
               undecided_among_those=built['undecided'],
               tests=[u1(), u2(built), u3(built), u4(), u5(), u6()])
    res['all_pass'] = all(t['pass_'] for t in res['tests']) and not built['undecided']
    res['wall_s_display'] = round(time.time() - t0, 1)
    open(out, 'w').write(json.dumps(res, indent=1) + '\n')
    print(json.dumps(dict(all_pass=res['all_pass'], tests={t['name'][:2]: t['pass_'] for t in res['tests']}, wall_s=res['wall_s_display'])))
    raise SystemExit(0 if res['all_pass'] else 1)


if __name__ == '__main__':
    main()
