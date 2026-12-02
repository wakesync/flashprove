#!/usr/bin/env python3
"""The registered computation of the SiLU-stage repair note (issue #222): Q1 to Q5, statement cost,
ledger rows and the relation cases, for every registered candidate. Exact integers and Fractions.

usage: python3 compute.py <out.json> [--table out.md] [--toy]

--toy runs the same code on a toy class (|gw| < 2^10, enumeration to 2^8, a synthetic integer target,
scaled candidates). It is the debug fixture named in the PREREG and evaluates no SiLU value.
The output has no timestamp and no host data, so two runs must be byte-identical.
"""
import importlib.util
import json
import math
import sys

import ledger
import relation
import silu_core as sc
from fractions import Fraction


def load_count_m3():
    path = sc.REPO / 'research' / 'operators' / 'qwen_m3' / 'count_m3.py'
    spec = importlib.util.spec_from_file_location('count_m3_main', path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


# Per hidden unit, added to the arm-B lowering of count_m3.mlp_statement (PREREG Amendment 1).
#   table only   the statement on main: the lookup rejects a key outside the domain. Nothing added.
#   clip/excess  p0, p1, n0, n1 (4 keys); one gate c (n - p) with two input ties; R2. R1 and R5
#                replace the key relation and the s tie (more terms, no new relation).
#   branch       as above with two gates (A p and B n, four ties), and bh, bl each a key with a
#                complement key and one relation.
#   h exact      h + 2^23 = lo + 2^12 hi: the range cell h becomes 2 keys and one relation.
LOWERING_COST = {
    'table only (rejects outside the domain, as on main)': dict(keys=0, gate_columns=0, relations=0, range_cells=0),
    'clip': dict(keys=4, gate_columns=1, relations=3, range_cells=0),
    'excess': dict(keys=4, gate_columns=1, relations=3, range_cells=0),
    'branch': dict(keys=8, gate_columns=2, relations=7, range_cells=0),
}
H_EXACT_COST = dict(keys=2, gate_columns=0, relations=1, range_cells=-1)


def statement_counts(m3):
    """Per-unit base counts through count_m3's own functions, and the whole M3a-MLP statement at
    T = 16 for each lowering (layout and log length by count_model.layout, unchanged)."""
    cm = m3.cm
    c = cm.C('B'); c.fpairs = 0
    c.rcell(2); m3.vrem(c, 2); m3.flookup(c, 1); c.col(1); c.rel(2, 2); c.rcell(1); r = c.rem(12, 1); c.rel(2 + r, 1)
    base_unit = dict(function_lookups=c.fpairs, range_cells=c.rcells, keys=c.keys, gate_columns=c.cols, relations=c.rels)
    f = m3.Q['f']

    def make(extra, h_exact):
        def mk(arm, T):
            s = m3.mlp_statement(arm, T)
            n = f * T
            e = dict(extra)
            if h_exact:
                e = {k: e[k] + H_EXACT_COST[k] for k in e}
            s.key(e['keys'] * n); s.col(e['gate_columns'] * n); s.rel(3, e['relations'] * n); s.rcells += e['range_cells'] * n
            return s
        return mk

    out = {}
    for name, extra in LOWERING_COST.items():
        for h_exact in (False, True):
            mk = make(extra, h_exact)
            s16 = m3.summarize(mk('B', 16), 'B', 16)
            out[name + (' + h exact [-2^23, 2^23)' if h_exact else '')] = dict(
                per_unit_added=({k: extra[k] + (H_EXACT_COST[k] if h_exact else 0) for k in extra}),
                T16=dict(gate_columns=s16['gate_columns'], range_cells=s16['range_cells'], lkp_keys=s16['lkp_keys'],
                         relations=s16['relations'], laid_columns=s16['laid_columns'], log_length=s16['log_length'],
                         fits_log22=s16['fits_log22']),
                largest_T_that_fits_log22=m3.max_T(mk, 'B'))
    return dict(source='research/operators/qwen_m3/count_m3.py imported unchanged (mlp_statement, vrem, flookup, summarize, max_T)',
                hidden_units=f, base_per_hidden_unit=base_unit, statements=out,
                note='counted from the lowering written in the note, nothing built; added relations are counted at 3 terms each '
                     '(count_m3 calls its term totals provisional); the public table rows are listed per candidate, they are not in the layout')


def honest_gw_from_main():
    """Largest |gw| recorded in the committed range files of the integer MLP runs (magnitudes only)."""
    base = sc.REPO / 'experiments' / '20261112-132-int-mlp-e2e'
    out = []
    for rel in ('runs/ranges-abl.jsonl', 'runs-resume150b/runs/ranges-abl.jsonl'):
        best, n_rows, n18, n23, layers = None, 0, 0, 0, set()
        for line in (base / rel).read_text().splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            layers.add(row['layer'])
            for path, prompts in row['paths'].items():
                for prompt, st in prompts.items():
                    if not isinstance(st, dict) or 'gw' not in st:
                        continue
                    n_rows += 1
                    n18 += st.get('n_gw_ge_2e18', 0); n23 += st.get('n_gw_ge_2e23', 0)
                    g = st['gw']
                    assert float(g).is_integer()
                    if best is None or g > best[0]:
                        best = (int(g), row['layer'], path, prompt)
        out.append(dict(file='experiments/20261112-132-int-mlp-e2e/' + rel, range_rows=n_rows, layers=[min(layers), max(layers)],
                        max_abs_gw=best[0], at_layer=best[1], path=best[2], prompt=best[3],
                        entries_gw_ge_2e18=n18, entries_gw_ge_2e23=n23))
    return out


def relation_cases(cands, gw_honest, fmt=relation.REAL, g_in=1000, g_far=100000, big=5000):
    """Hostile and honest-completeness cases, each one explicit cell assignment. Real format by
    default; the toy mode passes a toy format and toy probe values."""
    out = []
    for c in cands:
        K = 1 << fmt.L
        hi, lo = c.hi_edge(), c.lo_edge()
        cases = []

        def honest(tag, gw):
            cells = relation.honest_cells(fmt, c, gw)
            cases.append((tag, 'accept', cells, c.s_point(gw) if abs(gw) < fmt.R else None))

        def hostile(tag, gw, **change):
            """The honest cells for gw with some cells changed. Unless the case changes s itself, s is
            then set to what R5 gives on the changed cells, so that R5 holds and the refusal has to
            come from a class, the lookup, R1 or R2."""
            cells = relation.honest_cells(fmt, c, gw)
            cells.update(change)
            if 's' not in change:
                p = cells['p0'] + K * cells['p1'] + cells['bh']
                cells['s'] = (cells['y'] if c.outside == 'clip' else cells['y'] + p if c.outside == 'excess'
                              else cells['y'] + p + c.Khi * cells['bh'] + c.Klo * cells['bl'])
            cases.append((tag, 'refuse', cells, None))

        for tag, gw in (('honest: last key inside the table range', hi), ('honest: first key above the table range', hi + 1),
                        ('honest: first key inside the table range', lo), ('honest: first key below the table range', lo - 1),
                        ('honest: largest gw of the committed range files, positive', gw_honest),
                        ('honest: largest gw of the committed range files, negative', -gw_honest),
                        ('honest: class edge 2^23 - 1', fmt.R - 1), ('honest: class edge -(2^23 - 1)', -(fmt.R - 1)),
                        ('honest: gw = 0', 0)):
            honest(tag, gw)
        hostile('gw = 2^23, outside the range class', fmt.R)
        cl = g_in + c.off - 1                       # c one lower than the honest c at g_in
        hostile('s off by one', g_in, s=c.s_point(g_in) + 1)
        hostile('in range, selector claims above: c one lower, p = 1, bh = 1 (R1 holds)', g_in,
                r=cl % c.w, idx=cl // c.w + c.N // 2, y=c.tab[cl // c.w + c.N // 2], p0=0, bh=1)
        hostile('in range, excess without the bit: c one lower, p0 = 1 (R1 holds)', g_in,
                r=cl % c.w, idx=cl // c.w + c.N // 2, y=c.tab[cl // c.w + c.N // 2], p0=1)
        hostile('last key in range, selector claims above: c = cmax - 1, p = 1, bh = 1', hi,
                r=(c.H - 2) % c.w, idx=(c.H - 2) // c.w + c.N // 2, y=c.tab[(c.H - 2) // c.w + c.N // 2], p0=0, bh=1)
        hostile('first key above, selector says in range: idx = N (no such row)', hi + 1, idx=c.N, r=0, p0=0, p1=0, bh=0)
        hostile('first key above, bit flipped against the excess', hi + 1,
                **(dict(bh=0, p0=1) if c.outside == 'branch' else dict(bh=1, p0=0)))
        hostile('first key below, bit flipped against the excess', lo - 1,
                **(dict(bl=0, n0=1) if c.outside == 'branch' else dict(bl=1, n0=0)))
        hostile('far above, selector says in range: c = 0, p = gw + off', g_far, idx=c.N // 2, r=0, y=c.tab[c.N // 2],
                p0=(g_far + c.off) % K, p1=(g_far + c.off) // K, bh=0)
        hostile('excess limb outside its key class: the whole excess %d in the low limb, p1 = 0 (R1 holds)' % big, hi + big,
                p0=big - (1 if c.outside == 'branch' else 0), p1=0)
        hostile('both excesses non-zero above: p and n each one larger', hi + 10, p0=relation.honest_cells(fmt, c, hi + 10)['p0'] + 1, n0=1)
        hostile('table value from another row', g_in, y=c.tab[(g_in + c.off) // c.w + c.N // 2 + 1] + 12345)
        rows = []
        for tag, expect, cells, want_s in cases:
            bad = relation.check(fmt, c, cells, 'full')
            got = 'refuse' if bad else 'accept'
            ok = got == expect and (expect == 'refuse' or cells['s'] == want_s)
            rows.append(dict(case=tag, cells=cells, expected=expect, got=got, refused_by=bad,
                             registered_s=want_s, ok=ok))
        out.append(dict(candidate=c.name, outside=c.outside, cases=rows, all_ok=all(r['ok'] for r in rows),
                        n_accept=sum(r['expected'] == 'accept' for r in rows), n_refuse=sum(r['expected'] == 'refuse' for r in rows)))
    return out


def unbound_statements(c, R, fmt=relation.REAL, g_far=100000):
    """What the relation accepts when a binding relation is removed, as sets."""
    probes = [0, c.hi_edge(), c.hi_edge() + 1, g_far, R - 1, c.lo_edge() - 1, -(R - 1)]
    no_bits, no_r2 = [], []
    for gw in probes:
        honest = c.s_point(gw)
        st = sorted(relation.stated_set(fmt, c, gw, 'no_bits'))
        no_bits.append(dict(gw=gw, honest_s=honest, accepted_s=st, largest_abs_dev=max(abs(x - honest) for x in st)))
        lo, hi = relation.no_R2_extremes(fmt, c, gw)
        no_r2.append(dict(gw=gw, honest_s=honest, smallest_accepted_s=lo, largest_accepted_s=hi,
                          largest_abs_dev=max(abs(lo - honest), abs(hi - honest))))
    # the multiplexer form of the issue, in words: s is the table value, gw or C, chosen by a selector
    # that no relation ties to gw. For gw above the range the set contains C; below it, gw.
    C = c.Cval if c.outside == 'branch' else None
    mux = None
    if c.outside == 'branch':
        mux = dict(form='s in {table value (only if the key is in the table range), gw, C}, selector tied to nothing',
                   at_class_edge_positive=dict(gw=R - 1, honest_s=R - 1, also_accepted=C, abs_dev=abs(R - 1 - C)),
                   at_class_edge_negative=dict(gw=-(R - 1), honest_s=C, also_accepted=-(R - 1), abs_dev=abs(-(R - 1) - C)),
                   in_range_example=dict(gw=-c.H, honest_s=c.tab[0] if c.off == 0 else c.s_point(-c.H), also_accepted=[-c.H, C]))
    return dict(without_the_bit_terms_of_R2=no_bits, without_R2=no_r2, multiplexer_form_unbound=mux,
                note='sets computed from the definitions (relation.stated_set, relation.no_R2_extremes); '
                     'the first is checked exhaustively against a witness search on the toy format in U6')


def run(toy):
    if toy:
        import unit_tests
        R, A, B = 1 << 10, 32, 128
        target = unit_tests.toy_target(1 << 8)
        tinfo = dict(toy=True, note='synthetic integer target, not SiLU')
        cands = [sc.Cand('toy-v1', 32, 4, 'floor', 'clip'), sc.Cand('toy-a', 32, 4, 'mid', 'clip'),
                 sc.Cand('toy-c', 64, 4, 'mid', 'clip'), sc.Cand('toy-d0', 32, 4, 'floor', 'branch', C=0),
                 sc.Cand('toy-d1', 32, 4, 'floor', 'branch', C='row0'), sc.Cand('toy-e5', 32, 4, 'floor', 'excess'),
                 sc.Cand('toy-e6', 32, 4, 'mid', 'excess')]
        for c in cands:
            c.set_table(sc.exact_rows(c.H, c.w, target))
        honest_files, gw_honest = [], 500
        pinned_diff = None
    else:
        R, A, B = sc.RNG_CLASS, 1 << 15, 1 << 18
        built = sc.build_target(sc.G0)
        tinfo = dict(toy=False, scale_bits=sc.QB, enumerated_to=sc.G0, undecided=built['undecided'][:20],
                     n_undecided=len(built['undecided']),
                     tail_lemma={k: (str(v) if k == 'hi_G0' else v) for k, v in built['tail'].items()})
        if built['undecided'] or not built['tail']['holds']:
            return dict(target=tinfo, stopped='the exact target is not decided at this precision; no candidate evaluated')
        target = sc.Target(built)
        tinfo['T_min'] = min(target.all)
        tinfo['T_min_at'] = target.all.index(min(target.all)) - sc.G0
        tinfo['T_at'] = {str(g): target.at(g) for g in (-(1 << 15), -(1 << 15) - 1, (1 << 15) - 16, (1 << 15) - 1, 1 << 15,
                                                       -(1 << 16), 1 << 16, -(1 << 17), 1 << 17, -(1 << 18), 1 << 18)}
        # the smallest g from which T(g) = g and T(-g) = 0 hold all the way up to the enumeration bound
        g_id = sc.G0
        while g_id > 0 and target.at(g_id - 1) == g_id - 1:
            g_id -= 1
        g_z = sc.G0
        while g_z > 0 and target.at(-(g_z - 1)) == 0:
            g_z -= 1
        tinfo['T_is_identity_from'] = g_id
        tinfo['T_is_zero_from_minus'] = g_z
        cands = sc.registered_candidates()
        pinned = sc.pinned_rows()
        pinned_diff = 0
        for c in cands:
            rows = sc.exact_rows(c.H, c.w, target)
            if (c.H, c.w) == (1 << 15, 16):
                pinned_diff = sum(1 for x, y in zip(pinned, rows) if x != y)
                rows = pinned
            c.set_table(rows)
        honest_files = honest_gw_from_main()
        gw_honest = max(h['max_abs_gw'] for h in honest_files)

    wins = [(f'[-{A}, {A})', -A, A - 1), (f'[{A}, {B})', A, B - 1), (f'[{B}, {R})', B, R - 1),
            (f'[-{B}, -{A})', -B, -A - 1), (f'(-{R}, -{B})', -(R - 1), -B - 1), (f'[{A}, {R})', A, R - 1),
            ('whole class', -(R - 1), R - 1)]
    res = []
    for c in cands:
        f = sc.Finder(c, target, R)
        w = {name: f.window(a, b) for name, a, b in wins}
        own = dict(table_range=f.window(c.lo_edge(), c.hi_edge()), above=f.window(c.hi_edge() + 1, R - 1),
                   below=f.window(-(R - 1), c.lo_edge() - 1))
        sig = f.err[-A + f.G0:A + f.G0]
        means = dict(in_domain=f.mean(-A, A - 1), non_negative=f.mean(0, A - 1))
        q4 = [dict(gw=g, s=c.s_point(g), T=target.at(g), err=c.s_point(g) - target.at(g)) for g in (gw_honest, -gw_honest)]
        Tmax = max(map(abs, c.tab))
        S_img = f.image_bound()
        low_rows, S_edge = ledger.lowering_rows(c.H, c.w, c.N, c.off, Tmax, c.Khi, c.Klo, c.outside)
        copied = ledger.copied_rows(S_edge, c.w, c.N)
        mlp_rows = [r for r in copied if 'mlp' in r['use']] + low_rows
        shared_rows = [r for r in copied if 'shared' in r['use']] + low_rows
        hb = ledger.h_needed_bits(S_edge)
        h_alt = ledger.h_rows(S_edge, 23) + ledger.h_rows(S_edge, hb)
        e_hi = w[f'[{A}, {R})']['max_abs_err']
        item1 = e_hi <= 32
        item2_rows = ledger.verdict(mlp_rows)['all_below_2_63']
        item2_h = all(r['below_2_63'] for r in h_alt)
        item2 = item2_rows and item2_h
        # descriptive (PREREG Amendment 3): the same copied rows at the exact image S_img, i.e. with |s|
        # bounded as IMPLIED by R1, R2 and R5 holding over the integers, the way bounds.py bounds k and q
        cp_img = ledger.copied_rows(S_img, c.w, c.N)
        implied = dict(S=S_img, mlp_use=ledger.verdict([r for r in cp_img if 'mlp' in r['use']] + low_rows),
                       shared_use=ledger.verdict([r for r in cp_img if 'shared' in r['use']] + low_rows),
                       shared_rows=[dict(relation=r['relation'], log2=r['log2'], below_2_63=r['below_2_63'])
                                    for r in cp_img if 'shared' in r['use']])
        res.append(dict(
            candidate=c.describe(), image_bound_exact=S_img, table_max_abs=Tmax, S_edge_used_in_ledger=S_edge,
            ledger_at_exact_image_descriptive=implied,
            tails_affine={k: v['affine'] for k, v in f.tail_checks.items()},
            windows=w, own_ranges=own, signed_extremes_in_domain=dict(max=max(sig), min=min(sig)),
            means=means, at_largest_honest_gw=q4,
            ledger=dict(mlp_use=dict(rows=mlp_rows, verdict=ledger.verdict(mlp_rows)),
                        shared_use=dict(rows=shared_rows, verdict=ledger.verdict(shared_rows)),
                        h=dict(bits_needed_for_every_floor_s_u=hb, largest_B_with_down_below_2_63=ledger.largest_B_down(),
                               rows_h_exact_23_and_needed=h_alt,
                               note='h as a range cell proves |h| < 2^23 only; honest h must then be below the range '
                                    'check\'s honest bound. An exact class of B bits has no such gap.')),
            lowering=c.outside,
            threshold=dict(item1_high_side_max_le_32=item1, high_side_max=e_hi, item2_mlp_rows_below_2_63=item2,
                           item2_copied_and_lowering_rows=item2_rows, item2_h_class_rows=item2_h,
                           item3_selector_bound=('by the argument in RESULTS.md, U6 and the relation cases'
                                                 if c.outside in ('branch', 'excess') else 'no selector (clip)'))))
        del f
    out = dict(experiment='20261129-222-silu-repairs', class_='|gw| < %d' % R, target=tinfo,
               pinned_v1_rows_differing_from_exact=pinned_diff, honest_gw_files=honest_files, largest_honest_gw=gw_honest,
               candidates=res)
    by = {c.name: c for c in cands}
    rc = [by[n] for n in (('toy-d0', 'toy-e5') if toy else ('d0', 'e5'))]
    if not toy:
        out['relation_cases'] = relation_cases(rc, gw_honest)
        out['unbound'] = {c.name: unbound_statements(c, R) for c in rc + [by['d1'], by['e1']]}
    else:
        tf = relation.Fmt(R, 6)                    # toy: two 6-bit limbs
        out['relation_cases'] = relation_cases(rc, gw_honest, fmt=tf, g_in=10, g_far=300, big=70)
        out['unbound'] = {c.name: unbound_statements(c, R, fmt=tf, g_far=300) for c in rc + [by['toy-d1']]}
    out['statement_cost'] = statement_counts(load_count_m3())
    return out


def table_md(out):
    L = ['| candidate | rows | index | outside | max err in [-2^15, 2^15) | max err in [2^15, 2^23) | max err below -2^15 | max err, whole class (at gw) | mean err, [-2^15, 2^15) | image bound in ledger (log2) | MLP rows < 2^63 (worst log2) | shared rows < 2^63 (worst log2, failing) | item 1 |',
         '|---|---|---|---|---|---|---|---|---|---|---|---|---|']
    for r in out['candidates']:
        c, w = r['candidate'], r['windows']
        k = list(w)
        lowmax = max(w[k[3]]['max_abs_err'], w[k[4]]['max_abs_err'])
        mv, sv = r['ledger']['mlp_use']['verdict'], r['ledger']['shared_use']['verdict']
        L.append('| %s | %d | %s | %s | %d | %d | %d | %d (%d) | %s | %d (%.3f) | %s (%.3f) | %s (%.3f%s) | %s |' % (
            c['name'], c['rows'], c['index'], c['outside'] + ('' if c['C'] is None else '(%d)' % c['C']),
            w[k[0]]['max_abs_err'], w[k[5]]['max_abs_err'], lowmax, w[k[6]]['max_abs_err'], w[k[6]]['at_gw'],
            r['means']['in_domain']['mean_display'], r['S_edge_used_in_ledger'], math.log2(r['S_edge_used_in_ledger']),
            'yes' if mv['all_below_2_63'] else 'NO', mv['worst_log2'],
            'yes' if sv['all_below_2_63'] else 'NO', sv['worst_log2'], '' if sv['all_below_2_63'] else '; ' + str(len(sv['failing'])) + ' row(s)',
            'yes' if r['threshold']['item1_high_side_max_le_32'] else 'no'))
    return '\n'.join(L) + '\n'


def main():
    args = sys.argv[1:]
    toy = '--toy' in args
    table = args[args.index('--table') + 1] if '--table' in args else None
    out = run(toy)
    open(args[0], 'w').write(json.dumps(out, indent=1) + '\n')
    if table and 'candidates' in out and not toy:      # the table's headings name the real windows
        open(table, 'w').write(table_md(out))
    print(json.dumps(dict(toy=toy, candidates=len(out.get('candidates', [])), stopped=out.get('stopped'),
                          relation_cases_ok=[r['all_ok'] for r in out.get('relation_cases', [])])))


if __name__ == '__main__':
    main()
