#!/usr/bin/env python3
"""Exact SiLU target, candidate operators and the worst-case finder (issue #222, desk note).

Python integers and fractions.Fraction only. No float decides anything in this file.

T(gw) = RNE(2^12 silu(gw / 2^12)) = RNE(gw / (1 + exp(-gw / 4096))), as a rounding of the real number.

How T is decided (PREREG, Metric, Target):
  1. c = exp(-1/4096) is enclosed by two partial sums of its alternating Taylor series (the sum that
     ends on a negative term is below, the one that ends on a positive term is above), rounded
     outward to integers at scale Q = 2^192.
  2. E_g = exp(-g/4096) = c^g is enclosed by lo_g = floor(lo_(g-1) c_lo / Q) and
     hi_g = floor(hi_(g-1) c_hi / Q) + 1. Each step rounds outward, so lo_g / Q <= E_g <= hi_g / Q.
  3. silu at +g is g / (1 + E_g), at -g it is -g E_g / (1 + E_g). Both are monotone in E_g, so the
     enclosure of E_g gives one of the value. T is decided only if the whole closed enclosure lies
     strictly inside one rounding cell (k - 1/2, k + 1/2).
  4. Beyond G0 the tail lemma is used (tail_lemma_holds): T(g) = g and T(-g) = 0.
"""
import pathlib
import struct
from fractions import Fraction

QB = 192
Q = 1 << QB
F = 12
STEP_DEN = 1 << F            # gw is in units of 2^-12
RNG_CLASS = 1 << 23          # the range-checked class is |gw| < 2^23
G0 = 1 << 20                 # enumeration bound; beyond it the tail lemma
HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
PINNED = REPO / 'research' / 'operators' / 'qwen_ops' / 'tables' / 'silu-f12.i64le'


def c_enclosure(den=STEP_DEN, terms=40, q=Q):
    """Integers (c_lo, c_hi) with c_lo / q <= exp(-1/den) <= c_hi / q."""
    x = Fraction(1, den)
    term, s, partial = Fraction(1), Fraction(1), [Fraction(1)]
    for k in range(1, terms + 1):
        term = term * x / k
        s = s - term if k % 2 else s + term
        partial.append(s)
    below, above = partial[terms - 1], partial[terms]     # terms is even: index terms-1 ends on a minus
    assert terms % 2 == 0 and below < above
    c_lo = (below.numerator * q) // below.denominator
    c_hi = -((-above.numerator * q) // above.denominator)
    assert 0 < c_lo < c_hi <= q
    return c_lo, c_hi


def exp_enclosures(gmax, den=STEP_DEN, q=Q):
    """Yield (g, lo_g, hi_g) for g = 0..gmax with lo_g / q <= exp(-g/den) <= hi_g / q."""
    c_lo, c_hi = c_enclosure(den, q=q)
    lo = hi = q
    yield 0, lo, hi
    for g in range(1, gmax + 1):
        lo = lo * c_lo // q
        hi = hi * c_hi // q + 1
        yield g, lo, hi


def decide(an, ad, bn, bd):
    """The closed interval [an/ad, bn/bd] (ad, bd > 0). Returns k if every real in it rounds to k
    with no tie possible, i.e. k - 1/2 < an/ad and bn/bd < k + 1/2. Otherwise None."""
    k1, r1 = divmod(2 * an + ad, 2 * ad)
    k2 = (2 * bn + bd) // (2 * bd)
    if k1 == k2 and r1 != 0:
        return k1
    return None


def silu_pair(g, lo, hi, q=Q):
    """(T(+g), T(-g)) from an enclosure lo/q <= exp(-g/4096) <= hi/q; None where undecided."""
    if g == 0:
        return 0, 0
    pos = decide(g * q, q + hi, g * q, q + lo)            # g / (1 + E), decreasing in E
    neg = decide(-g * hi, q + hi, -g * lo, q + lo)        # -g E / (1 + E), decreasing in E
    return pos, neg


def build_target(gmax=G0, want=None):
    """Returns dict(pos=[T(0..gmax)], neg=[T(-0..-gmax)], undecided=[...], tail=...).
    want: if given, T is decided only at |gw| in that set (the unit tests' registered points);
    every other entry stays None."""
    fill = 0 if want is None else None
    pos, neg, undecided = [fill] * (gmax + 1), [fill] * (gmax + 1), []
    last = None
    for g, lo, hi in exp_enclosures(gmax):
        last = (g, lo, hi)
        if want is not None and g not in want:
            continue
        p, n = silu_pair(g, lo, hi)
        if p is None:
            undecided.append(g)
        else:
            pos[g] = p
        if n is None:
            undecided.append(-g)
        else:
            neg[g] = n
    return dict(pos=pos, neg=neg, undecided=undecided, tail=tail_lemma(last), gmax=gmax)


def tail_lemma(last, q=Q):
    """g exp(-g/4096) is decreasing for g > 4096 (its derivative is (1 - g/4096) exp(-g/4096) < 0).
    If G0 > 4096 and G0 hi_G0 / q < 1/2 then for every g >= G0: 0 < g - silu(g) < g E_g < 1/2 and
    -1/2 < silu(-g) < 0, so T(g) = g and T(-g) = 0. Checked as exact integer comparisons."""
    g, lo, hi = last
    return dict(G0=g, G0_above_4096=g > STEP_DEN, hi_G0=hi, two_G0_hi_below_q=2 * g * hi < q,
                holds=g > STEP_DEN and 2 * g * hi < q)


class Target:
    """T on the whole class: a list on [-G0, G0] and the tail lemma beyond."""

    def __init__(self, built=None, all_list=None, gmax=None, tail_pos=None, tail_neg=None):
        if built is not None:
            assert not built['undecided'], built['undecided'][:10]
            assert built['tail']['holds']
            gmax = built['gmax']
            all_list = built['neg'][:0:-1] + built['pos']
            tail_pos, tail_neg = (lambda g: g), (lambda g: 0)
        self.G0, self.all, self.tail_pos, self.tail_neg = gmax, all_list, tail_pos, tail_neg
        assert len(self.all) == 2 * gmax + 1

    def at(self, gw):
        if -self.G0 <= gw <= self.G0:
            return self.all[gw + self.G0]
        return self.tail_pos(gw) if gw > 0 else self.tail_neg(gw)


def pinned_rows():
    return list(struct.unpack('<4096q', PINNED.read_bytes()))


# ----------------------------------------------------------------------------------------------
# Candidates
# ----------------------------------------------------------------------------------------------
class Cand:
    def __init__(self, name, H, w, index, outside, C=None, item=''):
        assert index in ('floor', 'mid') and outside in ('clip', 'branch', 'excess')
        assert (2 * H) % w == 0
        self.name, self.H, self.w, self.index, self.outside, self.C, self.item = name, H, w, index, outside, C, item
        self.N = 2 * H // w
        self.off = w // 2 if index == 'mid' else 0
        self.tab = None

    def set_table(self, tab):
        assert len(tab) == self.N
        self.tab = tab
        self.Cval = (tab[0] if self.C == 'row0' else self.C) if self.outside == 'branch' else None
        # R5 constants of PREREG Amendment 1
        self.Khi = self.H - 1 - self.off - tab[-1] if self.outside == 'branch' else 0
        self.Klo = self.Cval - tab[0] if self.outside == 'branch' else 0

    def lo_edge(self):       # smallest gw inside the table range
        return -self.H - self.off

    def hi_edge(self):       # largest gw inside the table range
        return self.H - self.off - 1

    def s_point(self, gw):
        """The registered function, one point, straight from the definition."""
        v = gw + self.off
        if -self.H <= v < self.H:
            return self.tab[v // self.w + self.N // 2]
        if v >= self.H:
            if self.outside == 'clip':
                return self.tab[-1]
            if self.outside == 'branch':
                return gw
            return self.tab[-1] + (v - (self.H - 1))
        if self.outside == 'branch':
            return self.Cval
        return self.tab[0]

    def s_list(self, a, b):
        """s for every integer gw in [a, b], built by segments. Needs a <= lo_edge, b >= hi_edge."""
        lo, hi = self.lo_edge(), self.hi_edge()
        assert a <= lo and b >= hi
        below = [self.Cval if self.outside == 'branch' else self.tab[0]] * (lo - a)
        w = self.w
        inside = [t for t in self.tab for _ in range(w)] if w > 1 else list(self.tab)
        if self.outside == 'clip':
            above = [self.tab[-1]] * (b - hi)
        elif self.outside == 'branch':
            above = list(range(hi + 1, b + 1))
        else:
            k = self.tab[-1] + self.off - (self.H - 1)
            above = list(range(hi + 1 + k, b + 1 + k))
        out = below + inside + above
        assert len(out) == b - a + 1
        return out

    def describe(self):
        return dict(name=self.name, H=self.H, w=self.w, rows=self.N, index=self.index, offset=self.off,
                    outside=self.outside, C=self.Cval, Khi=self.Khi, Klo=self.Klo, item=self.item,
                    table_range=[self.lo_edge(), self.hi_edge()])


def registered_candidates():
    H15, H16, H17, H18 = 1 << 15, 1 << 16, 1 << 17, 1 << 18
    return [
        Cand('v1', H15, 16, 'floor', 'clip', item='baseline'),
        Cand('a', H15, 16, 'mid', 'clip', item='(a)'),
        Cand('b9f', H15, 8, 'floor', 'clip', item='(b)'),
        Cand('b9m', H15, 8, 'mid', 'clip', item='(b)'),
        Cand('b10f', H15, 4, 'floor', 'clip', item='(b)'),
        Cand('b10m', H15, 4, 'mid', 'clip', item='(b)'),
        Cand('b12', H15, 1, 'floor', 'clip', item='(b), limit case'),
        Cand('c16f', H16, 16, 'floor', 'clip', item='(c)'),
        Cand('c16m', H16, 16, 'mid', 'clip', item='(c)'),
        Cand('c32f', H17, 16, 'floor', 'clip', item='(c)'),
        Cand('c32m', H17, 16, 'mid', 'clip', item='(c)'),
        Cand('c64f', H18, 16, 'floor', 'clip', item='(c)'),
        Cand('c64m', H18, 16, 'mid', 'clip', item='(c)'),
        Cand('d0', H15, 16, 'floor', 'branch', C=0, item='(d)'),
        Cand('d1', H15, 16, 'floor', 'branch', C='row0', item='(d)'),
        Cand('e1', H15, 16, 'mid', 'branch', C=0, item='(e) = a + d'),
        Cand('e2', H16, 16, 'mid', 'branch', C=0, item='(e) = a + c + d'),
        Cand('e3', H15, 4, 'mid', 'branch', C=0, item='(e) = a + b + d'),
        Cand('e4', H16, 4, 'mid', 'branch', C=0, item='(e) = a + b + c + d'),
        Cand('e5', H15, 16, 'floor', 'excess', item='(e), no selector bit'),
        Cand('e6', H15, 16, 'mid', 'excess', item='(e), no selector bit (Amendment 1)'),
        Cand('e7', H16, 16, 'mid', 'excess', item='(e), no selector bit (Amendment 1)'),
    ]


def exact_rows(H, w, target):
    N = 2 * H // w
    return [target.at(w * (i - N // 2)) for i in range(N)]


# ----------------------------------------------------------------------------------------------
# Worst-case finder: enumeration on [-G0, G0], both ends of each tail beyond
# ----------------------------------------------------------------------------------------------
class Finder:
    def __init__(self, cand, target, R):
        """R: the class is |gw| < R."""
        self.c, self.t, self.R, self.G0 = cand, target, R, target.G0
        G0 = self.G0
        s = cand.s_list(-G0, G0)
        self.err = [x - y for x, y in zip(s, target.all)]
        self.abs = list(map(abs, self.err))
        self.rev = self.abs[::-1]
        self.smax_enum = max(map(abs, s))
        self.tail_checks = self._tail_checks()

    def _e(self, gw):
        return self.c.s_point(gw) - self.t.at(gw)

    def _tail_checks(self):
        """s - T must be affine on each tail: three points collinear, and unit steps equal at both ends."""
        out = {}
        for name, a, b in (('high', self.G0 + 1, self.R - 1), ('low', -(self.R - 1), -(self.G0 + 1))):
            if a > b:
                out[name] = dict(empty=True, affine=True)
                continue
            m = (a + b) // 2
            ea, em, eb = self._e(a), self._e(m), self._e(b)
            collinear = (em - ea) * (b - a) == (eb - ea) * (m - a)
            steps = (b - a < 1) or (self._e(a + 1) - ea == eb - self._e(b - 1))
            out[name] = dict(a=a, b=b, e_a=ea, e_mid=em, e_b=eb, affine=bool(collinear and steps))
        return out

    def window(self, a, b):
        """max |s - T| over the integers of [a, b] (inside the class), the smallest |gw| attaining it,
        and what decided it."""
        a, b = max(a, -(self.R - 1)), min(b, self.R - 1)
        if a > b:
            return dict(a=a, b=b, empty=True)
        G0, best, how = self.G0, None, []
        ea, eb = max(a, -G0), min(b, G0)
        if ea <= eb:
            i, j = ea + G0, eb + G0 + 1
            m = max(self.abs[i:j])
            cands, n = [], len(self.abs)
            if eb >= 0:                      # first hit going up from max(ea, 0)
                try:
                    cands.append(self.abs.index(m, max(i, G0), j) - G0)
                except ValueError:
                    pass
            if ea < 0:                       # first hit going down from min(eb, -1)
                jj = min(j, G0)
                try:
                    cands.append(n - 1 - self.rev.index(m, n - jj, n - i) - G0)
                except ValueError:
                    pass
            gw = min(cands, key=lambda z: (abs(z), z < 0))
            best = (m, gw)
            how.append('enumeration')
        for ta, tb in ((max(a, G0 + 1), b), (a, min(b, -(G0 + 1)))):
            if ta <= tb:
                how.append('tail ends (proof)')
                for g in sorted({ta, tb}, key=abs):
                    v = abs(self._e(g))
                    if best is None or v > best[0] or (v == best[0] and abs(g) < abs(best[1])):
                        best = (v, g)
        return dict(a=a, b=b, max_abs_err=best[0], at_gw=best[1], err_there=self._e(best[1]),
                    decided_by=' + '.join(how))

    def mean(self, a, b):
        """Exact mean of s - T over the integers of [a, b], inside the enumeration."""
        assert -self.G0 <= a <= b <= self.G0
        tot = sum(self.err[a + self.G0:b + self.G0 + 1])
        fr = Fraction(tot, b - a + 1)
        return dict(a=a, b=b, sum=tot, count=b - a + 1, mean_exact=f'{fr.numerator}/{fr.denominator}',
                    mean_display=fmt_fraction(fr, 4))

    def image_bound(self):
        """max |s| over the class: enumeration, and the two outer ends (|s| is convex on each tail)."""
        ends = [abs(self.c.s_point(g)) for g in (self.R - 1, -(self.R - 1), self.G0 + 1, -(self.G0 + 1))
                if abs(g) < self.R and abs(g) > self.G0]
        return max([self.smax_enum] + ends)


def fmt_fraction(fr, places):
    """Decimal string of a Fraction, truncated toward zero at `places`, by integer arithmetic."""
    sign = '-' if fr < 0 else ''
    n, d = abs(fr.numerator), fr.denominator
    whole, rem = divmod(n, d)
    frac = rem * 10 ** places // d
    return f'{sign}{whole}.{frac:0{places}d}'


def std_windows(R=RNG_CLASS):
    return [('[-2^15, 2^15)', -(1 << 15), (1 << 15) - 1), ('[2^15, 2^18)', 1 << 15, (1 << 18) - 1),
            ('[2^18, 2^23)', 1 << 18, R - 1), ('[-2^18, -2^15)', -(1 << 18), -(1 << 15) - 1),
            ('(-2^23, -2^18)', -(R - 1), -(1 << 18) - 1), ('[2^15, 2^23)', 1 << 15, R - 1),
            ('whole class', -(R - 1), R - 1)]
