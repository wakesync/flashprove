#!/usr/bin/env python3
"""A model of the SiLU-stage relation of PREREG Amendment 1, as a predicate on cells (issue #222).

This is not a prover, a verifier or a proof. `check(fmt, cand, cells, variant)` answers one
question: do these cell values satisfy these relations and classes? It returns the list of checks
that refuse them (empty = accepted).

Cells: gw, idx, y, r, p0, p1, n0, n1, bh, bl, s.
Classes: |gw| < R (range cell); (idx, y) a row of the public table; 0 <= r < w; p0, p1, n0, n1 in
[0, 2^L) (keys); bh, bl in {0, 1} (a key and its complement), and 0 unless the candidate is a branch.
Derived: c = w (idx - N/2) + r;  p = p0 + 2^L p1 + bh;  n = n0 + 2^L n1 + bl.
R1: gw + off = c + p - n.
R2: branch:       (cmax - c + 1 - bh) p + (c - cmin + 1 - bl) n = 0
    clip, excess: (cmax - c) p + (c - cmin) n = 0
R5: clip s = y; excess s = y + p; branch s = y + p + Khi bh + Klo bl.

Variants (what is removed, for the "selector not bound" statements):
  full      everything
  no_bits   branch only: R2 without its two (1 - b) terms, i.e. the clip/excess R2
  no_R2     R2 removed
"""


class Fmt:
    def __init__(self, R, L):
        self.R, self.L = R, L          # class |gw| < R; key limbs of L bits


REAL = Fmt(1 << 23, 12)


def check(fmt, cand, cells, variant='full'):
    gw, idx, y, r = cells['gw'], cells['idx'], cells['y'], cells['r']
    p0, p1, n0, n1, bh, bl, s = (cells[k] for k in ('p0', 'p1', 'n0', 'n1', 'bh', 'bl', 's'))
    bad = []
    K = 1 << fmt.L
    if not -fmt.R < gw < fmt.R:
        bad.append('class: gw range cell')
    if not 0 <= idx < cand.N or cand.tab[idx] != y:
        bad.append('lookup: (idx, y) is not a table row')
    if not 0 <= r < cand.w:
        bad.append('class: index remainder')
    for name, v in (('p0', p0), ('p1', p1), ('n0', n0), ('n1', n1)):
        if not 0 <= v < K:
            bad.append(f'class: key {name}')
    branch = cand.outside == 'branch'
    for name, v in (('bh', bh), ('bl', bl)):
        if v not in ((0, 1) if branch else (0,)):
            bad.append(f'class: bit {name}')
    c = cand.w * (idx - cand.N // 2) + r
    p = p0 + K * p1 + bh
    n = n0 + K * n1 + bl
    cmax, cmin = cand.H - 1, -cand.H
    if gw + cand.off != c + p - n:
        bad.append('R1')
    if variant != 'no_R2':
        if branch and variant == 'full':
            r2 = (cmax - c + 1 - bh) * p + (c - cmin + 1 - bl) * n
        else:
            r2 = (cmax - c) * p + (c - cmin) * n
        if r2 != 0:
            bad.append('R2')
    want = y if cand.outside == 'clip' else y + p if cand.outside == 'excess' else y + p + cand.Khi * bh + cand.Klo * bl
    if s != want:
        bad.append('R5')
    return bad


def honest_cells(fmt, cand, gw):
    """The witness an honest prover writes for gw (may be outside a class; check() says so)."""
    K = 1 << fmt.L
    v = gw + cand.off
    cmax, cmin = cand.H - 1, -cand.H
    c = min(max(v, cmin), cmax)
    p, n = max(v - c, 0), max(c - v, 0)
    branch = cand.outside == 'branch'
    bh = 1 if (branch and p > 0) else 0
    bl = 1 if (branch and n > 0) else 0
    idx, r = c // cand.w + cand.N // 2, c % cand.w
    y = cand.tab[idx]
    s = y if cand.outside == 'clip' else y + p if cand.outside == 'excess' else y + p + cand.Khi * bh + cand.Klo * bl
    return dict(gw=gw, idx=idx, y=y, r=r, p0=(p - bh) % K, p1=(p - bh) // K, n0=(n - bl) % K, n1=(n - bl) // K,
                bh=bh, bl=bl, s=s)


def accepted_sets(fmt, cand, variant):
    """Exhaustive, for small formats only: for every gw of the class, the set of s for which SOME
    assignment of the other cells is accepted. Enumerates every (idx, r, p0, p1, bh, bl); n is taken
    from R1 (present in every variant) and must have limbs in class; s is taken from R5."""
    K = 1 << fmt.L
    bits = (0, 1) if cand.outside == 'branch' else (0,)
    out = {gw: set() for gw in range(-fmt.R + 1, fmt.R)}
    n_assign = 0
    for gw in out:
        for idx in range(cand.N):
            y = cand.tab[idx]
            for r in range(cand.w):
                c = cand.w * (idx - cand.N // 2) + r
                for p0 in range(K):
                    for p1 in range(K):
                        for bh in bits:
                            p = p0 + K * p1 + bh
                            for bl in bits:
                                n = c + p - gw - cand.off          # R1
                                nl = n - bl
                                if not 0 <= nl < K * K:
                                    continue
                                n_assign += 1
                                s = y if cand.outside == 'clip' else y + p if cand.outside == 'excess' else y + p + cand.Khi * bh + cand.Klo * bl
                                cells = dict(gw=gw, idx=idx, y=y, r=r, p0=p0, p1=p1, n0=nl % K, n1=nl // K, bh=bh, bl=bl, s=s)
                                if not check(fmt, cand, cells, variant):
                                    out[gw].add(s)
    return out, n_assign


def stated_set(fmt, cand, gw, variant):
    """The accepted set as the note STATES it, computed from the definitions without the limb
    enumeration. U6 compares this with accepted_sets() on the toy format."""
    K = 1 << fmt.L
    honest = cand.s_point(gw)
    if variant == 'full' or cand.outside != 'branch' and variant == 'no_bits':
        return {honest}
    v = gw + cand.off
    cmax, cmin = cand.H - 1, -cand.H
    if variant == 'no_bits':
        # c, p, n are still forced; above the range bh is free, below it bl is free.
        # bh = 0 needs p <= K^2 - 1 and bh = 1 needs p - 1 <= K^2 - 1 (always true in the class).
        if v > cmax:
            p = v - cmax
            return {honest} | ({honest - cand.Khi} if p <= K * K - 1 else set())
        if v < cmin:
            n = cmin - v
            return {honest} | ({honest - cand.Klo} if n <= K * K - 1 else set())
        return {honest}
    # no_R2: any row, any excess pair with p - n = v - c, each in its class.
    out = set()
    bits = (0, 1) if cand.outside == 'branch' else (0,)
    for c in range(cmin, cmax + 1):
        y = cand.tab[c // cand.w + cand.N // 2]
        d = v - c
        for bh in bits:
            for bl in bits:
                # p = pl + bh, n = nl + bl, pl, nl in [0, K^2); p - n = d
                lo = max(bh, d + bl)
                hi = min(K * K - 1 + bh, d + K * K - 1 + bl)
                if lo > hi:
                    continue
                if cand.outside == 'clip':
                    out.add(y)
                else:
                    k = cand.Khi * bh + cand.Klo * bl if cand.outside == 'branch' else 0
                    out.update(range(y + lo + k, y + hi + k + 1))
    return out


def no_R2_extremes(fmt, cand, gw):
    """Closed form for the real format: the smallest and largest s accepted for gw with R2 removed
    (R1, R5 and every class present). From stated_set's description, without building the set."""
    K = 1 << fmt.L
    v = gw + cand.off
    cmax, cmin = cand.H - 1, -cand.H
    bits = (0, 1) if cand.outside == 'branch' else (0,)
    best_lo = best_hi = None
    # within a row, lo and hi both fall as c rises, so the two ends of the row's c range suffice
    for idx in range(cand.N):
        y = cand.tab[idx]
        for c in (cand.w * (idx - cand.N // 2), cand.w * (idx - cand.N // 2) + cand.w - 1):
            d = v - c
            for bh in bits:
                for bl in bits:
                    lo = max(bh, d + bl)
                    hi = min(K * K - 1 + bh, d + K * K - 1 + bl)
                    assert lo <= hi, 'the closed form needs every (c, bh, bl) feasible: true for |gw| < 2^23 at 12-bit limbs'
                    k = cand.Khi * bh + cand.Klo * bl if cand.outside == 'branch' else 0
                    a = y if cand.outside == 'clip' else y + lo + k
                    b = y if cand.outside == 'clip' else y + hi + k
                    best_lo = a if best_lo is None else min(best_lo, a)
                    best_hi = b if best_hi is None else max(best_hi, b)
    return best_lo, best_hi
