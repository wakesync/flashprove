#!/usr/bin/env python3
"""Issue #301: independent exact reference for the Q24 lookup + gain-fused RNE + packed handoff.

Python standard library only. Re-derives the PR #294 rule (experiments/20261207-291-qwen-head-fused-q24/
finite.py) without importing it, then cross-checks against it word for word.

  reference.py freeze   write fixture.json, fixture.txt, subtable.txt (refuses to overwrite)
  reference.py check    recompute everything and compare with the committed files and digests
"""
from decimal import Decimal, localcontext, ROUND_HALF_EVEN
from fractions import Fraction
import hashlib
import json
import pathlib
import struct
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ZMIN, ZMAX = -131072, 131071
TOKENS, CHANNELS = 4, 128


class Refused(ValueError):
    pass


def address(z):
    if not ZMIN <= z <= ZMAX:
        raise Refused('z outside the signed 18-bit domain')
    return z - ZMIN


def rne_pow2(n, k):
    """Nearest integer to n / 2^k, ties to even, k >= 1. Exact."""
    q = Fraction(n, 1 << k)
    f = q.numerator // q.denominator
    rem = q - f
    if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and f % 2):
        f += 1
    return f


def enclosure(z, digits):
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = digits, ROUND_HALF_EVEN
        s = Decimal(128).sqrt()
        e = (Decimal(-z) / Decimal(4096)).exp()
        slo, shi = Fraction(s.next_minus()), Fraction(s.next_plus())
        elo, ehi = Fraction(e.next_minus()), Fraction(e.next_plus())
    return (1 << 24) * slo / (1 + ehi), (1 << 24) * shi / (1 + elo)


def nearest(x):
    f = x.numerator // x.denominator
    rem = x - f
    return f + (rem > Fraction(1, 2) or (rem == Fraction(1, 2) and f % 2 == 1))


def word(z):
    address(z)
    got = set()
    for digits in (80, 160):
        lo, hi = enclosure(z, digits)
        if not lo < hi:
            raise ArithmeticError('empty enclosure')
        got |= {nearest(lo), nearest(hi)}
    if len(got) != 1:
        raise ArithmeticError(f'inconclusive Q24 certificate at z={z}')
    p = got.pop()
    if not 0 <= p < 1 << 28:
        raise ArithmeticError('word width')
    return p


def gain(bits):
    if not 0 <= bits < 1 << 16:
        raise Refused('gain bits')
    e8, frac = (bits >> 7) & 255, bits & 127
    if e8 == 255:
        raise Refused('non-finite gain')
    sig = (128 if e8 else 0) + frac
    if bits >> 15:
        sig = -sig
    return sig, max(1, e8) - 134


def admit(z, bits, w):
    address(z)
    e8 = (bits >> 7) & 255
    if not 105 <= e8 <= 157:
        raise Refused('gain exponent outside [105, 157]')
    sig, e = gain(bits)
    k = 24 - e
    if abs(w) > 1 << min(7 + k, 24):
        raise Refused('w outside its class')
    return sig, k


def digits4(y):
    out = []
    for _ in range(4):
        y, b = divmod(y + 128, 256)
        out.append(b - 128)
    if y:
        raise Refused('nonzero high digit')
    return out


def coordinate(z, bits, w, P=None):
    sig, k = admit(z, bits, w)
    if P is None:
        P = word(z)
    N = z * P * sig
    C = rne_pow2(N, k)
    y, r = divmod(C * w, 4096)
    d = digits4(y)
    assert 0 <= r < 4096 and C * w == 4096 * y + r == 4096 * sum(di << (8 * j) for j, di in enumerate(d)) + r
    assert abs(N) < 1 << 53 and abs(C * w) < 1 << 62
    return dict(z=z, bits=bits, w=w, addr=address(z), P=P, sig=sig, k=k, N=N, C=C, y=y, r=r,
                bytes=[di % 256 for di in d], digits=d)


class Stream:
    def __init__(self, label):
        self.label, self.n, self.buf = label.encode(), 0, b''

    def u32(self):
        if len(self.buf) < 4:
            self.buf += hashlib.sha256(self.label + struct.pack('<Q', self.n)).digest()
            self.n += 1
        v, self.buf = struct.unpack('<I', self.buf[:4])[0], self.buf[4:]
        return v

    def below(self, n):
        lim = (1 << 32) - (1 << 32) % n
        while True:
            v = self.u32()
            if v < lim:
                return v % n


def f512():
    s = Stream('fp-q24-fixture-v1')
    rows = []
    for i in range(TOKENS * CHANNELS):
        z = (ZMIN + s.below(1 << 18)) if i % 8 == 7 else (-60000 + s.below(120001))
        e8 = 125 + s.below(4)
        frac = s.below(128)
        neg = s.below(16) == 0
        w = -64 + s.below(129)
        rows.append((z, (neg << 15) | (e8 << 7) | frac, w))
    return rows


BOUNDARY = [
    ('hand-z0', 0, 0x3f80, -1), ('hand-z+1', 1, 0x3f80, -1), ('hand-z-1', -1, 0x3f80, -1),
    ('addr-0', -131072, 0x3f80, 1), ('addr-262143', 131071, 0x3f80, 1),
    ('tie-pos-odd', 1, 0x4b00, 1), ('tie-neg-even', 1, 0xcb00, 1),
    ('tie-pos-even', 1, 0x4e83, 1), ('tie-neg-odd', 1, 0xce83, 1),
    ('product-50bit', 40000, 0x3f80, 1), ('product-53bit-pos', 131071, 0x3fff, 1),
    ('product-53bit-neg', 131071, 0xbfff, -1), ('k52', 131071, 0x357f, 1), ('z294max', 49236, 0x3fd6, 1),
]
HAND = {'hand-z0': (94906266, 0, 0, 0), 'hand-z+1': (94917851, 6, -1, 4090), 'hand-z-1': (94894680, -6, 0, 6)}
TIES = {'tie-pos-odd': (1, 1), 'tie-neg-even': (-1, 0), 'tie-pos-even': (1, 0), 'tie-neg-odd': (-1, 1)}


def subtable_digest(rows):
    h = hashlib.sha256(b'fp-q24-subtable-v1')
    for a, p in rows:
        h.update(struct.pack('<II', a, p))
    return h.hexdigest()


def build():
    fx = [coordinate(*t) for t in f512()]
    bd = []
    for name, z, b, w in BOUNDARY:
        c = coordinate(z, b, w)
        c['name'] = name
        bd.append(c)
    for c in bd:
        if c['name'] in HAND and (c['P'], c['C'], c['y'], c['r']) != HAND[c['name']]:
            raise AssertionError('hand vector ' + c['name'])
        if c['name'] in TIES:
            sign, odd = TIES[c['name']]
            k, N = c['k'], c['N']
            if N % (1 << k) != 1 << (k - 1) or (N > 0) != (sign > 0) or ((N >> k) & 1) != odd or c['C'] % 2:
                raise AssertionError('tie ' + c['name'])
    by = {c['name']: c for c in bd}
    assert by['addr-0']['addr'] == 0 and by['addr-262143']['addr'] == 262143
    assert abs(by['product-50bit']['N']).bit_length() == 50
    assert abs(by['product-53bit-pos']['N']).bit_length() == 53
    for z in (ZMIN - 1, ZMAX + 1):
        try:
            address(z)
        except Refused:
            continue
        raise AssertionError('out-of-domain z admitted')
    # cross-check with the PR #294 rule, imported only here
    sys.path.insert(0, str(ROOT / 'experiments/20261207-291-qwen-head-fused-q24'))
    import finite
    for c in fx + bd:
        P = finite.word(c['z'])
        C, N = finite.coeff(c['z'], P, c['bits'])
        y, r = divmod(C * c['w'], 4096)
        if (P, C, N, y, r, list(finite.encode(y))) != (c['P'], c['C'], c['N'], c['y'], c['r'], c['bytes']):
            raise AssertionError('disagrees with PR #294 finite.py at z=%d' % c['z'])
    table = sorted({(c['addr'], c['P']) for c in fx + bd})
    return fx, bd, table


def texts(fx, bd, table):
    def line(c):
        return '%d %d %d %s %d %d' % (c['z'], c['bits'], c['w'], ' '.join(map(str, c['bytes'])), c['C'], c['r'])
    fixture = 'f512 %d\n' % len(fx) + ''.join(line(c) + '\n' for c in fx)
    fixture += 'boundary %d\n' % len(bd) + ''.join(line(c) + '\n' for c in bd)
    sub = '%d\n' % len(table) + ''.join('%d %d\n' % r for r in table)
    return fixture, sub


def summary(fx, bd, table, fixture, sub):
    mx = lambda key, rows: max(abs(c[key]) for c in rows)
    return dict(
        rule='PR #294 finite.py: P=RNE(2^24 sqrt(128)/(1+exp(-z/4096))), C=RNE(z P gain/2^24), (y,r)=divmod(C w, 4096), 4 balanced bytes',
        f512=len(fx), boundary=len(bd), subtable_rows=len(table), subtable_sha256=subtable_digest(table),
        fixture_txt_sha256=hashlib.sha256(fixture.encode()).hexdigest(), subtable_txt_sha256=hashlib.sha256(sub.encode()).hexdigest(),
        f512_planes_sha256=hashlib.sha256(bytes(c['bytes'][j] for j in range(4) for c in fx)).hexdigest(),
        max_bits={k: mx(k, fx + bd).bit_length() for k in ('z', 'P', 'N', 'C', 'y')},
        max_bits_f512={k: mx(k, fx).bit_length() for k in ('z', 'P', 'N', 'C', 'y')},
        max_Cw_bits=max(abs(c['C'] * c['w']) for c in fx + bd).bit_length(),
        boundary_rows=[{k: c[k] for k in ('name', 'z', 'bits', 'w', 'addr', 'P', 'k', 'N', 'C', 'y', 'r', 'bytes')} for c in bd],
        certificate='80- and 160-digit Decimal enclosures, rational endpoints, all four endpoints round to one integer',
    )


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'check'
    fx, bd, table = build()
    fixture, sub = texts(fx, bd, table)
    s = summary(fx, bd, table, fixture, sub)
    files = {'fixture.txt': fixture, 'subtable.txt': sub, 'fixture.json': json.dumps(s, indent=1) + '\n'}
    if mode == 'freeze':
        for n in files:
            if (HERE / n).exists():
                raise SystemExit('refusing to overwrite ' + n)
        for n, t in files.items():
            (HERE / n).write_text(t)
    elif mode == 'check':
        for n, t in files.items():
            if (HERE / n).read_text() != t:
                raise SystemExit('MISMATCH ' + n)
    else:
        raise SystemExit(__doc__)
    print(json.dumps({k: s[k] for k in ('f512', 'boundary', 'subtable_rows', 'subtable_sha256', 'fixture_txt_sha256', 'max_bits', 'max_Cw_bits')}))


if __name__ == '__main__':
    main()
