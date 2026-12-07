"""One gain-independent Q24 word per addressed signed gate input."""
from decimal import Decimal, localcontext, ROUND_HALF_EVEN
from fractions import Fraction


class Outside(ValueError):
    pass


def address(z):
    if not -131072 <= z <= 131071:
        raise Outside('signed gate outside 18 bits')
    return z + 131072


def rne(n, d):
    q, r = divmod(n, d)
    return q + (2*r > d or (2*r == d and q % 2 == 1))


def bounds(z, digits):
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = digits, ROUND_HALF_EVEN
        s = Decimal(128).sqrt()
        e = (Decimal(-z)/4096).exp()  # argument exact (denominator a power of 2)
        slo, shi, elo, ehi = map(Fraction, (s.next_minus(), s.next_plus(),
                                              e.next_minus(), e.next_plus()))
    return (2**24*slo/(1+ehi), 2**24*shi/(1+elo))


def word(z):
    address(z)
    decisions = {round(v) for prec in (80, 160) for v in bounds(z, prec)}
    if len(decisions) != 1:
        raise ArithmeticError('inconclusive Q24 enclosure')
    p = decisions.pop()
    if not 0 <= p < 2**28:
        raise ArithmeticError('multiplier width')
    return p


def gain(bits):
    exponent, frac = (bits >> 7) & 255, bits & 127
    if exponent == 255:
        raise ValueError('nonfinite gain')
    sign = -1 if bits & 0x8000 else 1
    return sign*((128 if exponent else 0)+frac), max(1, exponent)-134


def coeff(z, p, bits):
    sig, exponent = gain(bits)
    product = z*p*sig
    shift = exponent - 24
    return rne(product << max(0, shift), 1 << max(0, -shift)), product


def encode(y):
    digits = []
    for _ in range(4):
        y, biased = divmod(y+128, 256)
        digits.append((biased-128) % 256)
    if y:
        raise Outside('nonzero high digit')
    return bytes(digits)


def decode(raw):
    return sum(int.from_bytes(raw[i:i+1], 'little', signed=True) << (8*i) for i in range(4))


def valid(product, raw, r):
    return len(raw) == 4 and 0 <= r < 4096 and 4096*decode(raw)+r == product


def controls():
    cases = []
    for z, expect in [(0,(94906266,0,0,0)), (1,(94917851,6,-1,4090)), (-1,(94894680,-6,0,6))]:
        p = word(z)
        c, _ = coeff(z,p,0x3f80)
        y,r = divmod(-c,4096)
        raw = encode(y)
        got = (p,c,decode(raw),r)
        if got != expect or not valid(-c,raw,r):
            raise AssertionError('hand check')
        cases.append(got)
    if valid(-6,encode(0),-6) or [rne(i,2) for i in (1,3,-1,-3)] != [0,2,0,-2]:
        raise AssertionError('signed controls')
    if [address(z) for z in (-131072,131071)] != [0,262143]:
        raise AssertionError('domain endpoints')
    for z in (-131073,131072):
        try:
            word(z)
        except Outside:
            continue
        raise AssertionError('outside key accepted')
    return cases
