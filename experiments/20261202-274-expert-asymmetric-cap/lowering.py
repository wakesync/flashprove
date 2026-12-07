"""One fixed table and two named faults. All outputs are signed Q12 integers."""
from decimal import Decimal, ROUND_HALF_EVEN, localcontext
from fractions import Fraction
from hashlib import sha256
from struct import pack


def certified_table():
    words = []
    digest = sha256()
    for k in range(-8192, 2561):
        with localcontext(prec=80):
            x = Decimal(k) / 256
            value = (65536 * x) / (1 + (-x).exp())
            word = int(value.to_integral_value(rounding=ROUND_HALF_EVEN))
        # Decimal.exp is correctly rounded. Bracket exp(+x), then propagate
        # both endpoints exactly through the alternative sigmoid expression.
        with localcontext(prec=100):
            z = (Decimal(k) / 256).exp()
            endpoints = (Fraction(z.next_minus()), Fraction(z.next_plus()))
        lo, hi = sorted((256 * k * t) / (1 + t) for t in endpoints)
        if round(lo) != word or round(hi) != word or abs(word) > 655360:
            raise ValueError(f'uncertified/out-of-range row k={k}, word={word}, interval={lo},{hi}')
        words.append(word)
        digest.update(pack('<i', word))
    return words, digest.hexdigest()


def lower(table, G, U, variant):
    k = min(G, 2560)
    v = min(U, 2560)
    if variant != 'missing_up_floor':
        v = max(-2560, v)
    if variant == 'gate_floor':
        k = max(-2560, k)
    word = table[k + 8192]
    product = word * v
    if variant == 'candidate' and (abs(v) > 2560 or abs(product) > 1677721600):
        raise ValueError(f'candidate range: inputs={G,U}, v={v}, product={product}')
    q, r = divmod(abs(product), 4096)
    q += r > 2048 or (r == 2048 and q % 2 == 1)
    return k, v, word, -q if product < 0 else q
