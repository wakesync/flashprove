"""One fixed four-cell diagnostic. No binary floating arithmetic on the factors."""
from decimal import Decimal, localcontext, ROUND_HALF_EVEN
from fractions import Fraction as Q
from itertools import product


def point(x):
    return Q(x), Q(x)


def enclose(d):
    # Decimal.exp and Decimal.sqrt are correctly rounded in ROUND_HALF_EVEN.
    return Q(d.next_minus()), Q(d.next_plus())


def mul(x, y):
    p = [a*b for a,b in product(x,y)]
    return min(p), max(p)


def rne(x):
    l,h = map(round,x)
    if l != h:
        raise ValueError('interval straddles decision')
    return l


def factors(zi, gain, digits):
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = digits, ROUND_HALF_EVEN
        # zi is int64, denominator 4096 is dyadic; exact at both precisions.
        t = -Decimal(zi)/4096
        e_lo,e_hi = enclose(t.exp()) if zi else point(1)
        A = mul(point(zi), (1/(1+e_hi), 1/(1+e_lo)))
        B = mul(enclose(Decimal(128).sqrt()), point(gain))
    return A,B


def valid_floor(product, y, r):
    return product == 4096*y+r and 0 <= r < 4096


def cells(A, B, w):
    a, G = rne(A), rne(mul(B,point(256)))
    b = point(Q(G,256))
    K = tuple(rne(mul(u,v)) for u,v in ((A,B),(point(a),B),(A,b),(point(a),b)))
    yr = tuple(divmod(k*w,4096) for k in K)
    if not all(valid_floor(k*w,y,r) for k,(y,r) in zip(K,yr,strict=True)):
        raise ArithmeticError('invalid signed floor')
    return (a,G), K, tuple(y for y,r in yr), tuple(r for y,r in yr)


CATEGORIES = ('neither','gate_only','gain_only','either_alone')


def category(v):
    return CATEGORIES[int(v[1]!=v[0])+2*int(v[2]!=v[0])]


def controls():
    fixtures = [(Q(149,100),2,4096,(3,2,3,2),'gate_only'),
                (256,1+Q(3,2048),4096,(256,)*4,'neither'),
                (512,1+Q(3,2048),4096,(513,513,512,512),'gain_only'),
                (1,1,-1,(-1,)*4,'neither')]
    fixtures += [(A,Q(1,2),4096,(want,)*4,'neither') for A,want in [(1,0),(3,2),(-1,0),(-3,-2)]]
    for A,B,w,expected,label in fixtures:
        _,K,Y,R = cells(point(A),point(B),w)
        ok = (Y==expected and K==((1,)*4 if w==-1 else expected) and
              R==((4095 if w==-1 else 0),)*4 and category(Y)==category(K)==label)
        yield dict(A=str(A), B=str(B), w=w, expected_y=expected, actual_K=K, actual_y=Y,
                   actual_remainders=R, output_category=category(Y), coefficient_category=category(K), ok=ok)
    accepted = valid_floor(-1,0,-1)
    yield dict(control='negative product truncated to zero', accepted=accepted, ok=not accepted)
