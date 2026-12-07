"""Implementation B: fixed-width reader and sparse Merkle verifier (#292).

Written separately from ref_flat.py and does not import it. All address
arithmetic is in numpy uint64 / int64 with explicit overflow checks. Rows are
read from 128 numbered parts in the binary fixture, never from a flat table.
The verifier holds the root; the fixture does not carry it.
"""
import hashlib
import struct

import numpy as np

U64 = np.uint64
MAGIC = b"FP292FX1"
LOG2_SLOTS = 28
SLOTS = 1 << LOG2_SLOTS


class Refused(Exception):
    pass


# ---------- independent constant derivation ----------
def _sm64(x):
    with np.errstate(over="ignore"):
        x = U64(x) + U64(0x9E3779B97F4A7C15)
        x = (x ^ (x >> U64(30))) * U64(0xBF58476D1CE4E5B9)
        x = (x ^ (x >> U64(27))) * U64(0x94D049BB133111EB)
        return x ^ (x >> U64(31))


def derive_multipliers(vocab, n, seed, layer_index):
    cap = np.int64(np.iinfo(np.int64).max) // np.int64(vocab)
    half = U64(max(1, int(cap) // 2))
    out = []
    with np.errstate(over="ignore"):
        base = U64(seed) + U64(10007) * U64(layer_index)
        for i in range(n):
            v = _sm64(base + U64(0x9E3779B97F4A7C15) * U64(i + 1))
            out.append(int(U64(2) * (v % half) + U64(1)))
    return out, int(cap)


def _mr_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:  # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def derive_primes(base, count):
    out, c = [], base
    while len(out) < count:
        if _mr_prime(c):
            out.append(c)
        c += 1
    return out


# ---------- fixture parsing (numbered parts) ----------
class Fixture:
    def __init__(self, blob):
        if len(blob) >= 1 << 20:
            raise Refused("fixture >= 1 MiB")
        if blob[:8] != MAGIC:
            raise Refused("bad magic")
        o = 8
        (ver, self.vocab, self.ngram, self.hpn, self.used, self.padded, self.parts, self.rpp, self.depth,
         self.eos) = struct.unpack_from("<IQIIQQIQIQ", blob, o)
        o += struct.calcsize("<IQIIQQIQIQ")
        bufs = struct.unpack_from("<35q", blob, o)
        o += 280
        self.mults, self.sizes, self.offsets = list(bufs[:3]), list(bufs[3:19]), list(bufs[19:35])
        (nparts,) = struct.unpack_from("<I", blob, o)
        o += 4
        self.part = {}  # part number -> {row_in_part: bytes}
        for _ in range(nparts):
            k, cnt = struct.unpack_from("<HI", blob, o)
            o += 6
            rows = {}
            for _ in range(cnt):
                (r,) = struct.unpack_from("<I", blob, o)
                rows[r] = bytes(blob[o + 4:o + 260])
                o += 260
            self.part[k] = rows
        (nop,) = struct.unpack_from("<I", blob, o)
        o += 4
        self.openings = {}
        for _ in range(nop):
            (g,) = struct.unpack_from("<Q", blob, o)
            o += 8
            self.openings[g] = [bytes(blob[o + 32 * i:o + 32 * i + 32]) for i in range(self.depth)]
            o += 32 * self.depth
        if o != len(blob):
            raise Refused("trailing bytes")
        self.part_order = list(range(self.parts))  # numeric shard order (dot_natural_key)

    def locate(self, g):
        g = U64(g)
        k, r = int(g // U64(self.rpp)), int(g % U64(self.rpp))
        if k >= self.parts:
            raise Refused("part out of range")
        return k, r

    def read(self, g, order=None):
        """Row bytes at logical row g, concatenating parts in `order`."""
        k, r = self.locate(g)
        phys = (order or self.part_order)[k]
        try:
            return self.part[phys][r]
        except KeyError:
            raise Refused("row not in fixture (part %d row %d)" % (phys, r))


# ---------- streaming lexical addressing ----------
def check_constants(fx):
    mults, cap = derive_multipliers(fx.vocab, fx.ngram, 1234, 0)
    heads = (fx.ngram - 1) * fx.hpn
    primes = derive_primes(10_000_000, heads)
    offs = np.concatenate([[0], np.cumsum(np.array(primes[:-1], dtype=np.int64))]).tolist()
    used = int(np.sum(np.array(primes, dtype=np.int64)))
    padded = -(-used // 512) * 512
    ok = (mults == fx.mults and primes == fx.sizes and offs == fx.offsets and used == fx.used
          and padded == fx.padded and padded % fx.parts == 0 and padded // fx.parts == fx.rpp
          and all(m % 2 == 1 and m <= cap for m in mults) and padded <= SLOTS)
    return ok, {"multipliers": mults, "primes": primes, "offsets": offs, "used": used, "padded": padded,
                "multiplier_max": cap}


def _mul_checked(tok, m):
    a, b = U64(tok), U64(m)
    with np.errstate(over="ignore"):
        p = a * b
    if a != 0 and (p // a != b or p >= U64(1 << 63)):
        raise Refused("int64 product overflow")
    return p


def addresses(fx, tokens, state):
    """state = (prev1, prev2) most recent first. Returns rows[pos][16], new state."""
    eos = fx.eos
    p1, p2 = state
    out = []
    m0, m1, m2 = fx.mults
    for t in tokens:
        if not (0 <= t < fx.vocab):
            raise Refused("token out of vocab")
        h1 = p1
        h2 = eos if p1 == eos else p2
        x2 = _mul_checked(t, m0) ^ _mul_checked(h1, m1)
        x3 = x2 ^ _mul_checked(h2, m2)
        row = []
        for h in range(16):
            x = x2 if h < 8 else x3
            row.append(int(x % U64(fx.sizes[h]) + U64(fx.offsets[h])))
        out.append(row)
        # the cache holds raw IDs; the EOS reset is applied on read (h2 above)
        p1, p2 = t, p1
    return out, (p1, p2)


def cache_list(state):
    p1, p2 = state
    return [p2, p1]


def initial_state(fx, cache):
    if cache is None:
        return (fx.eos, fx.eos)
    return (cache[1], cache[0])


# ---------- sparse Merkle verifier ----------
def _h(b):
    return hashlib.sha256(b).digest()


def leaf(g, row):
    return _h(b"FP292-PLE-LEAF-v1\x00" + struct.pack(">Q", g) + row)


def node(a, b):
    return _h(b"FP292-PLE-NODE-v1\x00" + a + b)


def verify_opening(root, used, g, row, path):
    if not isinstance(g, int) or g < 0 or g >= SLOTS:
        raise Refused("index out of range")
    if g >= used:
        raise Refused("padding or unused slot")
    if len(row) != 256:
        raise Refused("row length")
    if path is None or len(path) != LOG2_SLOTS:
        raise Refused("bad path")
    cur, idx = leaf(g, row), U64(g)
    for sib in path:
        cur = node(sib, cur) if int(idx & U64(1)) else node(cur, sib)
        idx = idx >> U64(1)
    if cur != root:
        raise Refused("root mismatch at %d" % g)
    return True
