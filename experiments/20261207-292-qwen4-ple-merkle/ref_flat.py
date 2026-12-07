"""Implementation A: arbitrary-precision flat-table reference (#292).

Literal port of the pinned Qwen4 n-gram embedding addressing
(transformers a8007138, modeling_qwen4_moe.py 750-908) over Python ints,
plus the synthetic sparse Merkle tree over 2^28 slots and the binary fixture.
No numpy, torch or transformers. Does not import reader_fixed.py.
"""
import hashlib
import math
import random
import struct

# ---- pinned config (Qwen/Qwen4-35B-A3B@849378c8, text_config) ----
VOCAB = 248320
NGRAM_SIZE = 3
HEADS_PER_NGRAM = 8
NGRAM_VOCAB_BASE = 10_000_000
DIVISIBLE_BY = 512
SEED = 1234
SPLIT_PARTS = 128
PLE_LAYER_INDEX = 0  # ple_layer_ids=[2] is one-indexed -> layers.1, index 0 in the list
EOS = 248044
GEN_STOP = 248046
ROW_BYTES = 256  # 128 BF16 elements per head row (ple_embed_dim 2048 / 16 heads)
DEPTH = 28
TOKENS = [0, 7, 7, 248044, 11, 248046, 13, 248319]

_MASK64 = (1 << 64) - 1
_GAMMA = 0x9E3779B97F4A7C15
_M1 = 0xBF58476D1CE4E5B9
_M2 = 0x94D049BB133111EB
_PRIME_1 = 10007


def splitmix64(v):
    v = (v + _GAMMA) & _MASK64
    v = ((v ^ (v >> 30)) * _M1) & _MASK64
    v = ((v ^ (v >> 27)) * _M2) & _MASK64
    return (v ^ (v >> 31)) & _MASK64


def layer_multipliers():
    max_long = (1 << 63) - 1
    multiplier_max = max_long // max(VOCAB, 1)
    half_bound = max(1, multiplier_max // 2)
    base_seed = SEED + _PRIME_1 * PLE_LAYER_INDEX
    return [2 * (splitmix64((base_seed + _GAMMA * (i + 1)) & _MASK64) % half_bound) + 1 for i in range(NGRAM_SIZE)]


def is_prime(v):
    if v < 2:
        return False
    if v % 2 == 0:
        return v == 2
    for d in range(3, math.isqrt(v) + 1, 2):
        if v % d == 0:
            return False
    return True


def nth_prime_after(start, count):
    p = start
    for _ in range(count):
        p += 1
        while not is_prime(p):
            p += 1
    return p


def head_tables():
    n_heads = (NGRAM_SIZE - 1) * HEADS_PER_NGRAM
    sizes, offsets, total = [], [], 0
    for h in range(n_heads):
        g = PLE_LAYER_INDEX * n_heads + h
        s = nth_prime_after(NGRAM_VOCAB_BASE - 1, g + 1)
        sizes.append(s)
        offsets.append(total)
        total += s
    padded = math.ceil(total / DIVISIBLE_BY) * DIVISIBLE_BY
    return sizes, offsets, total, padded


MULTS = layer_multipliers()
SIZES, OFFSETS, USED, PADDED = head_tables()
ROWS_PER_PART = PADDED // SPLIT_PARTS
assert ROWS_PER_PART * SPLIT_PARTS == PADDED


def shift_right_ignore_eos(hist, shift, eos):
    """Vectorised semantics of _shift_right_ignore_eos over one row (batch 1)."""
    n = len(hist)
    if shift == 0:
        return list(hist)
    eos_pos = [i if hist[i] == eos else -1 for i in range(n)]
    cummax, m = [], -1
    for v in eos_pos:
        m = max(m, v)
        cummax.append(m)
    prev_eos = [-1] + cummax[:-1]
    out = []
    for i in range(n):
        seg_start = prev_eos[i] + 1
        pos_in_seg = i - seg_start
        src = i - shift
        valid = pos_in_seg >= shift and src >= 0
        out.append(hist[max(src, 0)] if valid else eos)
    return out


def forward_ids(input_ids, cache, eos=EOS, head_order="bigram_first"):
    """One call of Qwen4MoeTextNGramEmbedding.forward up to the row IDs.
    Returns (rows[pos][16], new_cache)."""
    ctx = NGRAM_SIZE - 1
    prev = list(cache) if cache is not None else [eos] * ctx
    # cache update (cache_utils update_conv_state keeps the last ctx columns)
    if cache is None:
        to_cache = list(input_ids)
        if len(to_cache) < ctx:
            to_cache = [eos] * (ctx - len(to_cache)) + to_cache
        new_cache = to_cache[-ctx:]
    else:
        new_cache = (list(cache) + list(input_ids))[-ctx:]
    hist = prev + list(input_ids)
    shifted = [shift_right_ignore_eos(hist, s, eos) for s in range(NGRAM_SIZE)]
    blocks = []
    for ngram in range(2, NGRAM_SIZE + 1):
        start = (ngram - 2) * HEADS_PER_NGRAM
        per_pos = []
        for i in range(len(hist)):
            mixed = shifted[0][i] * MULTS[0]
            for p in range(1, ngram):
                mixed ^= shifted[p][i] * MULTS[p]
            per_pos.append([mixed % SIZES[start + h] + OFFSETS[start + h] for h in range(HEADS_PER_NGRAM)])
        blocks.append(per_pos)
    if head_order == "trigram_first":
        blocks = blocks[::-1]
    rows = [blocks[0][i] + blocks[1][i] for i in range(len(hist))]
    return rows[-len(input_ids):], new_cache


def run_mode(split_at, eos=EOS, head_order="bigram_first", stale=False):
    """split_at=None: one-shot. Else two calls tokens[:k], tokens[k:]."""
    if split_at is None:
        rows, c = forward_ids(TOKENS, None, eos, head_order)
        return rows, [c]
    a, b = TOKENS[:split_at], TOKENS[split_at:]
    r1, c1 = forward_ids(a, None, eos, head_order)
    # stale: the second call ignores c1 and starts from a fresh [EOS, EOS] context
    r2, c2 = forward_ids(b, None if stale else c1, eos, head_order)
    return r1 + r2, [c1, c2]


# ---- synthetic table ----
PAYLOAD_SEED = 29220261207


def part_of(g):
    return g // ROWS_PER_PART, g % ROWS_PER_PART


def lex_part_order():
    """Part number found at logical position k when shards are concatenated in
    lexicographic name order (shard_0, shard_1, shard_10, shard_100, ...)."""
    names = sorted("shard_%d" % i for i in range(SPLIT_PARTS))
    return [int(n.split("_")[1]) for n in names]


def swap01(k):
    return {0: 1, 1: 0}.get(k, k)


def alias(g, order):
    k, r = part_of(g)
    pk = swap01(k) if order == "swap01" else lex_part_order()[k]
    return pk * ROWS_PER_PART + r


LOADER_ROWS = [ROWS_PER_PART - 1, ROWS_PER_PART]
LAST_USED = USED - 1
RANGE_SLOTS = [USED, PADDED - 1, PADDED, (1 << DEPTH) - 1]


def target_rows():
    s = set()
    for k in [None] + list(range(1, len(TOKENS))):
        rows, _ = run_mode(k)
        for pos in rows:
            s.update(pos)
    return s


def populated_set():
    base = target_rows() | set(LOADER_ROWS) | {LAST_USED}
    s = set(base)
    for g in base:
        s.add(alias(g, "swap01"))
        s.add(alias(g, "lex"))
    return sorted(s)


def payloads(pop):
    order = list(pop)
    random.Random(PAYLOAD_SEED).shuffle(order)
    out = {}
    for j, g in enumerate(order):
        out[g] = hashlib.shake_256(b"FP292-PLE-PAYLOAD-v1" + struct.pack(">QI", PAYLOAD_SEED, j)).digest(ROW_BYTES)
    return out


# ---- sparse Merkle (A side) ----
def H(b):
    return hashlib.sha256(b).digest()


def leaf_hash(index, row):
    return H(b"FP292-PLE-LEAF-v1\x00" + index.to_bytes(8, "big") + row)


def node_hash(l, r):
    return H(b"FP292-PLE-NODE-v1\x00" + l + r)


def empties():
    e = [H(b"FP292-PLE-EMPTY-v1\x00")]
    for _ in range(DEPTH):
        e.append(node_hash(e[-1], e[-1]))
    return e


EMPTY = empties()


def levels(table):
    """Level-by-level sparse tree: levels[l] = {node_index: hash}."""
    lv = [{g: leaf_hash(g, row) for g, row in table.items()}]
    for l in range(DEPTH):
        cur, nxt = lv[-1], {}
        for i in cur:
            p = i >> 1
            if p in nxt:
                continue
            left = cur.get(p << 1, EMPTY[l])
            right = cur.get((p << 1) | 1, EMPTY[l])
            nxt[p] = node_hash(left, right)
        lv.append(nxt)
    return lv


def root_levels(table):
    return levels(table)[DEPTH][0]


def root_recursive(table):
    items = sorted((g, leaf_hash(g, row)) for g, row in table.items())

    def rec(lo, depth, its):
        # subtree covering [lo, lo + 2^depth)
        if not its:
            return EMPTY[depth]
        if depth == 0:
            return its[0][1]
        mid = lo + (1 << (depth - 1))
        k = 0
        while k < len(its) and its[k][0] < mid:
            k += 1
        return node_hash(rec(lo, depth - 1, its[:k]), rec(mid, depth - 1, its[k:]))

    return rec(0, DEPTH, items)


def opening(lv, g):
    return [lv[l].get((g >> l) ^ 1, EMPTY[l]) for l in range(DEPTH)]


# ---- fixture ----
MAGIC = b"FP292FX1"


def build():
    pop = populated_set()
    table = payloads(pop)
    assert len(set(table.values())) == len(table)
    lv = levels(table)
    root = lv[DEPTH][0]
    open_idx = sorted(target_rows() | set(LOADER_ROWS) | {LAST_USED}) + RANGE_SLOTS
    out = bytearray(MAGIC)
    out += struct.pack("<IQIIQQIQIQ", 1, VOCAB, NGRAM_SIZE, HEADS_PER_NGRAM, USED, PADDED, SPLIT_PARTS,
                       ROWS_PER_PART, DEPTH, EOS)
    out += struct.pack("<35q", *(MULTS + SIZES + OFFSETS))
    by_part = {}
    for g in pop:
        k, r = part_of(g)
        by_part.setdefault(k, []).append((r, table[g]))
    out += struct.pack("<I", len(by_part))
    for k in sorted(by_part):
        out += struct.pack("<HI", k, len(by_part[k]))
        for r, row in sorted(by_part[k]):
            out += struct.pack("<I", r) + row
    out += struct.pack("<I", len(open_idx))
    for g in open_idx:
        out += struct.pack("<Q", g) + b"".join(opening(lv, g))
    return bytes(out), root, table, lv
