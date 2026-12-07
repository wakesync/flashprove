"""Scalar translation of address selection in the four pinned files in PREREG.

One row at a time: `start, length` describe the whole call; `row` is local.
Values in raw storage stand for original token positions, not KV tensors.
"""
from functools import lru_cache

NEG_INF = float('-inf')
F32_MIN = -float.fromhex('0x1.fffffep+127')


def rank(scores, limit):
    # Python sort is stable: equal scores prefer the lower input column.
    return sorted(range(len(scores)), key=scores.__getitem__, reverse=True)[:limit]


@lru_cache(maxsize=16)
def raw_storage(start, length, row):
    # DeepSeek 410-426, 708-721. Seed the decode ring exactly as prefill
    # of the preceding chunk would do, then replace the one incoming slot.
    win = 128
    if not start:
        kv = list(range(length))
        indices = [max(0, row-win+1) + i for i in range(min(length, win))]
        return kv, [i if i <= row else -1 for i in indices]
    assert length == 1 and row == 0
    if start <= win:
        kv = list(range(start)) + [None] * (win-start)
    else:
        cut = start % win
        last = list(range(start-win, start))
        kv = last[win-cut:] + last[:win-cut]
    kv[start % win] = start
    oldest = start % win + 1
    indices = list(range(oldest, win)) + list(range(oldest))
    return kv, [i if i <= start else -1 for i in indices]


def blocks(masked, visible):
    # DeepSeek 585-611, including partial last block, unreachable picks
    # and pinning the newest reachable block before ranking.
    w = len(masked)
    padded = masked + [NEG_INF] * (-w % 8)
    maxima = [max(padded[k:k+8]) for k in range(0, w, 8)]
    last = (visible-1)//8
    if 0 <= last < len(maxima):
        maxima[last] = float('inf')
    keep = [False] * len(maxima)
    for i in rank(maxima, min(2048, len(maxima))):
        keep[i] = maxima[i] > NEG_INF
    return [flag for flag in keep for _ in range(8)][:w]


def deepseek(start, length, row, profile, scores, *, early=False):
    # DeepSeek 499-505, 557-581, 723-765, 775-781. The integer operands
    # are exact finite synthetic scores, sampled after the score reduction.
    raw, window = raw_storage(start, length, row)
    ratio = 2 if profile == 'pair' else 1
    width = (start+length)//ratio
    if not width:
        return raw, window, []
    n = start+row+1
    visible = (n+int(early))//ratio
    logits = list(scores[:width])
    if not start:
        logits[visible:] = [NEG_INF] * (width-visible)
    if profile == 'producer':
        blocks(logits, visible)  # published, not applied to the producer
    elif profile == 'filtered':
        producer = [-x for x in scores[:width]]
        producer[visible:] = [NEG_INF] * (width-visible)
        candidates = blocks(producer, visible)
        logits = [x if allow else NEG_INF for x, allow in zip(logits, candidates, strict=True)]
    chosen = sorted(rank(logits, min(512, width)))
    return raw, window, [j+len(raw) if j < visible else -1 for j in chosen]


@lru_cache(maxsize=8)
def stored_pools(valid):
    # GLM 964-1000, 1006-1010; single row, dynamic cache.
    size = len(valid)
    first = valid.index(True) if any(valid) else size
    stored = []
    for p in range((size+3)//4):
        ids = tuple(first+4*p+i for i in range(4))
        good = [i < size and valid[min(i, size-1)] for i in ids]
        if all(good):  # keep = pool_valid.any(batch dimension)
            stored.append(ids)
    return stored


def glm(start, length, row, scores, *, drop_tail=False):
    # GLM 837-914, 927-935. A cached continuation uses the concatenated
    # validity channel, not just its one-element query mask.
    valid = (True,) * start + (True,) * length
    size = len(valid)
    q = size-length+row
    visible = [bit and k <= q for k, bit in enumerate(valid)]
    pools = stored_pools(valid)
    allowed = [visible[max(0, min(ids[-1], size-1))] for ids in pools]
    logits = [scores[i] if ok else F32_MIN for i, ok in enumerate(allowed)]
    tokens = []
    for p in rank(logits, min(2048//4, len(pools))):
        tokens.extend(pools[p] if allowed[p] else (-1,) * 4)
    # GLM 1040-1061: append three slots; only the visible suffix survives.
    if not drop_tail:
        count = sum(visible)
        tail = count % 4
        tail_start = valid.index(True) + count-tail
        for i in range(3):
            k = tail_start+i
            tokens.append(k if i < tail and k < size and visible[min(k, size-1)] else -1)
    width = 2051
    tokens.extend([-1] * (width-len(tokens)))
    # GLM 908-914, 1250-1276. Invalid -1 clamps to zero but contributes
    # *zero*. Implement the integer scatter and return the nonzero bits.
    counts = [0] * size
    for k in tokens[:width]:
        if 0 <= k < size:  # discard zero-addends instead of materializing them
            counts[k] += 1
    return bytes(c != 0 for c in counts)
