"""Integer-address translation, not a call to Transformers. No tensor payloads."""
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import isfinite
from struct import pack


REGIMES = dict(tied=lambda g: 0., ascending=lambda g: float(g),
               descending=lambda g: 1024. - g,
               alternating=lambda g: (1024. + g if g % 2 else 512. - g / 2))


def select(scores, counts, n, ratio, budget, *, tail=True, admit=None):
    """M1208-44: dynamic unpadded cumulative counts; emit raw IDs and -1 slots."""
    complete = counts[n] // ratio
    if not all(map(isfinite, scores)):
        raise ValueError('nonfinite pre-mask score')
    masked = [v if g < complete or g == admit else float('-inf')
              for g, v in enumerate(scores)]
    order = sorted(range(len(scores)), key=masked.__getitem__, reverse=True)
    groups = [g if isfinite(masked[g]) else -1 for g in order[:budget // ratio]]
    ranks = [max(-1, g * ratio + j) for g in groups for j in range(ratio)]
    ranks.extend([-1] * (budget - len(ranks)))
    if tail:
        ranks.extend(r if r < counts[n] else -1
                     for r in range(complete * ratio, complete * ratio + ratio - 1))
    return [bisect_right(counts, r) - 1 if r >= 0 else -1 for r in ranks]


def visible(ids, width):
    # Count before boolean scatter; -1 is the only permitted unavailable ID.
    if any(i < -1 or i >= width for i in ids):
        raise ValueError('invalid physical address')
    return Counter(i for i in ids if i >= 0)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def suite(ratio, budget):
    report = {}
    for mode in ('prefill', 'continuation'):
        # Stored long prefill has an extra complete group to expose causal leaks.
        # Decode instead starts empty and seals a group only on its fourth arrival.
        width = 1028
        horizon = list(range(width + 1)) if mode == 'prefill' else [0]
        scores = {k: [fn(g) for g in range(width // ratio)] if mode == 'prefill' else []
                  for k, fn in REGIMES.items()}
        ledger, open_group = [], []
        counters = {k: Counter() for k in REGIMES}
        digest = sha256()
        for pos in range(2052):
            ledger.append(pos)  # Independent oracle: physical token arrivals only.
            n = len(ledger)
            if mode == 'continuation':
                horizon.append(horizon[-1] + 1)
                open_group.append(pos)
                if len(open_group) == ratio:
                    for k, fn in REGIMES.items():
                        scores[k].append(fn(len(scores[k])))
                    open_group.clear()
            if n > 1024:
                continue
            for k, vals in scores.items():
                args = (vals, horizon, n, ratio, budget)
                ids = select(*args)
                seen = visible(ids, len(horizon) - 1)
                require(seen == Counter(ledger) and set(seen) == set(ledger), (mode,k,n))
                digest.update(pack(f'<{len(ids)}h', *ids))
                counters[k]['exact'] += 1
                if n % ratio:
                    bad = visible(select(*args, tail=False), len(horizon) - 1)
                    require(bad == Counter(ledger[:-(n % ratio)]) and bad != seen, 'tail omission')
                    counters[k]['missing_tail_detected'] += 1
                if mode == 'prefill':
                    g = (n + ratio - 1) // ratio
                    bad = visible(select(*args, admit=g), len(horizon) - 1)
                    require(set(bad) - set(ledger) == set(range(g*ratio, (g+1)*ratio)), 'future group')
                    counters[k]['future_group_detected'] += 1
        if mode == 'prefill':
            horizon = list(range(2053))
            scores = {k: [fn(g) for g in range(2052 // ratio)] for k, fn in REGIMES.items()}
        omitted = {}
        for k, expected in [('ascending', ledger[:4]), ('descending', ledger[-4:])]:
            seen = visible(select(scores[k], horizon, 2052, ratio, budget), 2052)
            omitted[k] = sorted(set(ledger) - set(seen))
            require(len(seen) == budget and all(v == 1 for v in seen.values()) and
                    omitted[k] == expected, 'over-budget selection')
        require(omitted['ascending'] != omitted['descending'], 'score order did not separate')
        report[mode] = dict(rows=counters, raw_int16_le_sha256=digest.hexdigest(), omitted_at_2052=omitted)
    return report
