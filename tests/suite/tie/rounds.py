# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a sum-check's line sends of its masks (spec/MACHINE.md, section 6)."""

from collections import Counter

from flow import lg


def degrees(line, buffers, cards):
    """The degree, and for each summand the rounds in which it takes part and the operands whose values are sent under masks."""
    k, degree, summands, masked = line["rounds"], line.get("degree", 1), [], "masks" in line
    for summand in line["summands"]:
        counts, last, rounds = Counter(), 0, set()
        secret = [v for v in summand["in"] if v.get("secret")]
        linear = len(secret) == 1 and secret[0].get("pow", 1) == 1
        for v in summand["in"]:
            own = [d["at"] + b for d, t in zip(summand["dims"], v["s"]) if t for b in range(d.get("bits", lg(d["n"])))]
            own += range(k - lg(cards), k) if v.get("c") or buffers[v["b"]].get("each") else []
            counts.update(own * v.get("pow", 1))
            rounds.update(own)
            last += v.get("pow", 1) * (2 if v.get("secret") and not linear and masked else k - 1 in own)
        if masked:
            counts[k - 1] = 0 if "last" in line else last + (not counts[k - 1])
            linear or rounds.add(k - 1)
        degree = max(degree, *counts.values(), 1)
        summands.append((rounds, [] if linear else secret))
    return degree, summands


def form(line, buffers, cards):
    """Rounds, degree, and the degrees of steep rounds and of the last one; and the summands."""
    if line["op"] == "lanes":
        return (5 + lg(cards // line.get("sides", 1)), 2, None, None), []
    degree, summands = degrees(line, buffers, cards)
    return (line["rounds"], degree, line.get("steep"), line.get("last")), summands


def by_round(k, degree, steep, last):
    return [last if last and a == k - 1 else steep if steep and a < 5 else degree for a in range(k)]


def numbered(k, degree, steep, last):
    """The sigmas with the rounds that they reach, and those of the last round alone."""
    pairs = [(i, e) for i in range(k + 1) for e in range(steep if steep and i <= 5 else degree)]
    sigmas = [(i, e, t, k if e < degree else 5) for t, (i, e) in enumerate(pairs)]
    return sigmas, [(e, t) for t, e in enumerate(range(degree, last or degree), len(sigmas))]


def masks(line, buffers, cards):
    if line["op"] in ("bitfold", "bitend"):
        return 27 * line.get("blocks", 2)
    shape, summands = form(line, buffers, cards)
    return sum(map(len, numbered(*shape))) + sum(len(secret) for _, secret in summands)


def mask_rows(F, k, degree, steep, last, r):
    """For mu and each sent coefficient the factors of the sigmas, and their number."""
    sigmas, extra = numbered(k, degree, steep, last)
    two = lambda n: F.of(1 << n) if n >= 0 else 0
    mu = {t: two(k - 1) for _, t in extra}
    for i, e, t, reach in sigmas:
        mu[t] = F.add(F.mul(two(i), F.of(max(0, reach - i))), F.mul(F.of(min(i, reach)), two(i - 1))) if e else two(i)
    out, sums, before = [mu], [0] * 18, [1] * (k + 1)
    for a, top in enumerate(by_round(k, degree, steep, last)):
        rows = [{} for _ in range(top + 2)]
        for i, e, t, reach in sigmas:
            free, up = max(0, i - a - 1), int(i <= a)
            c = weight = F.mul(before[i], two(free))
            if e:
                later = F.mul(F.of(max(0, min(i, reach) - a - 1)), two(free - 1))
                c = F.add(F.mul(weight, F.add(sums[e], F.of(max(0, reach - max(a + 1, i))))), F.mul(before[i], later))
                if a < reach and weight:
                    rows[e + up][t] = weight
            if c:
                rows[up][t] = c
        for e, t in extra:
            rows[e + 1 if a == k - 1 else 0][t] = 1 if a == k - 1 else two(k - 2 - a)
        assert not rows[top + 1]
        out += [rows[0], *rows[2 : top + 1]]
        for e in range(1, 18 if a < 5 else degree):
            sums[e] = F.add(sums[e], F.power(r[a], e))
        for i in range(a + 1):
            before[i] = F.mul(before[i], r[a])
    return out, len(sigmas) + len(extra)


def binary_rows(k):
    """The same in E, for k steps of three rounds."""
    total = [a + 3 * b + 9 * c for a in (1, 2) for b in (1, 2) for c in (1, 2)]
    rows = [dict.fromkeys(total, 1)]
    for a in range(k):
        ahead = {27 * a + 27 + j: 1 for j in total if a + 1 < k}
        rows += ({27 * a + n: 1} | ({} if n else ahead) for n in range(27) if n != 13)
    return rows
