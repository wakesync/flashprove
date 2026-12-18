# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Fills a batch's gaps with a text that the safeguard must clear, and draws its places in secret."""

from argparse import Namespace
from bisect import bisect_left
from collections import defaultdict
from itertools import accumulate, count as counted, groupby
from random import SystemRandom

from functions.ends.layout import first_keys, place, spans_of

TEXTS, SEED = [("Hello", "Hello!"), ("Thank you", "You are welcome.")], "0" * 64


def filler(chat, which=0):
    text, reply = TEXTS[which]
    return {
        "prompt": chat.prompt(text),
        "reply": chat.encode(reply) + ({*chat.next[:1]} & {*chat.stops} and chat.next or chat.stops)[:1],
        "seed": SEED,
        "temperature": 0,
        "stops": chat.stops,
    }


def filled(batch, shape, filler):
    """Every span then belongs to a request or a filler. One span is too short for a filler, so a neighbour takes it."""
    draw, spans, least = SystemRandom(), shape.spans, first_keys(shape.spans, shape.longest)
    at, slots, out = {r["number"]: r for r in batch if shape.real(r)}, [], []
    assert spans_of(filler, shape.extra) <= 2
    for slot in range(shape.slots):
        starts = {span: at[slot * spans + span] for span in range(spans) if slot * spans + span in at}
        for begin, end in zip([0] + [s + spans_of(r, shape.extra) for s, r in starts.items()], [*starts, spans]):
            if end - begin == 1 < spans and least[begin]:
                starts[begin] = starts.pop(end)
            while end - begin >= min(2, spans):
                starts[end := max(begin, least[end - 1])] = filler
        slots.append([(starts[s], end - s) for s, end in zip(sorted(starts), [*sorted(starts)[1:], spans])])
    for slot, parts in enumerate(draw.sample(slots, len(slots))):
        fits = lambda order: all(
            end - n >= least[end - 1] for (_, n), end in zip(order, accumulate(n for _, n in order))
        )
        parts = next(filter(fits, (draw.sample(parts, len(parts)) for _ in range(100))), parts)
        for (r, n), end in zip(parts, accumulate(n for _, n in parts)):
            out.append(
                r | {"number": slot * spans + end - n, "extra": shape.extra + 32 * max(n - spans_of(r, shape.extra), 0)}
            )
    return out


def layout(shape, filler, lengths=(), least=0):
    """The places of every batch, as (spans, number). They suit requests of such lengths. Without these half are taken as the longest, and half as evenly spread from LEAST on.
    An eighth of the slots or more has room for the longest."""
    if shape.spans == 1:
        return [(1, number) for number in range(shape.slots >> bool(shape.ahead))]
    lengths = lengths or [*range(least, most := 32 * shape.longest - shape.extra), *[most] * (most - least)]
    needs = [shape.longest, *sorted((min((n + shape.extra + 31) // 32, shape.longest) for n in lengths), reverse=True)]
    placed = lambda n: place(
        [
            filler
            | {"prompt": [0] * (32 * max(needs[i * len(needs) // n * (8 * i >= shape.slots)], 2) - 1), "reply": [1]}
            for i in range(n)
        ],
        shape.slots,
        shape.spans,
        0,
        shape.longest,
    )
    most = bisect_left(range(1, shape.slots * shape.spans), True, key=lambda n: not placed(n))
    return sorted(
        (spans_of(x, x["extra"]), x["number"])
        for x in filled(placed(most), Namespace(**vars(shape) | {"extra": 0, "real": bool}), filler)
    )


def deal(waiting, places, count, shape, filler):
    """So many batches, and the requests that are left. Each takes the smallest size with room, at a drawn place.
    Accounts take turns, each with its oldest first."""
    draw, batches, left = SystemRandom(), [[] for _ in range(count)], []
    need = lambda r: min(spans_of(r, shape.extra), shape.spans)
    waiting = sorted(waiting, key=need, reverse=True)
    for size, same in groupby(places, lambda x: x[0]):
        seats = [(batch, number) for _, number in same for batch in batches]
        while waiting and need(waiting[-1]) <= size:
            left.append(waiting.pop())
        left.sort(key=lambda r: (r["turn"], -need(r)))
        ranks = defaultdict(counted)
        left = sorted(left, key=lambda r: next(ranks[r.get("account")]))[::-1]
        for batch, number in draw.sample(seats, len(seats)):
            r = left.pop() if left else filler
            batch.append(
                {key: r[key] for key in r.keys() - {"turn", "account"}}
                | {"number": number}
                | ({"extra": shape.extra + 32 * (size - need(r))} if shape.spans > 1 else {})
            )
    return [sorted(batch, key=lambda r: r["number"]) for batch in batches], left + waiting
