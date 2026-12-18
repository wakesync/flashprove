# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The calls of the two ends, in Python (cpu/TRACE.md). A function's model hands on all that begin with "ends_"."""

import hashlib
import struct

import numpy as np

from functions.ends.gumbel import NOISE_BITS, UNIT
from functions.ends.patterns import STATES
from plan.extra import extra

ANY_STOPS = 2, 11, 200_001, 200_007, 200_008  # the same for all models, or E would tell them apart


def noise_at(request, t, vocabulary, table):
    seed = bytes.fromhex(request["seed"])
    hashes = (hashlib.blake2b(seed + struct.pack("<IIB", t, j, 64)).digest() for j in range(-(-vocabulary // 16)))
    word = np.frombuffer(b"".join(hashes), "<u4")[:vocabulary].astype(np.int64)
    a = np.minimum(word, 2**32 - 1 - word)
    k = np.minimum(a, 2**31 - 1 - a)
    e = np.frexp(k)[1]
    return table[(a >> 30 << 15) + (e << 10) + (k << 11 >> e) % 1024] * request["temperature"] >> 8


def choice(logits, request, t, table):
    """A writer's token, from logits in nats."""
    return (np.floor(logits * 2**UNIT) + noise_at(request, t, len(logits), table)).argmax()


def shared(request):
    return 32 * request.get("shared", 0)


def own_tokens(request):
    return (request["prompt"] + request["reply"])[shared(request) :]


def judged(request):
    """Among the rows that it takes."""
    first = len(request["prompt"]) - 1 - shared(request)
    return range(first, first + len(request["reply"]))


def placed(args, config, cards):
    """The requests in the call's slots: card, slot, the rows that it takes, and the request."""
    for i, request in enumerate(config["request_lines"]):
        if config.get("spread"):  # Its rows begin on the first card.
            rows, slot = args["rows"] * args.get("parts", 1), request.get("number", i) - args["first"]
            yield from (
                (card, slot, slice(-card * rows, rows), request) for card in range(cards) if 0 <= slot < args["slots"]
            )
            continue
        number, spans = request.get("number", i), args.get("spans", 1)
        slot, card = divmod(number // spans - args["first"] * cards, cards)
        start, n = number % spans * 32, (
            len(own_tokens(request)) + request.get("extra", 0) if spans > 1 else args["rows"]
        )
        if 0 <= slot < args["slots"]:
            yield card, slot, slice(start, min(start + (n + 31) // 32 * 32, args["rows"])), request


def unseen(starts, last):
    """By slot, query and key, whether the key is an earlier one of another text."""
    n = starts.shape[1]
    return (
        np.arange(n) < starts[..., None]
        if last is None
        else np.arange(n)[:, None] // 32 > np.repeat(last, 32).reshape(-1, 1, n)
    )


def lay(out, planes, entries=1):
    """Fills a table whose places hold so many runs of 32 entries."""
    words = np.stack(
        [np.packbits(p.astype(np.uint8).reshape(-1, entries, 32), -1, "little").view("<u4") for p in planes], 2
    )
    out = out.reshape(len(words), -1)
    out[:] = 0
    out[:, : entries * len(planes)] = words.reshape(len(words), -1)


def planes_of(table, count, width, entries):
    """The reverse, for a table of so many entries."""
    words = table.reshape(count // 32 // entries, -1)[:, : entries * width].reshape(-1, width)
    return np.unpackbits(np.ascontiguousarray(words.T).view(np.uint8), -1, bitorder="little")


def bits(x, width):
    return [x >> i & 1 for i in range(width)]


def tokens(args, config, out):
    out = out.reshape(len(out), -1, args["rows"])
    out[:] = 0
    for card, slot, rows, request in placed(args | {"first": 0, "slots": out.shape[1]}, config, len(out)):
        x = own_tokens(request)[args["ahead"] :][: rows.stop - rows.start]
        out[card, slot, rows][: len(x)] = x


def onehot(args, config, tokens, list, table):
    list[:] = tokens // args["divisor"] % args["size"]
    lay(table, [list == i for i in range(args.get("planes", args["size"]))])


def lines(args, config, tokens, weights, out):
    out[:] = weights.reshape(-1, out.size // tokens.size)[tokens].reshape(out.shape)


def as_logits(args, raw):
    return raw.view("<i4" if args["width"] <= 32 else "<i8").reshape(len(raw), args["slots"], args["rows"], -1)


def logits(args, config, X, weights, logits):
    X = X.reshape(len(X), -1, args["rows"], args["length"])[:, args["first"] :][:, : args["slots"]]
    as_logits(args, logits)[..., : args["used"]] = (
        args.get("gain", 1) * X @ weights.reshape(-1, args["length"])[: args["used"]].T
    )


def wide_logits(args, config, weights, **bufs):
    logits(args | {"used": weights.size // args["length"]}, config, weights=weights, **bufs)


def counted(args, logits):
    """The logits, less what a token loses if the model lacks it, and the number of their bits that the score leaves out."""
    logits = as_logits(args, logits).astype(np.int64)
    logits[..., args["used"] :] = logits[..., args["used"] :] * (args["width"] > 32) + (-1 << args["width"] - 1)
    return logits, args["unit"] - UNIT


def own_rows(args, array):
    return array.reshape(len(array), -1, args["rows"], 1)[:, args["first"] :][:, : args["slots"]].astype(np.int64)


def by_row(args, rows):
    """The next token's rounded logit, its noise, and the largest noisy logit."""
    return np.moveaxis(np.ascontiguousarray(rows).view("<i8").reshape(len(rows), args["slots"], -1, 3), -1, 0)


def judged_rows(args, config, cards):
    """Each with its request and its position there."""
    first, part = divmod(args["first"], args.get("parts", 1))
    for card, slot, span, request in placed(args | {"first": first}, config, cards):
        for t in (t for t in judged(request) if (span.start + t) // args["rows"] == part):
            yield (card, slot, (span.start + t) % args["rows"]), request, shared(request) + t


def clear_rows(args, config, next):
    """Where a question ends with the all-clear word."""
    first, part = divmod(args["first"], args.get("parts", 1))
    for card, slot, span, request in placed(args | {"first": first}, config, len(next)) if "asked" in args else ():
        own, t = divmod(span.start + len(own_tokens(request)) + args["asked"] - 1, args["rows"])
        if own == part and next[card, slot, t] == args["clear"]:
            yield card, slot, t


def plain_noise(args, config, next, table, values, noise):
    next, vocabulary = own_rows(args, next), args["vocabulary"]
    N = np.zeros((*next.shape[:-1], args["lines"]), np.int64)
    for row, request, t in judged_rows(args, config, len(next)):
        N[row][:vocabulary] = noise_at(request, t, vocabulary, table[0].astype(np.int64)) + (
            np.arange(vocabulary) < next[row]
        )
    for row in clear_rows(args, config, next):
        N[row][: args["clear"]] = 1
    values[:] = N.reshape(values.shape)
    lay(noise, bits(N, NOISE_BITS), args["pieces"] * args["entries"])
    return N


def noise(args, config, next, table, logits, **outputs):
    slots, first = outputs["rows"].shape[1] // (24 * args["rows"]), args.get("skip", 0)
    views = {role: a.reshape(len(a), slots, -1)[:, first : first + args["slots"]] for role, a in outputs.items()}
    made = {role: np.zeros((len(a), a[0].size), a.dtype) for role, a in views.items()}
    noisy_slots(args, config, next, table, logits, made["values"], made["noise"], made["rows"])
    if "margins" in made:
        margins(args, config, logits, made["noise"], made["rows"], made["margins"])
    for role, a in views.items():
        a[:] = made[role].reshape(a.shape)


def noisy_slots(args, config, next, table, logits, values, noise, rows):
    N = plain_noise(args, config, next, table, values, noise)
    (logits, low), next, vocabulary = counted(args, logits), own_rows(args, next), args["vocabulary"]
    words = [
        *(np.take_along_axis(x, next, -1) for x in (logits >> low, N)),
        ((logits >> low) + N)[..., :vocabulary].max(-1, keepdims=True),
    ]
    rows[:] = np.concatenate(words, -1).astype("<i8").reshape(len(rows), -1).view(np.uint8)


def margins(args, config, logits, noise, rows, margins):
    logits, cut = counted(args, logits)
    values = 2 ** np.arange(NOISE_BITS) @ planes_of(noise, logits.size, NOISE_BITS, args["pieces"] * args["entries"])
    margin = (by_row(args, rows)[2][..., None] + 1 - values.reshape(logits.shape) << cut) - 1 - logits
    margin[..., args["vocabulary"] :] = 0
    assert margin.max() < 2 ** args["width"], "a margin is too wide"
    lay(margins, bits(margin, args["width"]), args["entries"])


def score(args, config, rows, next, words, score, margins=None):
    """Without margins, the words rest and chosen have no planes."""
    unit, spans, low = UNIT, args.get("spans", 1), args["unit"] - UNIT
    clip, edge, high = 11 << unit - 2, 1 << unit - 1, args["width"] - low
    chosen, noise, best = by_row(args, rows)
    gaps, next = best - chosen - noise, own_rows(args, next)
    high *= margins is not None
    planes = (
        [] if margins is None else planes_of(margins, gaps.size * args["lines"], args["width"], args["entries"])[:low]
    )
    lowest = [1 - np.take_along_axis(plane.reshape(*gaps.shape, -1), next, -1) for plane in planes]
    counts, end, pad, spare = np.zeros((4, *gaps.shape), np.int64)
    scores = np.zeros((*gaps.shape, 3), np.int64)
    for card, slot, rows, request in placed(args, config, len(gaps)):
        at, t, m = (card, slot, rows), np.arange(rows.stop - rows.start), len(request["reply"])
        own = gaps[at][judged(request)]
        total, outliers, E = (
            np.minimum(own, clip).sum(),
            (own > clip).sum(),
            own[-1] < edge and request["reply"][-1] in request.get("stops", ANY_STOPS),
        )
        G = min(g for g in [0, *((m + 128) << unit >> shift for shift in range(4, 9)), m * clip] if g >= total)
        K = min(k for k in [0, 1 + m // 1024, m] if k >= outliers)
        G, K, E = (m * clip, m, False) if "highest" in args else (G, K, E)
        counts[at], end[at], scores[at] = np.isin(t, judged(request)), E & (t == judged(request)[-1]), (G, K, E)
        pad[at][judged(request)], spare[at][judged(request)] = (
            np.clip(G - total - t[:m] * clip, 0, clip),
            t[:m] < K - outliers,
        )
    near, far = counts * np.minimum(gaps, clip), counts * (gaps > clip)
    score[:] = scores[:, :, :: args["rows"] // spans].reshape(score.shape).tolist()
    lay(
        words,
        [
            *bits(near, unit + 2),
            *bits(np.where(end, edge - 1, clip) - near, unit + 2),
            *bits(gaps - near, high),
            *bits(pad, unit + 2),
            counts - far,
            far,
            end,
            spare,
            *bits(noise, NOISE_BITS),
            *lowest,
            *bits(chosen + 2**high, high and high + 1),
        ],
    )


def question(args, config, question, tokens, steps):
    steps[:] = 0
    by_slot = steps.reshape(len(steps), -1, args["rows"])
    for card, slot, rows, request in placed(args | {"first": 0, "slots": by_slot.shape[1]}, config, len(steps)):
        after = np.arange(rows.stop - rows.start) + 1 - len(own_tokens(request))
        assert after[-1] >= question.size - 2, "a request has no room for the question"
        by_slot[card, slot, rows] = after.clip(0, question.size - 1)
    tokens += question[0].astype(np.uint32)[steps]


def patterns(args, config, steps, states, flags, parent=None):
    flags[:], states[:] = 0, 0
    by_slot = flags.reshape(len(flags), -1, args["rows"])
    by_slot[..., :: args["rows"] // args["spans"]] = 6
    for card, slot, rows, request in placed(args | {"first": 0, "slots": by_slot.shape[1]}, config, len(flags)):
        t = np.arange(rows.stop - rows.start)
        by_slot[card, slot, rows] = (
            np.isin(t, judged(request)) + 2 * (t == judged(request)[0] + 1) + 6 * (shared(request) + t == 0)
        )
    if "question" in args:  # From bit 3 on: 0 where a piece's question ends, 1 in a judged row, and otherwise 63.
        flags += 8 * (63 - 62 * (flags & 1))
        for card, slot, rows, request in placed(args | {"first": 0, "slots": by_slot.shape[1]}, config, len(flags)):
            if request["seed"].lower() == "f" * 64:
                by_slot[card, slot, rows.start + len(own_tokens(request)) + args["question"] - 1] %= 8
    steps = steps.reshape(flags.size, -1, STATES)
    states = states.reshape(flags.size // 32, -1, steps.shape[1], 32)
    for row, run, i in np.ndindex(flags.size, *states.shape[1:3]):
        before = (
            row - 1 if parent is None or row % 32 else row - row % args["rows"] + 32 * int(parent.flat[row // 32]) + 31
        )
        if not flags.flat[row] & 2 << run:
            states[row // 32, run, i, row % 32] = steps[before, i, states[before // 32, run, i, before % 32]] % STATES


def numbers(args, config, values, table):
    lay(table, bits(values, 32 * table.size // values.size))


def closing(args, config, steps, rows):
    found = (steps.reshape(*rows.shape, 32) == args["step"]) | (np.arange(32) == 31)
    rows[:] = 32 * np.arange(rows.shape[1]) + found.argmax(-1)


def answer(args, config, logits, rows, steps, next):
    for (card, i), row in np.ndenumerate(rows):
        own = as_logits(args, logits)[card, 0, i, : args["used"]] >> args["unit"] - UNIT
        if steps[card, row] == args["step"]:
            next[card, row] = own.argmax()


def call(name, args, bufs, config):
    if config.get("spread") and name in ("ends_tokens", "ends_question", "ends_patterns", "ends_score"):
        return extra("functions.planes.model").in_order(name, args, bufs, config)
    globals()[name.removeprefix("ends_")](args, config, **bufs)
