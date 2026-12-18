# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The settings of a safeguard for a block of constraints (spec/ENDS.md sections 6, 10 and 11)."""

from functools import partial
from itertools import count

from functions.ends.shape import TAKEN, usual_names
from statement.spec import digest, get, kind, of_kind, served

POOL = dict(any_token="any", last_token="last", after_question="question", mean="mean")
ASKED = ("Question", "length", 1), ("Classifier", "prompt_length", 0)
CLEAR, PATTERNS = 3775, 2


def proved(s):
    """The items whose bits a batch proves, and the flag if it reveals one."""
    own = [*map(served, s.blocks)]
    return {name: x for g in own for name, x in g.items.items() if x[1] != "Scored"}, next((g.flag for g in own if "flag" in g.reveal), None)


def lengths(s):
    """The rows that a key books behind a text and, for a Classifier, ahead of it."""
    return [sum(get(x, key) for x in of_kind(s.blocks, name).values()) or least for name, key, least in ASKED]


def slots(s):
    """The patterns, private ones first, each as its id, or as expression and control."""
    every = [*map(pattern, of_kind(s.blocks, "Regex").values())]
    return [*dict.fromkeys([*range(1 + max((x for x in every if type(x) is int), default=-1)), *every])]


def pattern(x):
    return get(y, "id") if kind(y := get(x, "pattern")) == "node" else (y[1], get(x, "control"))


def revealed(s):
    """The names of a request's bits, from the lowest."""
    (items, flag), pieces = proved(s), of_kind(s.blocks, "Piece")
    shown = [name for g in s.blocks for name in g.reveal if name in items]
    return [x for x in shown if x not in pieces] + ["policy"] * bool(flag) + [x for x in shown if x in pieces]


def committed(blocks, vocab):
    """The settings of probes, question and prompt. What the text lacks stays as a spare that no bit reads."""
    probes, ahead = ([*of_kind(blocks, name).values()] for name in ("Probe", "Classifier"))
    [asked, *_] = *of_kind(blocks, "Question").values(), None
    pools, clear = [POOL[get(x, "pool")] for x in probes], get(asked, "expect") if asked else CLEAR * (vocab > CLEAR)
    windows = {get(x, "window") for x in probes if get(x, "pool") != "mean"} or {1}
    public = lambda key: [None if (y := get(x, key)) == "private" else y for x in probes]
    more = dict(  # each with what needn't be said
        reads=([x and ["output" if y == "final" else y[1] for y in x[1]] for x in public("at")], unsaid := [None] * len(pools)),
        thresholds=(public("threshold"), unsaid),
        counts=([None if pool == "mean" else x for x, pool in zip(public("min_hits"), pools)], unsaid),
        windows=(public("window") * (len(windows) > 1), []),
        comparisons=(public("compare"), [f"{'mean' if x == 'mean' else 'sum'}_at_least" for x in pools]),
        bias=([x is None for x in public("bias")], [False] * len(pools)),
        classifier=(sum(get(x, "prompt_length") for x in ahead), 0),
        behind=(get(ahead[0], "expect") if ahead else clear, clear),
    )
    usual = dict(pools=pools or ["last"], window=min(windows), question=get(asked, "length") if asked else 1, clear=clear)
    return usual | {key: x for key, (x, left) in more.items() if x != left}


def settings(s):
    """The setting safeguard of a record."""

    def unfolded(x):
        if type(x) is str:
            return bits[x]
        op, first, *rest = x
        return [op, *(unfolded(first)[1:] if rest and first[:1] == (op,) else [unfolded(first)]), *map(unfolded, rest)]

    if judges(s):
        return judging(*s.blocks)
    (items, flag), vocab, of = proved(s), get(s.families[0].fields, "vocab"), partial(of_kind, s.blocks)
    found, places = committed(s.blocks, vocab), slots(s)
    J, n = len(found["pools"]), PATTERNS * bool(places or vocab > CLEAR)
    top = len(usual := usual_names(J, n, 0, "classifier" in found)) - 1
    bits = dict(zip(of("Probe"), count()))
    for name, at in dict(Question=J, Saturation=J + 1, Zero=J + 1, Classifier=top - 1, Piece=top).items():
        bits |= dict.fromkeys(of(name), at)
    bits |= {name: J + 2 + 2 * places.index(pattern(x)) + (get(x, "on") == "reply") for name, x in of("Regex").items()}
    assert of("Question") or not ("question" in found["pools"] or of("Classifier")), "only items have bits, and none reads a spare question"
    names = [[name, bits[name]] for name in items if bits[name] < top]
    names.append([next(iter(of("Piece")), "piece"), top])
    shown = [bits[name] for name in revealed(s) if bits.get(name, top) < top]
    spelled = [(None, "skipped") if type(x) is int else x for x in places + [0] * (n - len(places))]
    more = dict(
        expressions=([x for x, _ in spelled], [None] * n),
        joined=([x == "skipped" for _, x in spelled], [True] * n),
        token_bytes=(next((g.tokenizer[1] for g in s.blocks if g.tokenizer != "none"), None), None),
        policy=(flag and (x if type(x := unfolded(flag)) is list else ["and", x]), None),
        names=(names, [[name, i] for i, name in enumerate(usual)]),
        shown=(shown, [*range(top)]),
        unasked=(bool(of("Saturation", "Zero")) and not of("Question"), False),
    )
    return found | {"patterns": n} | {key: x for key, (x, left) in more.items() if x != left}


def judges(s):
    """Whether this is the spec of a judge's own key: a Judge alone, which names the model."""
    return [x[1] == "Judge" and get(x, "model")[1] for g in s.blocks for x in g.items.values()] == [digest(s)]


def judging(g):
    [(name, x)] = g.items.items()
    own = dict(question=get(x, "question_length"), clear=get(x, "expect"), judge=get(x, "prompt_length"))
    return own | dict(pools=["question"], window=1, patterns=0, names=[[name, 1], ["piece" + "_" * (name == "piece"), 3]], shown=[1])


def offered(s):
    """What programs want of the items together, each with the words for its failure."""
    for name in "Scored", "Question", "Classifier", "Saturation", "Zero", "Piece", "Judge":
        yield len(of_kind(s.blocks, name)) < 2, f"a second {name} isn't offered"
    yield not s.blocks or of_kind(s.blocks, "Scored") or judges(s), "a spec without Scored isn't offered"
    yield all(of_kind(g, "Piece").keys() & {*g.reveal} for g in s.blocks if of_kind(g, "Scored")), "a spec without a revealed Piece isn't offered"
    sides = [(pattern(x), get(x, "on")) for x in of_kind(s.blocks, "Regex").values()]
    yield len({*sides}) == len(sides), "a pattern has one Regex for each side"
    yield len(slots(s)) <= PATTERNS, f"Regex: at most {PATTERNS} patterns, with unused ids below the largest"
    yield not (taken := {*TAKEN, "rooms", "program", "total", "keep"} & {name for g in s.blocks for name in g.items}), f"no item is named {min(taken, default='')}"
