# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a frame takes (spec/TAKEN.md). A class's "written" has, by family and size, the runs [low, high, step] that the text admits."""

import json
import os
import re
from contextlib import suppress
from fractions import Fraction
from hashlib import blake2b
from pathlib import Path

from functions.menu import classes
from statement.required import weights

SCHEMES = dict(ints="int_transformer", super="int_hybrid", wide="int_general")
WIDEST = 5632  # functions/ints/norm.cu
SIZES = dict(  # the field, its step, least and most
    ints=dict(
        width=("d_model", 512, 512, WIDEST),
        key_heads=("Attention.kv_heads", 4, 4, 32),
        queries=("Attention.heads / kv_heads", 1, 1, 16),
        dense=("MLP.hidden", 128, 128, 2**15),
        neurons=("MoE.expert.hidden", 128, 128, 2**13),
        experts=("MoE.experts", 32, 32, 512),
    ),
    super=dict(
        width=("d_model", 512, 512, 5120),
        key_heads=("Attention.kv_heads", 1, 1, 32),
        queries=("Attention.heads / kv_heads", 4, 4, 16),
        groups=("Mamba2.groups", 1, 1, 8),
        members=("Mamba2.heads / groups", 2, 2, 16),
        experts=("MoE.experts", 8, 8, 512),
        picks=("MoE.top_k", 1, 1, 24),
        neurons=("MoE.expert.hidden", 256, 256, 2**13),
        shared=("MoE.shared.hidden", 256, 256, 2**13),
        latent=("MoE.latent", 1024, 1024, 1024),
    ),
    wide=dict(
        width=("d_model", 512, 512, WIDEST),
        heads=("Attention.heads", 4, 4, 128),
        dense=("128 TiledMLP.dense_tiles", 128, 128, 2**15),
        neurons=("128 TiledMLP.expert_tiles", 128, 128, 2**13),
        ranked=("TiledMLP.experts", 8, 8, 256),
        chosen=("TiledMLP.top_k", 1, 0, 8),
        window=("window.length", 1, 1024, 8191),
    ),
)
HEADS = dict(ints=255, super=256, wide=128)  # functions/ints/update.cu, functions/super/linear.cuh
# By a key's length: the fewest and most slots a card, and the pages for tokens in a stage that fit cards at the most.
SEATS = {1024: (2, 36, 652), 4096: (2, 6, 1100), 8192: (2, 2, 1740)} | {2**k: (2, 2, n) for k, n in zip(range(14, 18), (1740, 1740, 1744, 1752))}
FORMS = dict(  # of public numbers, by the word's name
    counts=("MLP.down_scale", "equal numbers from 1, and a multiple in the last group"),
    loudness=("TiledMLP.tile_scale", "equal numbers from 1, and a multiple in the last tile"),
    silu=("piecewise_bits.coefs", "rows of piecewise beside a public gate_scale"),
    join=("Attention.pair_mixing", "one number in all places, or for each head's own scores"),
    together=("HeadNorm.norm_groups", "equal runs of neighbours, the same for q and k"),
    rule=("Router.routing_coefs", "equal columns, with the first three rows 0 from top_k on"),
    last=("bias_block", "d_model / 512 - 1"),
)
OTHER = "{} isn't offered in this form; offered: private, or {}"
BOOSTS = [2**k for k in range(12)]  # writer/whole.cu
CONTEXTS = 1024, 8191, *(2**k for k in range(14, 18))
ALL_ROWS, ROWS, END_ROWS, FAR_PAGES, WORDS = 3096, 128, 24, 1920, 2**26  # rows of tiles for all layers, two, and for embedding or head


def said(low, high, step):
    return f"= {low}" if low == high else f"from {low} to {high} step {step}"


def in_parts(n):
    """Dense neurons lie in up to four equal parts of up to 64 groups."""
    return any(n % (128 * p) == 0 and n <= 2**13 * p for p in range(1, 5))


def sized(c, family, own):
    far, most = "join" in c, lambda key: max((x[1] for x in own.get(key, ())), default=0)
    rules = SIZES[family] | {"depth": ("the number of layers", 1, 1, 48 if far else 64)}
    if family == "super":
        rules["neurons"] = rules["neurons"][0], *[c.get("grain", 256)] * 2, 2**13
        rules |= {"groups": ("Mamba2.groups", 8, 8, 8)} if far else {}
    for key, (field, step, least, top) in rules.items():
        for x in own.get(key, ()):
            fits = x[0] % step == 0 and (x[0] == x[1] or x[2] % step == 0) and least <= x[0] <= x[1] <= top
            yield fits, f"{field} {said(*x)} isn't offered in {SCHEMES[family]}; offered: {said(least, top, step)}"
    for low, high, step in own.get("members", ()):
        yield {*range(low, high + 1, step)} & {2, 4, 8, 16}, f"Mamba2.heads / groups {said(low, high, step)} isn't offered; offered: 2, 4, 8 or 16"
    for low, high, _ in own.get("dense", ()):
        yield low < high or in_parts(low), f"{rules['dense'][0]} = {low} isn't offered; offered: 128 p g with p up to 4 and g up to 64"
    for key, part in ("queries", "key_heads"), ("members", "groups"):
        yield most("all_" + key) <= 16 * most(part), f"{SIZES['super'][key][0]} over 16 isn't offered"
    yield most("all_queries") <= HEADS[family], f"Attention.heads up to {most('all_queries')} isn't offered in {SCHEMES[family]}; offered: up to {HEADS[family]}"
    yield all(x[0] <= most("experts") for x in own.get("picks", ())), "MoE.top_k over experts isn't offered"
    yield family != "wide" or not far, "int_general isn't offered past a context of 8191"
    yield "window" not in own or "lengths" in c, "Attention.mask = window isn't offered at a context of 1024"


def required(c, own):
    far, lengths = "join" in c, [*map(int, c.get("lengths", [c["positions"]]))]
    yield not own or {"activations", "weights"} <= own.keys(), "require: activations and weights stand together"
    yield not own or far == ("causal_heads" in own), "require causal_heads is due past a context of 8191, and only there"
    yield own.get("causal_heads", 4) in range(4, classes.FAR_HEADS + 1, 4), f"causal_heads.max isn't offered; offered: from 4 to {classes.FAR_HEADS} step 4"
    lines = own.get("activations", ())
    said = [x["length"] for x in lines]
    yield not own or said == [n for n in lengths if n in said] and lengths[-1] in said, f"activations with the weights {[*map(weights, said)]} aren't offered; offered: some of {[*map(weights, lengths)]}, with the last"
    yield all(max(x["tail"]) <= x["max"] for x in lines), "activations.tail is at most max"
    yield all(far == (x.get("merge") not in (None, "none")) for x in lines), "activations.merge is due past a context of 8191, and only there"


def written(c):
    """Ahead of the budgets."""
    n = c["ends"]["vocabulary"]
    yield n in [2**k for k in range(15, 19)], f"vocab = {n} isn't offered in a frame; offered: a power of two from 32768 to 262144, with used_tokens"
    yield c["ends"]["start"] in range(n), f"start_token = {c['ends']['start']} isn't offered in a frame; offered: a token of the vocabulary"
    yield c["cards"] == 8, f"cards = {c['cards']} isn't offered; offered: 8"
    if "written" in c:
        yield (n := c["host"][-1]) in CONTEXTS, f"context = {n} isn't offered in a frame; offered: {', '.join(map(str, CONTEXTS))}"
        yield from required(c, c.get("require") or {})
    yield from stacked(c)
    for family, own in c.get("written", {}).items():
        yield from sized(c, family, own)


def rooms(c):
    return {int(n): classes.in_room(c, n) for n in c.get("lengths", [c["positions"]])}


def pages(room):
    tokens, spans = room["pages"]
    return sum(tokens) + sum(spans) // 32


def slots(n, room):
    """The most that a card takes."""
    _, most, top = SEATS[n]
    return min(most, top * most // pages(room))


def budgeted(c):
    for n, room in rooms(c).items():
        most = SEATS[n][1] * SEATS[n][2] // (16 if n == 1024 else 2)
        yield pages(room) <= most, f"activations: at length {n} a stage has {pages(room)} blocks a token, and cards have room for {most}"
        yield all(x % 8 == 0 < x for key in ("pages", "last_pages", "far_pages") for y in room.get(key, ()) for x in y), "activations has multiples of 8"
        yield all(x[0] <= FAR_PAGES for x in room.get("far_pages", ())), f"causal_heads.max is at most {classes.FAR_HEADS}, and activations.merge {FAR_PAGES}"
    for name, own in c["tiles"].items():
        n, (most, what) = sum(x for _, x in own), (ROWS, "two layers") if name.startswith("tree") else (END_ROWS, f"the {name} (vocab x d_model)")
        yield n <= most, f"weights: {what} take {n} x 2^28 cells, and cards have room for {most}"
    rows = sum(k for name, own in c["tiles"].items() if name.startswith("tree") for _, k in own)
    yield rows <= ALL_ROWS, f"weights: all layers take {rows} x 2^28 cells; offered: up to {ALL_ROWS}, as in the largest keys that have run"
    yield c["words"] <= WORDS, f"the private numbers of so many layers pass {WORDS}"
    scores = min(4 * (room["pages"][0][0] // (room["positions"] // 64 + 1)) for room in rooms(c).values())
    for family, most in HEADS.items():
        own = c.get("written", {}).get(family, {})
        n = max((x[1] for x in own.get("all_queries", ())), default=0)
        yield min(n, scores) <= most, f"Attention.heads up to {n} isn't offered in {SCHEMES[family]}; offered: up to {most}"


def seated(c, model):
    own = rooms(c)
    keys = [(x[2], x[1]) for x in model.get("rooms", ())] or [(c["positions"], model["slots"])]
    yield [n for n, _ in keys] == [n for n in own if n in dict(keys)], f"keys have some of the lengths {', '.join(map(str, own))}, in this order"
    yield model.get("packed", True), "batching is shared in a frame, and past 8191 whole"
    for n, k in keys:
        least, most = SEATS[n][0], slots(n, own[n])
        places = lambda x: 8 * x * min(n, 8192) // n
        step = 1 + (n == 1024)  # Pages of spans hold whole groups of 64.
        yield k in range(least, most + 1, step), f"Key.slots = {places(k)} isn't offered at length {n}; offered: {said(places(least), places(most - most % step), places(step))}"


def tried(c):
    """The trial on drawn members takes minutes, so its yes is noted for this class and code."""
    code = b"".join(x.read_bytes() for top in ("functions", "plan", "statement") for x in sorted((Path(__file__).parents[2] / top).rglob("*.*")) if x.suffix != ".pyc")
    note = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache", "proved-inference/tried") / blake2b(code + json.dumps(c, sort_keys=True, default=str).encode(), digest_size=32).hexdigest()
    if os.path.exists(note):
        return ""
    from functions.menu.drawn import unserved

    if not (why := unserved(c)):
        with suppress(OSError):
            [x.mkdir(0o700, exist_ok=True) for x in note.parents[2::-1]]
            note.touch()
    return why


def served(c):
    """Public numbers in forms that the GPU prover lacks."""
    from statement import narrow

    yield not any(x[0] == "word" and 0 < x[2] >= x[3] - 1 for x in narrow.lines(c)), (
        "a private size wants three values or more, if it has a wider step than its own, serves several fields or layers, or bounds heads or dense neurons from below"
    )
    pins = [x for x in narrow.lines(c) if x[:2] == ("lever", "pin") or "wide/last@" in str(x[1])]
    for _, _, word, _, numbers in (x for x in pins if x[0] == "lever"):
        if (key := word.place.rpartition("/")[2].removeprefix("routed_")) in ("counts", "loudness"):
            first, *more = numbers[max(len(word.masks), 1) :]
            yield first > 0 and {*more[:-1]} <= {first} and sum(more[-1:]) % first == 0, OTHER.format(*FORMS[key])
        yield key != "boost" or "join" not in c or numbers[-1] in BOOSTS, OTHER.format("Attention.score_scale", "past 8K a power of two up to 2048")
    if pins:
        field = (why := tried(c)) and next((x for key, x in FORMS.items() if re.search(rf"[/_]{key}[:@]", why)), None)
        yield not field, OTHER.format(*field or "..")
        yield not why, f"the public numbers aren't offered together: a drawn member breaks a range or leaves what cards hold ({re.sub(r'(py:[0-9]+): .*', r'\1', why or '')})"


def stacked(c):
    from statement import narrow, spec

    for m in spec.read(c["pattern"]).families if "pattern" in c else ():
        yield not any("none" in spec.options(x) and [*spec.nodes(x, "RoPE")] for x in m.once.values()), "a variable for pos is a RoPE, without none"
        for x in (x for y in (m.fields, *m.once.values()) for x in spec.nodes(y, "llama3")):  # Our check in Lean uses 20 digits of pi.
            low, high = (y[1] * Fraction(10) ** y[2] for _, y in x[2][1:3])
            yield spec.get(x, "original_context") <= 2**14 * (high - low), "llama3: original_context is at most 2^14 (high_freq_factor - low_freq_factor)"
    own = spec.read(c["pattern"]).families if "pattern" in c and not c.get("require") else ()
    for stacks in ([y for x in own if spec.get(x.fields, "numerics") == name for y in spec.options(spec.get(x.fields, "layers"))] for name in SCHEMES.values()):
        yield not stacks[1:] or {(x[0], len(x[1])) for x in stacks} == {("list", len(stacks[0][1]))}, "layers: without require lines a choice of stacks, or of families of one scheme, is offered just for one written depth"
    picked, lines = lambda x: "model/spec" in "".join(x[1]), narrow.lines(c) if own else ()
    for mask in "mask/wide_group", "mask/wide_expert":  # Our check in Lean shows no bound there.
        low = any(x[0] == "off" and picked(x) and x[1][-1] == f"!{mask}@0" for x in lines)
        yield not low or {picked(x) for x in lines if f"{mask}+" in str(x)} != {True}, (
            "TiledMLP: without require lines public numbers by expert or expert tile aren't offered, if all layers choose their block, and that size is no variable with its own step for it alone"
        )


def refusals(model):
    c = model["frame"] if type(model["frame"]) is dict else classes.listed(model["frame"])
    c = c | {key: model[key] for key in model.keys() & {"cards"}}
    yield from written(c)
    yield from budgeted(c)
    yield from seated(c, model) if model.keys() & {"slots", "rooms"} else ()
    yield from served(c)


def unserved(c, model):
    """Why a member's sizes can't be proved on cards, or nothing. Toys have smaller steps."""
    own, family = classes.sizes(c, model), model["family"]
    asked = {"experts in eights": own.get("experts", 0) % 8 == 0}
    if family in ("ints", "wide"):
        asked[f"d_model up to {WIDEST}"] = own["width"] <= WIDEST
    if family in HEADS:
        asked[f"up to {HEADS[family]} heads"] = own["queries"] * own["key_heads"] <= HEADS[family]
    if family == "super":
        asked |= {"groups of 2, 4, 8 or 16 heads": own["members"] in (2, 4, 8, 16)}
        asked |= {"a group for each card": own["groups"] == c["cards"] or "join" not in c}
    return next((f"the GPU prover wants {what}" for what, met in asked.items() if not met), None)
