# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What planner, audit, cards and Lean's programs take of all that the texts can say (spec/TAKEN.md). It plans nothing.

on_text comes ahead of the planner's record, and check behind it. Rules are pairs of a test and the words for its miss.
"""

import re
from base64 import b64decode, b64encode
from importlib import import_module
from itertools import product
from math import prod

from statement import guards, spec
from statement.spec import LEVELS, Error, get, kind, options, parts

CHUNK, CLEAR, USUAL_WORK = 8192, 3775, dict(far=24)
FILES = {*"rooms program total keep proof layout receipts room lean".split()}  # of keys and batches
NAME = r"(?!(\d+|own|other|far|record|samples|words|tape\d*|tapes|format|index|proof|ranges|guard|model|prove|constraints|par|spec|.*-total)$|found|.*judge-)\w[\w-]{,23}"
SCORED = dict(unit_bits=10, clip=2816, padding=128, outlier_interval=1024, end_bound=512)
SIZES = {  # step, least and most, where no frame has them (functions/menu/takes.py)
    "ints": {
        "model.vocab": (32, 512, 2**18),
        "model.d_model": (256, 256, 5632),
        "model.context": (1, 1024, 2**18),
        "Attention.heads": (2, 2, 254),
        "Attention.kv_heads": (2, 2, 254),
        "MLP.hidden": (128, 128, 2**15),
        "MoE.experts": (8, 8, 1024),
    },
}


def offered(field, x, what, beside=""):
    return f"{field} = {x if type(x) in (int, str) else spec.shown(x)[:60]} isn't offered{beside and ' ' + beside}; offered: {what}"


def road(s):
    """The function that proves it."""
    own = s.families[0].fields
    if get(own, "numerics") != "bf16":
        return "ints" if not s.union and dict(own[2]).get("range_check") == "keygen" else "menu"
    return "hybrid" if spec.mixes(own) else "far" if get(own, "softmax") == "rounded_scores" else "exact"


def items(s, *names):
    return [x for block in s.blocks for x in block.items.values() if x[1] in names]


def added(s):
    """The tokens of question and prompt."""
    return sum(guards.lengths(s))


def depth(x, above=None):
    """As the planner nests it."""
    if type(x) is str:
        return 0
    return (x[0] != above) + max(depth(x[1], x[0] != "not" and x[0]), *map(depth, x[2:]), 0)


def spelled(name, text, states):
    from statement import regex

    yield text, f"{name}: an expression isn't empty"
    yield prod(max(int(n), 1) for n in re.findall(r"(\d+),?}", text)) <= 4096 and not re.search(r"{\d{5}", text), (
        f"{name}: the counts of repeats multiply to at most 4,096"
    )
    try:
        own, _ = regex.spelled(regex.parse(text)), states(text)
    except ValueError as why:
        raise Error(f"{name}: {why}")
    yield own == text, f"{name}: write the expression as {own}"


def formed(s):
    """What all programs want of constraints."""
    from functions.ends.patterns import CONTROL, automaton
    from functions.ends.spelled import pattern

    for x in items(s, "Regex"):
        if kind(own := get(x, "pattern")) == "text":
            yield from spelled(x[1], own[1], pattern)
            yield get(x, "control") != "read" or spec.start(s) == "any" or not automaton(pattern(own[1]))[0][0, CONTROL], (
                "Regex: beside control = read and a start_token, an expression isn't offered if a control token ahead of the text changes what it finds"
            )
        else:
            yield get(own, "states") == 64, offered("Regex.pattern.states", get(own, "states"), 64)
    for block in s.blocks:
        yield depth(block.flag or "") <= 12, "flag nests at most 12 deep"
    for x in items(s, "Probe"):
        pool, hits = get(x, "pool"), get(x, "min_hits")
        yield pool != "mean" or get(x, "window") == hits == 1, "Probe.window and min_hits aren't offered beside pool = mean"
        yield hits in (1, "private") or pool == "any_token" and hits > 1, offered("Probe.min_hits", hits, "1, private, or more beside any_token")
        for key in "threshold", "min_hits":
            yield (y := get(x, key)) == "private" or abs(y) <= 2**78, offered(f"Probe.{key}", y, "up to 2^78 in size")
    yield not (odd := FILES & spec.of_kind(s.blocks, "Judge").keys()), f"no Judge is named {min(odd, default='')}"
    for key, y in (z for x in items(s, "Scored") for z in x[2]):
        if own := LEVELS.get(key):
            yield y[1] and y[1] == own[: len(y[1])], offered(f"Scored.{key}", y, f"a start of {[*own]}".replace("'", ""))
        yield y == SCORED.get(key, y), offered(f"Scored.{key}", y, SCORED.get(key))


def patterns(s):
    return {(i, get(x, "pattern"), get(x, "control")) for i, block in enumerate(s.blocks) for x in block.items.values() if x[1] == "Regex"}


def classes(x):
    return [x] if type(x) is frozenset else [z for y in x for z in classes(y)] if type(x) in (tuple, list) else []


def suited(s, function):
    """What they want of constraints for this model."""
    own = s.families[0].fields
    used = x if type(x := get(own, "used_tokens")) is int else get(own, "vocab")
    for x in items(s, "Question", "Classifier"):
        yield get(x, "expect") < used, offered(f"{x[1]}.expect", get(x, "expect"), "a used token")
    yield not s.blocks or items(s, "Question", "Judge") or not used <= CLEAR < get(own, "vocab"), offered("used_tokens", used, f"over {CLEAR}", "without a Question at this vocab")
    yield function == "ints" or len({get(x, "expect") for x in items(s, "Question", "Classifier")}) < 2, (
        "Classifier.expect is the Question's, but with range_check = keygen"
    )
    stacks = [y for x in s.families for y in options(get(x.fields, "layers"))]
    for x in (y for x in items(s, "Probe") for y in parts(x) if kind(y) == "tap"):
        yield all(kind(y) == "list" and x[1] < len(y[1]) for y in stacks), f"Probe.at = layer[{x[1]}] wants a public depth that has it"
        lone = len(stacks) == len({get(y.fields, "numerics") for y in s.families}) and get(own, "context") <= CHUNK
        yield function != "menu" or not x[1] or lone, f"Probe.at = layer[{x[1]}] wants one stack a scheme in a frame, and a context up to 8191"
    for x in items(s, "Scored"):
        hottest = 320 if function == "ints" and get(own, "vocab") < 2**18 else 256  # Past it a token that the model lacks could win.
        yield get(x, "max_temperature") <= hottest, offered("Scored.max_temperature", get(x, "max_temperature"), f"up to {hottest}")
    words = 3 * max(len(items(s, "Probe")), 1) + added(s)
    yield 5 * words <= (d := spec.span(s.families[0], get(own, "d_model"))[1]) or function == "menu", (
        f"Question.length and prompt_length: three numbers a probe and these tokens take 5 x {words} channels, and d_model is {d}"
    )


def clearable(g, floats):
    from functions.ends.patterns import STATES, automaton
    from functions.ends.spelled import pattern
    from reference.constraints import holds

    found = {name for name, x in spec.of_kind(g, "Regex").items() if kind(y := get(x, "pattern")) == "text" and automaton(pattern(y[1]))[0][0].min() >= STATES}
    for name, x in spec.of_kind(g, "Probe").items() if not floats else ():
        if type(y := get(x, "threshold")) is int and (get(x, "bias"), get(x, "min_hits")) == ("none", 1) and (y if get(x, "compare") == "mean_at_most" else -y) > 2**64:
            found.add(name)
    free = {*spec.named(g.flag or ())} - found - {*g.reveal, *spec.of_kind(g, "Zero")}
    bits = (dict.fromkeys(g.items, 0) | dict.fromkeys(found, 1) | dict(zip(free, x)) for x in product((0, 1), repeat=len(free)))
    return not found & {*g.reveal} and not ("flag" in g.reveal and not spec.of_kind(g, "Judge").keys() & {*spec.named(g.flag)} and all(holds(g.flag, x) for x in bits))


def taken(s, function, par):
    """What keys at full security take."""
    from functions.ends.spelled import pattern, written

    probes, ahead, judges = items(s, "Probe"), items(s, "Classifier"), items(s, "Judge")
    pools, floats = [get(x, "pool") for x in probes], function not in ("ints", "menu")
    for x in probes:
        yield get(x, "window") <= 64, offered("Probe.window", get(x, "window"), "up to 64")
    yield len(probes) <= (1 if floats else 8), f"more than {1 if floats else 8} of Probe aren't offered" + " in bf16" * floats
    yield not floats or "mean" not in pools, "Probe.pool = mean isn't offered in bf16"
    yield not ahead or function in ("ints", "exact"), "Classifier isn't offered in a frame in int, beside Mamba2 or latent experts, or with rounded_scores"
    for x in items(s, "Question", "Judge"):
        yield (n := get(x, key := "length" if x[1] == "Question" else "question_length")) < 64, offered(f"{x[1]}.{key}", n, "up to 63")
    d = spec.span(s.families[0], get(s.families[0].fields, "d_model"))[1]
    yield function == "menu" or d % 512 == 0 or all(g.tokenizer == "none" for g in s.blocks), offered("d_model", d, "a multiple of 512", "beside a public Regex")
    for file in (s.files[g.tokenizer[1]] for g in s.blocks if g.tokenizer[1] in s.files):
        told = {n: x for x, n in re.findall(rb"^((?:[\w+/]{4})*[\w+/]{2}[\w+/=]{2}) (\d{1,9})$", file.replace(b"_", b"!"), re.M)}
        yield told and written({int(n): b64decode(x + b"==") for n, x in told.items()}) == file, "tokenizer: each token has one line in the plain form, by rising numbers"
        single = [x for x in range(256) if b64encode(bytes([x])) in told.values()]
        yield {10, *range(32, 127)} <= {*single}, "tokenizer: line feed and printable ASCII are tokens, for setup's texts"
        for sets in (classes(pattern(x[1])) for _, x, _ in patterns(s) if kind(x) == "text"):
            read = lambda x: (bool(re.match(rb"\w", bytes([x]))), *(x in y for y in sets))
            yield {*map(read, range(256))} == {*map(read, single)}, "tokenizer: each byte has a token of one byte that the expression reads alike"
        yield max(map(int, told)) < (n := get(s.families[0].fields, "vocab")) > len(told), "tokenizer: its tokens lie under vocab, and one at least is left out, as a control token"
        yield str(spec.start(s)).encode() not in told, "tokenizer: start_token is a control token"
    yield all(clearable(g, floats) for g in s.blocks), "reveal, flag: no text has all these bits 0, as a filler must"
    close = function == "menu" or par and get(par, "batching") == "shared"
    yield ahead or not close or added(s) <= 28, offered("Question.length", added(s), "up to 28, for fillers in two spans", "in shared slots or a frame")
    yield type(x := get(s.families[0].fields, "used_tokens")) is str or x > 261, offered("used_tokens", x, "from 262, for all bytes and control tokens")
    yield added(s) <= 1000, "Question.length and Classifier.prompt_length add up to at most 1,000"
    inner = [x for block in s.blocks for x in block.reveal if block.items.get(x, "  ")[1] not in ("Scored", "Piece", "Judge")]
    yield len(inner) < 10, "reveal: more than nine bits beside Piece aren't offered"
    yield not judges or function == "ints", "Judge is offered beside range_check = keygen alone"
    short = any(get(x, "max_temperature") < 256 or get(x, key)[1] != y for x in items(s, "Scored") for key, y in LEVELS.items())
    yield not (judges and short), "Judge takes all levels of Scored, and max_temperature from 256"
    for x in judges:
        least = get(x, "prompt_length") + get(x, "question_length") + 36
        yield least <= get(x, "max_input") <= 1024, offered("Judge.max_input", get(x, "max_input"), f"{least}, with room for a filler, up to 1024")
        yield get(x, "prompt_length") + get(x, "question_length") <= 1000, "Judge.prompt_length and question_length add up to at most 1,000"
    plain = lambda x: {get(x, key) for key in ("at", "min_hits", "threshold")} == {"private"} and get(x, "pool") == "after_question"
    usual = len(probes) < 2 and all(plain(x) and get(x, "window") == 1 and get(x, "bias") == "none" for x in probes)
    usual &= not any(block.flag for block in s.blocks) and all(kind(x) == "node" for _, x, _ in patterns(s))
    yield usual or function != "far", "rounded_scores takes one private Probe after the question, private patterns and no flag"
    if par:
        keys, whole = get(par, "keys")[1], get(par, "batching") == "whole"
        long = max(get(x, "length") for x in keys) > CHUNK
        yield not (long and ahead + judges), f"Classifier and Judge aren't offered past Key.length = {CHUNK}"
        yield whole or not ahead + judges, "Classifier and Judge take batching = whole"
        yield not judges or [get(x, "length") for x in keys] == [1024], "Judge takes one key, of length 1024"
        few = len(pools) < 2 and "mean" not in pools and all(get(x, "window") == 1 for x in probes)
        yield few or not long, f"past Key.length = {CHUNK} one Probe is offered, without mean and window"
        yield patterns(s) or rows(keys[-1]) <= 1024 or floats or get(s.families[0].fields, "vocab") > CLEAR, f"past Key.length = 1024 a Regex is due at a vocab up to {CLEAR}"


def chunk(s):
    said = (get(x, dict(chunked="length", blockwise="chunk")[x[1]]) for m in s.families for x in spec.nodes(m.fields, "chunked", "blockwise"))
    return min(said, default=CHUNK * any("extended" in parts(m.fields) for m in s.families))


def rows(key):
    return (get(key, "length") + 1) // 32 * 32


def shut(s, function):
    """The rows of the key whose last row would take a factor on queries that it lacks, and is shut."""
    return chunk(s) or (get(s.families[0].fields, "context") + 1) * (function == "menu")


def spread(s, key):
    """Whether a request lies on all cards, in a frame at least its ends."""
    return road(s) in ("ints", "menu") and 0 < chunk(s) < get(key, "length")


def agreed(s, function, par):
    """What all programs want of the parameters."""
    keys, c, context = get(par, "keys")[1], get(par, "commitment"), get(s.families[0].fields, "context")
    names, cards, judge = [get(x, "name") for x in keys], get(c, "cards"), get(par, "judge_key")
    yield names == ["none"] or "none" not in names and len({*names}) == len(names), "Key.name: several keys have distinct names"
    yield names != ["none"] or function != "far", "Key.name is due beside rounded_scores"
    yield get(par, "batching") == "whole" or function != "far", offered("batching", "shared", "whole", "beside rounded_scores")
    for x in {*names} - {"none"}:
        yield re.fullmatch(NAME, x[1], re.A), offered("Key.name", x, "up to 24 letters, digits, _ and -, no number, and no name of a key's files")
    yield [*map(rows, keys)] == sorted({*map(rows, keys)}), "keys stand by rising length"
    yield (judge != "none") + (own := guards.judges(s)) == len(items(s, "Judge")), "judge_key is set just beside a Judge, but for a judge's own key"
    seen = shown(s, function, par)
    yield [*get(par, "shown")[1]] == seen, f"shown = [{', '.join(seen)}] is what these keys show"
    for x in items(s, "Judge"):
        yield names == ["none"], "Judge takes one key without a name, as does judge_key"
        yield from judging(s, function, par, x) if own else ()
    step, last = cards * (1 + len(items(s, "Classifier"))), shut(s, function)
    for x in keys:
        n = get(x, "length")
        yield n == rows(x) - (rows(x) == last) and added(s) + 2 <= n <= context, offered(
            "Key.length", n, f"a multiple of 32{f', or {last - 1} for {last},' * bool(last)} within the context, with room for question, prompt and text"
        )
        yield function != "far" or get(x, "slots") * n == 2 * cards * chunk(s), offered("Key.slots", get(x, "slots"), f"{2 * cards * chunk(s)} / length", "beside rounded_scores")
        yield spread(s, x) or function == "far" or get(x, "slots") % step == 0, offered("Key.slots", get(x, "slots"), f"a multiple of {step}")
    toy = get(c, "toy") == "true"
    yield get(c, "security") == 128, offered("security", get(c, "security"), 128)
    yield get(par, "work") in (range(1, 13) if toy else range(20, 29)), offered("work", get(par, "work"), "20 to 28, in a toy up to 12")
    yield cards in ([8] if not toy else (1, 2, 4, 8) if function in ("ints", "menu") else [2]), offered("cards", cards, "8, in a toy also 1, 2 or 4, but in bf16 2 alone")
    yield toy or 64 <= get(c, "proofs") <= 17_000, offered("proofs", get(c, "proofs"), "64 to 17000")
    yield (x := get(par, "linked")) == "none" or 64 * (not toy) <= x <= get(c, "proofs"), offered("linked", x, "64 to proofs")
    yield from hinted(par, toy)


def judging(s, function, par, x):
    """Of the judge's own key."""
    own, more = s.families[0].fields, get(x, "prompt_length") + get(x, "question_length")
    yield s.blocks == (spec.of_judge(*s.blocks, *s.blocks[0].items),), "a judge's own block has its start_token, and no flag"
    yield function == "ints" and not s.prove, "Judge.model has range_check = keygen"
    yield (get(par, "batching"), get(par, "linked")) == ("whole", "none"), "a judge takes whole slots and no links"
    most, used = get(get(par, "keys")[1][0], "length"), get(own, "used_tokens")
    yield more + 2 <= get(x, "max_input") <= most, offered("Judge.max_input", get(x, "max_input"), f"{more + 2} up to the length of judge_key")
    yield get(x, "expect") < (get(own, "vocab") if used == "all" else used), offered("Judge.expect", get(x, "expect"), "a token that the judge uses")
    yield 5 * (3 + more) <= get(own, "d_model"), f"Judge.prompt_length and question_length take 5 x {3 + more} channels, more than its d_model"
    yield not spread(s, get(par, "keys")[1][0]), "judge_key isn't offered past the judge's chunk"


def hinted(par, toy):
    from plan.matrices import ladder

    known = {(x.slots, x.g, x.width, x.sides) for x in ladder("fixed.txt") if x.sides == 2}
    for x in spec.nodes(par, "Key"):
        for y in () if (own := get(x, "matrices")) == "usual" else own[1]:
            yield y[1] in known, offered("Key.matrices", y, "slots, g, width and 2 of a line of plan/fixed.txt")
    for x in spec.nodes(par, "Key", "Commitment"):
        yield (y := dict(x[2]).get("byte_price", "usual")) == "usual" or toy or 10**4 <= y <= 10**7, offered("byte_price", y, "10,000 to 10,000,000")
        yield (y := get(x, "circuit")) == "search" or len(y[1]) == 5 and 9 <= y[1][0] <= 17 and max(y[1]) <= 512, offered("circuit", y, "a unit from 9 to 17, and four counts up to 512")


def shown(s, function, par):
    keys = get(par, "keys")[1]
    lengths = get(s.families[0].fields, "context") > (rows(keys[0]) if spec.setting(par, "toy") == "true" else 1024) or get(par, "batching") == "shared" or keys[1:] or spread(s, keys[0]) or function == "far"
    served = not guards.judges(s)  # The word pairs covers a judge's keys.
    return [x for x, y in zip(spec.SHOWN, (1, 1, served and lengths, function == "far", served and items(s, "Judge"), 1, get(par, "linked") != "none")) if y]


def sized(s, function):
    yield (n := get(s.families[0].fields, "context")) > 1024 or function != "ints" or not chunk(s), offered("context", n, "over 1024", "beside blockwise")
    if function == "far":
        yield from import_module("functions.far.takes").written(s.families[0])
    for m in s.families:
        yield type(n := get(m.fields, "used_tokens")) is not int or n >= 262, offered("used_tokens", n, "from 262, for all bytes and control tokens")
        for x in spec.nodes(m.fields, "model", "Attention", "MLP", "MoE"):
            for key, y in x[2]:
                if rule := SIZES.get(function, {}).get(field := f"{x[1]}.{key}"):
                    step, least, top = rule
                    yield (n := spec.span(m, y)[1]) % step == 0 and least <= n <= top, offered(field, n, f"{least} to {top}, step {step}")


def notes(s, par):
    """What is taken, and can name a hidden model or cost more than it seems."""
    own, function = s.families[0].fields, road(s)
    if s.union or s.families[0].bounds or any(kind(x) in ("or", "upto") for y in (own, *s.families[0].once.values()) for x in parts(y)):
        told = {
            "a public tap": any(get(x, "at") != "private" for x in items(s, "Probe")),
            "a public pattern, by its tokenizer": any(kind(x) == "text" for _, x, _ in patterns(s)),
            f"expect other than {CLEAR}": {get(x, "expect") for x in items(s, "Question", "Classifier")} - {CLEAR},
            "a start token other than the last": spec.start(s) not in ("any", get(own, "vocab") - 1),
            "short lists of levels": any(get(x, key)[1] != y for x in items(s, "Scored") for key, y in LEVELS.items()),
            "max_temperature under 256": any(get(x, "max_temperature") < 256 for x in items(s, "Scored")),
            "files and numbers by layer": any(kind(x) in ("file", "by_layer") for m in s.families for x in parts(m.fields)),
            "unusual work": par and get(par, "work") != USUAL_WORK.get(function, 23),
            "all public numbers, bounds and parameters that were picked with it in view (slots, proofs, byte_price, circuit, matrices)": True,
        }
        yield from (f"This can name a hidden model: {what}." for what, holds in told.items() if holds)
    if function == "menu" and any(get(x, "state_floor") != "private" for m in s.families for x in parts(m.fields) if kind(x) == "node" and x[1] == "Mamba2"):
        yield "With a public state_floor index --hiding may end in a no."
    if par and (x := get(par, "linked")) != "none" and x > (most := 14_300 if function in ("ints", "menu") else 7_900):
        yield f"Past linked = {most} index may refuse: the plan says how many proofs a copy serves beside its twin."
    if par and get(get(par, "commitment"), "proofs") < 10_000:
        yield "A site has few links, so with few proofs a copy it serves few batches in all."


def meet(*rules):
    if why := next((why for some in rules for holds, why in some if not holds), None):
        raise Error(why)


def on_text(s, par=None):
    """For toys only what their programs want."""
    function, real = road(s), not (par and get(get(par, "commitment"), "toy") == "true")
    meet(*[sized(s, function)] * real, formed(s), guards.offered(s), suited(s, function), *[agreed(s, function, par)] * bool(par), *[taken(s, function, par)] * real)


def keys(model):
    """Slots a card, positions and whether slots are shared, for each key of the planner's record."""
    rooms = model.get("rooms") or [["", model.get("slots"), model.get("positions", 1024)]]
    return [(slots, n, dict(*more[1:]).get("packed", model.get("packed", False))) for _, slots, n, *more in rooms]


def refusals(model):
    if model["function"] in ("ints", "exact", "hybrid") and model.keys() & {"slots", "rooms"} and not model.get("spread"):
        long = model.get("turns", CHUNK) > 1024
        yield long or "rooms" not in model, "Key.name isn't offered at a context up to 1024"
        for _, n, shared in keys(model) * long:
            yield n == 1024 or n >= 2048 + 32 * shared, offered("Key.length", n, "1024, or from 2048 on (shared: 2304)", "at a context over 1024")
    yield from import_module(f"functions.{model['function']}.takes").refusals(model)


def check(model):
    meet(refusals(model))
