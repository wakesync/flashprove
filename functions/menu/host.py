# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The class that proves a spec, by a fixed rule (spec/COMPILER.md). statement/derive.py reads the text.

'written' has by family and size the ranges [low, high, step] that the text admits, and 'places' for each layer its forms: the switches that are on, and the ranges of dense neurons.
"""

import re
from collections import Counter
from functools import cache
from itertools import product
from math import prod

from functions.ints.settings import GROUP
from functions.menu import classes, counts
from functions.menu.counts import ROW
from functions.menu.rules import LAYERS_A_TREE, Menu, engine
from plan.program import ceil_div, round_up
from statement.required import bounds, total
from statement.values import Error

FAMILIES, MOST_SLOTS, USUAL_DEPTH = ("ints", "super", "wide"), 64, 48
BITS, FEW = (12, 10, 8), [8, 4]  # of tiles, and the rows of small ones beside embedding and head
LABEL = 15  # the most bits of a page's address
SIZES = {70_000: (4370, 425), 140_000: (3870, 388), 280_000: (3290, 359), 560_000: (3100, 323), 1_120_000: (2880, 290)}  # kB of a proof, and a layer
SPARE = 2**18  # words for the spec's own rules
SPANS, LAST_SPANS, FAR_SPANS = 1280, (512, 512, 64), (8, 512)  # pages beside written budgets, which serve all sizes
MASKS = dict(  # by size: its mask, and the entries for each of its ones
    ints=dict(queries=("query", 1), key_heads=("head0", 4), neurons=("routed0_groups", GROUP), experts=("expert0", 32)),
    super=dict(
        groups=("group", 1),
        members=("member0", 2),
        queries=("query0", 4),
        key_heads=("key_head", 1),
        experts=("expert", 8),
        picks=("pick", 1),
        neurons=("m0", None),
        shared=("s0_groups", 256),
    ),
    wide=dict(heads=("wide_head0", 4), ranked=("wide_expert", 8), neurons=("wide_group", GROUP), chosen=("L/wide/chosen", 1)),
)


def shaped(context, tokens, start, written):
    """All but the budgets."""
    c = classes.framed(context)
    sizes = {family: [{key: pick(x[i] for x in y) for key, y in own.items()} for i, pick in enumerate((min, max))] for family, own in written.items()}
    steps = [low * (low == high) for low, high, _ in written.get("super", {}).get("neurons", ())]
    picks = min(max(2, sizes["super"][1].get("picks", 0)), c["rooms"]["picks"]) if "super" in sizes else 1  # Pages take no mask on a single chunk.
    at_once = min(classes.LENGTHS[1024][1] * 2**18 // tokens, MOST_SLOTS)
    laid = [x for x in FAMILIES if x in sizes or not classes.serves(c, x)]
    c |= dict(
        layers=max(x[1]["depth"] for x in sizes.values()),
        families=laid,
        ends=dict(vocabulary=tokens, lines=tokens, start=start),
        grain=384 if steps and all(n % 256 and not n % 384 for n in steps) else 256,
        most_picks=picks,
        rooms=c["rooms"] | {"picks": picks},
        usual=dict.fromkeys(["all", *laid], classes.LADDER | {"picks": min(picks, classes.LADDER["picks"])}),
        sizes=sizes,
        written=written,
    )
    c.get("lengths", {"1024": c}).get("1024", {}).update(at_once=at_once, fewer=at_once // 4 - 1)
    c["host"] = [c["layers"], *(int(x in sizes) for x in FAMILIES), picks, c["grain"], tokens // 2**12, context]  # as Lean's line-up has them
    return c


def cut(c, places, least):
    """Without the kinds that no member has in a layer. All have 'least' layers. A family that isn't served goes with any kind."""
    has = {f"layer{i}/{family}/{x}" for family, own in places.items() for i, place in enumerate(own) for on, _ in place for x in on}
    has |= {f"layer{i}/all/identity" for i in (0, *range(least, c["layers"]))}
    lacks = [y for i in range(c["layers"]) for x in classes.kinds(c) if x.split("/")[0] in ("all", *places) and (y := f"layer{i}/{x}") not in has]
    if not lacks and classes.uncut(c) == c:
        return c
    usual = {x: y for x, y in c["usual"].items() if classes.serves(c, x)}
    return c | {"cut": lacks, "usual": usual} | {key: [*filter(usual.get, c[key])] for key in c.keys() & {"families"}}


def with_pages(c, pages):
    """pages has the budgets by length. Other lengths go."""
    if "lengths" not in c:
        return c | pages[str(c["positions"])]
    c = c | {"lengths": {n: x | pages[n] for n, x in c["lengths"].items() if n in pages}}
    last = c["lengths"][max(pages, key=int)]
    return c | {key: last[key] for key in ("pages", "last_pages")} if "join" in c else classes.in_room(c, last["positions"])


def trees(c):
    return [f"tree{i:02}" for i in range(1, (c["layers"] + 3) // LAYERS_A_TREE + 1)]


def in_rows(tiles):
    return [[bits, max(ceil_div(n << bits, ROW), 1)] for bits, n in zip(BITS, tiles)]


def eights(*numbers):
    return [round_up(max(n, 1), 8) for n in numbers]


def required(c, told):
    """With the budgets that the text writes."""
    pages = {}
    for x in told["activations"]:
        pages[n := str(x["length"])] = dict(
            pages=[eights(x["max"], x["checkpoints"]), eights(SPANS, x["row_scalars"])],
            last_pages=[*map(eights, x["tail"], LAST_SPANS)],
        )
        if "join" in c:
            *first, _ = c["lengths"][n]["far_pieces"]
            pages[n]["far_pages"] = [eights(16 * told["causal_heads"] * k, FAR_SPANS[0]) for k in first] + [eights(x["merge"], FAR_SPANS[1])]
    *pairs, last = trees(c)
    ends = [[12, c["ends"]["lines"] >> 14], FEW]
    tiles = dict(embedding=ends, head=ends, small=[]) | dict.fromkeys(pairs, in_rows(told["weights"]["pair"])) | {last: in_rows(told["weights"]["last"])}
    words = round_up(c["words"] * max(c["layers"], USUAL_DEPTH) // USUAL_DEPTH, 2**20)
    return with_pages(c | dict(require=told, tiles=tiles, words=words), pages)


def parted(c, ranges):
    """The parts and groups in which dense neurons lie, as far as others aren't larger in both."""
    most, found = c["columns"] // GROUP, {}
    for n in {n // GROUP for low, high, step in ranges for n in range(low, high + 1, step)}:
        parts = next(k for k in range(1, n + 1) if n % k == 0 and n // k <= most)
        found[parts] = max(found.get(parts, 0), n // parts)
    return [x for x in found.items() if x[0] <= c["rooms"]["dense"] // c["columns"]] or [(0, 0)]


def crossed(family, place):
    """All first blocks with all second ones, and the whole range of dense neurons. In wide that range serves both kinds, with all norms."""
    second = {"plain", "experts", *("attention", "three_bytes", "far") * (family == "super")}
    for first in {frozenset().union(*(x for x, _ in place))} if family == "wide" else {frozenset(x) for x, _ in place}:
        for kind in {frozenset(second & {*x}) for x, _ in place}:
            own = [y for x, ranges in place if family == "wide" or second & {*x} == kind for y in ranges]
            yield sorted(first - second | kind), own and [(min(x[0] for x in own), max(x[1] for x in own), GROUP)]


def largest(c, family, places):
    """The live entries of the model's masks for each of the largest members, and for each place those of its forms, by kinds."""
    (low, high), dense = c["sizes"][family], "L/dense" if family == "ints" else "L/wide/dense"
    form = lambda on, parts, groups: {f"L/{family}/{x}": 1 for x in on} | {dense: parts, dense + "_groups": groups, "L/bytes": 2 + ("three_bytes" in on)}
    places = [tuple({tuple(tuple(form(on, *x).items()) for x in parted(c, ranges)) for on, ranges in crossed(family, place)}) for place in places]

    def pairs(a, b):
        """Two sizes under a bound on their product."""
        return [{a: n, b: min(high[b], high["all_" + a] // n)} for n in range(low[a], high[a] + 1, MASKS[family][a][1])] if "all_" + a in high else [{}]

    ends = {"d0": high["width"] // c["channels"], f"start/{family}/family": 1, "head_byte": 3 if family == "super" else 1}
    both = product(pairs("queries", "key_heads"), pairs("members", "groups"))
    yield [{mask: (high | x | y).get(key, 0) // (grain or c["grain"]) for key, (mask, grain) in MASKS[family].items()} | ends for x, y in both], places


def small(c, family, far=None):
    """The same for the audit's samples, with all switches on, or with far layers at this place of a group alone."""
    on = {x for part in Menu.KINDS[family].PARTS for x in part} | {"far", *"qko", "down"}
    sizes = dict(width=c["channels"], groups=c["cards"], chosen=c["rooms"]["ranks"]) | {key: x or c["grain"] for key, (_, x) in MASKS[family].items() if key not in ("groups", "chosen")}
    return largest(c | {"sizes": {family: [sizes] * 2}}, family, [[(on - ({"far", "attention"} if far not in (None, i % 4) else set()), [[GROUP] * 3])] for i in range(c["layers"])])


def needs(costs, members):
    """The most by place. Each layer counts with its dearest kinds, and each term with its largest sizes, as in Lean's check."""
    found, by_layer = Counter(), {}
    for place, terms in costs.items():
        for factor, *masks in terms:
            layer = next((int(x[1]) for mask, _ in masks if (x := re.match(r"mask/layer(\d+)/", mask))), None)
            by_layer.setdefault((place, layer), []).append((factor, *((mask[5:].replace(f"layer{layer}/", "L/"), n) for mask, n in masks)))
    for wholes, places in members:
        term = cache(lambda x, forms: max(total([x], lambda key: (whole | dict(y)).get(key, 0)) for whole in wholes for y in forms))
        own, most = Counter(), cache(lambda terms, kinds: max(sum(term(x, forms) for x in terms) for forms in kinds))
        for (place, layer), terms in by_layer.items():
            own[place] += most(tuple(terms), places[layer] if layer in range(len(places)) else (((),),))
        found |= own
    return found


def cramped(c):
    """The require lines that leave the audit's samples no room."""
    lines = [*bounds(c)]
    found = needs(dict(enumerate(x[2] for x in lines)), [y for x in c["families"] for k in (range(4) if "join" in c else [None]) for y in small(c, x, k)])
    return [f"require {what}: {most} isn't offered; offered: from {found[i]}" for i, (what, most, _) in enumerate(lines) if found[i] > most]


def unheld(c, places):
    """The places that no line bounds, and that lack room for the largest members."""
    n, room = c["layers"], classes.in_room(c)
    spans = lambda kind, t: room["far_pages"][int(kind[3:])][1] if kind[:3] == "far" else room["last_pages"][min(t - n, 3) - 1][1] if t > n else room["pages"][1][0]
    most = {x: spans(x[0][:-6], x[1]) for x in counts.pages(room) if re.fullmatch(r"(prescribed|far\d+) spans", x[0])}
    most |= {(x, 12): c["tiles"][x][0][1] * ROW >> 12 for x in ("embedding", "head")}
    costs = counts.pages(room) | counts.tiles(c)
    found = needs({x: costs[x] for x in most}, [y for x in places.items() for y in largest(c, *x)])
    return [f"the frame lacks room for the largest members ({x[0]}); offered: lower bounds on sizes" for x in most if found[x] > most[x]]


def sized(c, places):
    """With budgets for the largest members and the samples."""
    members = [y for x in places.items() for y in largest(c, *x)] + [y for x in c["families"] for y in small(c, x)]
    n, pages = c["layers"], {}
    if "join" in c and (far := max(needs({i: x[2] for i, x in enumerate(bounds(c | {"require": {"causal_heads": 0}}))}, members).values())) > classes.FAR_HEADS:
        raise Error(f"Attention.heads: {far} with mask = causal in a group of layers aren't offered; offered: up to {classes.FAR_HEADS} (require causal_heads)")
    for length in c.get("lengths", [str(c["positions"])]):
        found = needs(counts.pages(classes.in_room(c, length)), members)
        most = lambda kind, first=0, end=2 * n + 9: eights(*(max(found[f"{kind} {x}", t] for t in range(first, end)) for x in ("tokens", "spans")))
        pages[length] = dict(
            pages=[[*x] for x in zip(most("prescribed"), most("hashed"))],
            last_pages=[most("prescribed", n + 1, n + 2), most("prescribed", n + 2, n + 3), most("prescribed", n + 3)],
        )
        if "join" in c:
            pages[length]["far_pages"] = [most(f"far{i}") for i in range(len(c["lengths"][length]["far_pieces"]))]
    found = needs(counts.tiles(c), members)
    tiles = {name: in_rows(found[name, bits] for bits in BITS) for name in ("embedding", "head", *trees(c))}
    c = c | {"tiles": tiles | {name: [tiles[name][0], FEW] for name in ("embedding", "head")} | {"small": []}}
    rooms = c.get("lengths", {0: c}).values()
    lines = [[*x] for x in sorted({(*y,) for x in (c, *rooms) for y in x["engine"].get("index_list", ())})]
    for x in c, *rooms:  # Those of full classes are only offered.
        x["engine"] = x["engine"] | {"index_lines": []} | ({"index_list": lines} if lines else {})
    c = with_pages(c, pages)
    return c | {"words": counted_words(c)}


def counted_words(c, depth=4):
    """A bound on the words: fitted numbers, masks, and the labels of tiles and pages."""
    brief = {key: x for key, x in classes.in_room(classes.uncut(c)).items() if key != "pattern"} | {"layers": depth}
    model, options = next(classes.samples(brief)), engine(False) | c["engine"] | {"tiles": tuple((x, None) for x in BITS)}
    told = Menu(brief, model, trial=True, plan=False).F.program.told.axes
    times = lambda name: c["layers"] if name.startswith("layer1/") else not re.match(r"layer\d", name)
    runs = [prod(on.values()) for name, on in told.items() for _ in range(times(name))]
    labels = Counter()
    for w in (w for w in Menu(brief | {"tiles": {"small": []}}, model, steps=False, **options).F.commitments if w.name != "safeguard"):
        for r in (r for r in w.long_rows.regions if r.bits):
            labels |= Counter({(w.name[:4], r.bits, 0): len(r.shapes), (w.name[:4], r.bits, 1): 2 * max(s.bits - r.bits for s in r.shapes)})
    runs += [(rows * ROW >> bits) * labels[name[:4], bits, i] for name, own in c["tiles"].items() for bits, rows in own for i in range(2)]
    pages = sum(
        (c["layers"] + 9) * sum(map(sum, x["pages"])) + ceil_div(c["layers"], c.get("group", 1)) * sum(map(sum, x.get("far_pages", ())))
        for x in c.get("lengths", {0: c}).values()
    )
    return round_up(sum(runs) * 9 // 8 + 2 * LABEL * pages + SPARE + sum(sorted(runs)[-c["cards"] :]), 2**20)  # A run begins anew on the next card.


def priced(c, length, slots):
    """The least price of a byte at which a key's proof keeps its limit. Fewer families have fewer rounds, and the head's turns are ticks too."""
    c = classes.in_room(c, length)
    usual, at_once, fewer, *_ = classes.LENGTHS.get(length) or [c[key] for key in ("slots", "at_once", "fewer")]
    more = ceil_div(slots + c["fewer"], c["at_once"]) - ceil_div(usual + fewer, at_once)
    deep = c["layers"] * (34 + 3 * (len(c["families"]) - 1)) / 40 + more * 3 / 4
    price = next((price for price, (fixed, each) in SIZES.items() if fixed + each * deep <= 24_800), max(SIZES))
    return price * c["engine"]["byte_price"] // min(SIZES)
