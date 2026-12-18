# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The audit refuses a program once two things share a secret entry or a coin, a mask or tail is changed, a coin comes early, or a test is left out.

    PYTHONPATH=. python3 tests/masks.py PROGRAM...

Each fault is tried on every program that has the lines for it. The variable ONLY picks faults by a pattern.
"""

import json
import os
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from multiprocessing import get_context
from pathlib import Path
from tempfile import TemporaryDirectory

from plan.audit import audit
from plan.audit.common import PRIME, SMALL
from plan.audit.report import reader
from plan.named import tagged


def line(op, *keys, n=0, **values):
    return [x for x in lines[1:] if x["op"] == op and all(map(x.get, keys)) and x | values == x][n]


def stream(view):
    return line("random", out=view["b"])


def tail(n=0):
    return stream(line("commit", n=n)["tail"])


def masks(op="lanes"):
    return stream(line(op)["masks"])


def kept(n=0):
    return stream(line("open", "keep", "tail", n=n)["tail"])


def late():
    return [
        x
        for x in lines[1:]
        if x["op"] == "random" and x["key"] == "proof" and line("buf", name=x["out"])["kind"] == "planes"
    ][0]


def pad():
    """The line that puts the rows g' and g'' into the last message."""
    sent = line("send", n=-1)["in"]["b"]
    return [x for x in lines[1:] if x["op"] == "copy" and x["out"]["b"] == sent][-1]


def on_digits(n):
    """The n-th term on the last N's digits."""
    half = [x for x in lines[1:] if x.get("scale") == 2 and x["tag"].endswith("fingerprint")][-1]["out"]
    at = half | {"o": half["o"] - 128 // lines[0]["cards"]}
    terms = [x for x in lines[1:] if x["op"] == "sum" and x["out"] == at]
    return [x for x in terms if x["in"] == [*{str(x["in"]): x for x in terms}.values()][n]["in"]]


def on_spelled():
    """The terms on the first binary masks' bits, their weights first."""
    laid = line("unpack", **{"in": shared(line("bitfold")["masks"])})
    return [
        x
        for x in lines[1:]
        if x["op"] == "sum"
        and x["out"]["b"].startswith("weights.")
        and (x["dims"], x["out"].get("o", 0)) == ([laid["n"], 128], laid["out"].get("o", 0))
    ]


def last_like(x):
    return [y for y in lines[1:] if y["op"] == "sum" and y["tag"] == x["tag"] and y["in"][1:2] == x["in"][1:2]][-1]


def on_shown():
    return [x for x in lines[1:] if x["op"] == "sum" and re.match("..weights.*shown", str([y["b"] for y in x["in"]]))]


def shared(spot):
    return next(x["in"] for x in lines[1:] if x["op"] == "unpack" and x["in"]["b"] == spot["b"])


def parting():
    """The last one with masks before a bare one."""
    rounds = [x for x in lines[1:] if x["op"] == "sumcheck"]
    return [x for x, y in zip(rounds, rounds[1:]) if "masks" in x and "masks" not in y][0]


def worded_factor(after=False):
    """In the class alone."""
    rows = [*map(json.loads, beside["class"])][1:]
    bare = [x for x in rows if x["op"] == "sumcheck" and "maskw" not in x][-after]
    name = bare["coef"]["b"] if after else bare["summands"][0]["in"][0]["b"]
    x = [x for x in rows if x["op"] == "sum" and name in [y["b"] for y in (x["in"] if after else [x["out"]])]][0]
    x["in"].append([y for y in rows if y["op"] == "words"][0]["out"] | {"s": [0] * len(x["dims"])})
    beside["class"][1:] = (json.dumps(y, separators=",:") + "\n" for y in rows)


def before_steps():
    first = [x for x in lines[1:] if x["op"] == "call" and x["args"].get("file", "").startswith("tapes/")][0]
    return [x for x in lines[1 : lines.index(first)] if x["op"] == "sum"]


def on_signs(power):
    """The last term on them, or on their squares."""
    return writing(signs_summand(power)[1]["in"][0], "sum")[-1]


def signs_summand(power):
    return [
        (x, s)
        for x in lines[1:]
        if x["op"] == "sumcheck"
        for s in x["summands"]
        if s["in"][-1]["b"].startswith("signs.") and s["in"][-1].get("pow", 1) == power
    ][0]


def cleared(planes):
    return [x for x in lines[1:] if x["op"] == "copy" and x["out"]["b"] == planes["out"][0]][0]


def sealed(*words, **values):
    return line("weighindex") and line(*words, **values)


def padding(name):
    return [x for x in lines[1:] if x["op"] == "copy" and x["out"]["b"].startswith(name) and line("tie", "skip")][0]


def sampling(name="sample.", of="given"):
    points = {x["z"]["b"] for x in lines[1:] if x["op"] in (of, "tie" * (of == "given"))}
    made = {x["out"]["b"] for x in lines[1:] if x["op"] == "powers" and x.get("x", {}).get("b") in points}
    return [
        x
        for x in lines[1:]
        if x["op"] == "sum" and "v" in x["who"] and name in str(x["in"][-1:]) and x["in"][-1]["b"] in made
    ]


def resting():
    return [x for x in lines[1:] if x["op"] == "sum" and "v" in x["who"] and "mix of rests" in str(x["in"])]


def on_tail():
    made = line("powers", out={"b": sampling(of="commit")[0]["in"][-1]["b"]})
    return [x for x in lines[1 : lines.index(made)] if x["op"] == "powers"][-1]


def ahead():
    return line("powers", out={"b": sampling("ahead.", "commit")[0]["in"][-1]["b"]})


def after(x, op, **fields):
    lines.insert(lines.index(x) + 1, dict(op=op, who="p", tag="") | fields)


def checked_on(other, *more):
    """A buffer of zeros takes the place of the last check's."""
    own = line("buf", name=(name := (x := line("check", who="v", n=-1))["in"]["b"]))
    x["in"] = {"b": (other := other.format(name))}
    after(own, "zero", who="v", out=other)
    for y in other, *more:
        lines.insert(lines.index(own) + 1, own | {"name": y.format(name.rpartition(".")[2])})


def escaped(text):
    return re.sub(r'(\d)~"', r'\\u003\1"', text).replace('~"', '"')


def overwrite(x):
    after(x, "eq", out={"b": x["out"]}, n=1, r=line("given")["z"])


def share(x):
    line("buf", name=x["out"])["each"] = False


def change(key, old, new):
    for x in (x for x in lines if x.get(key) == old):
        x.pop(key) if new is None else x.update({key: new})


def reading(name, op="sum", **values):
    return [x for x in lines[1:] if x["op"] == op and x | values == x and f'"{name}"' in json.dumps(x["in"])]


def writing(view, op="sum"):
    return [
        x
        for x in lines[1:]
        if x["op"] == op
        and x["out"] in (view["b"], x["out"] | {"b": view["b"]} if op != "coins" and op != "bytes" else 0)
    ]


def early(x, root):
    """Moves a line of coins before the latest such root."""
    at = max(i for i, y in enumerate(lines[: lines.index(x)]) if y.get("op") == root)
    lines.remove(x), lines.remove(buf := line("buf", name=x["out"]))
    lines[at:at] = [buf, x]


def level(key, op="gram"):
    return [
        x
        for x in lines[1:]
        if x["op"] in ("unroll", "windows")
        and line(op, "mix")[key]["b"] in (x["out"], x["out"][:0] if x["op"] == "windows" else x["out"]["b"])
    ][0]


def following(x, op, n=0, **values):
    return [y for y in lines[lines.index(x) :] if y["op"] == op and y | values == y][n]


def form(size, width):
    """The constants that weigh the advice's planes, with digits of this width."""
    return (
        line("advice")
        and [
            x
            for x in lines[1:]
            if x["op"] == "const" and len(x["data"]) == size and max(map(int, x["data"][:128])) == 2 ** (width - 1)
        ][0]
    )


def range_term():
    copy = reading(form(256, 126)["out"], "copy")[0]
    return [x for x in lines[lines.index(copy) :] if x["op"] == "sum" and x["out"]["b"].startswith("theta.")][0]


def blank():
    return [x for x in lines[1:] if x["op"] == "sum" and x["tag"].endswith("blank")]


def starting(op, out, *names, tag=""):
    """Lines by the beginnings of their buffers' names."""
    return [
        x
        for x in lines[1:]
        if x["op"] == op
        and x["tag"].endswith(tag)
        and x["out"]["b"].startswith(out)
        and all(
            y["b"].startswith(name)
            for y, name in zip([*x["in"], *[{"b": ""}] * 4] if op == "sum" else [x["in"]], names)
        )
    ]


def bare_operand():
    """A line of the prover's that writes one."""
    names = {y["b"] for x in lines[1:] if x["op"] == "sumcheck" and "masks" not in x for s in x["summands"] for y in s["in"]}
    return [x for x in lines[1:] if x["op"] == "sum" and x["who"] == "p" and x["out"]["b"] in names][0]


def on_u():
    return [x for x in starting("sum", "hidden.") if "tenant" in x][1]


def other_side(x):
    x["out"]["o"] = x["out"].get("o", 0) ^ 1


def reach(n=1):
    return starting("sum", "owed.", "coef", "t", "pages")[n]


def vacancy():
    return [x for x in lines[1:] if x["op"] == "sumcheck" and "vacant." in str(x)][0]


def on_bits():
    return starting("limbsums", "", "all/tenants")[0]


def with_old_point(x):
    spelled = [y for y in lines[: lines.index(line("advice"))] if y.get("op") == "spell"][-1]
    x["in"].append(spelled["w"] | {"s": [0] * len(x["dims"])})


def sums():
    """The chain's last level, and its join."""
    return reading(line("raise")["out"]["b"])


def hidden():
    return [
        (x, i)
        for x in lines[1:]
        if x["op"] == "sumcheck"
        for s in x["summands"]
        for i in s["in"]
        if i["b"].startswith("hidden.")
    ][0]


def drawing(n):
    return [x for x in lines[1:] if x["op"] == "index" and x["out"]["b"].startswith("drawn.") and line("clear")][n]


def gates():
    return [x for x in lines[lines.index(line("handover")) :] if x["op"] == "sumcheck"][0]


def bits():
    return [x for x in lines[1:] if x["op"] == "binary" and x["n"] * lines[0]["cards"] in (640, 2304)][0]


def tossed(view):
    return writing(view, "coins")[0]


def move(x, before):
    lines.remove(x), lines.insert(lines.index(before), x)


def public(view, op="sum", **values):
    return [x for x in reading(view["b"], op, **values) if "v" in x["who"]]


def first(n=0):
    """The message with a tick's first values."""
    return following(line("lanefolds", folds=4, n=n), "send")


def corners(n=0):
    return following(first(n), "sumcheck")


def told():
    """The line that takes the slopes into the equation."""
    return public(line("lanes")["told"])[0]


def lam(n=0):
    return line("lanes", n=n)["lambda"]


def uniform():
    return writing(writing(lam())[0]["in"][1], "copy")[-1]["in"]


def eta(n=0):
    return public(first(n)["in"])[0]["in"][1]


def points(n=0):
    """The coins of the weights on held check sums."""
    return [x for x in lines[: lines.index(tossed(line("lanes", n=n)["at"]))] if x.get("op") == "coins"][-1]


def on_half():
    """eta's product with the weights on halves."""
    return public(eta())[-1]


def offsets(n):
    """Three terms for the hashed check sums, then three for the held ones."""
    totals = {x["out"]["b"] for x in public(lam(), who="v", dims=writing(lam())[0]["dims"][1:])}
    return [x for x in lines[1:] if x["op"] == "sum" and x["in"][-1:] and x["in"][-1]["b"] in totals][n]


def halved():
    return [x for x in public(lam()) if int(x["scale"]) > 2**126][0]


def closing():
    """The verifier's term for the weights on held check sums."""
    return public(public(on_half()["out"])[-1]["out"])[0]


def over_sums():
    return line("sumcheck", coef={"b": closing()["in"][0]["b"]})


def thetas(n):
    """The first tick's claim on its check sums, then on a copy."""
    found = [x for x in lines[lines.index(line("transpose")) :] if x["op"] == "sum" and x["out"]["b"].startswith("theta.")]
    made = {lam()["b"]}
    for x in lines[1:]:
        if x["op"] in ("sum", "copy") and made & {*re.findall('"b": "(.*?)"', json.dumps(x["in"]))}:
            made.add(x["out"]["b"])
    return [x for x in found if x["out"]["b"] in made][n]


def unclaimed(n):
    x = thetas(n)
    lines.remove(public(x["out"])[0]), lines.remove(x)


def on_lanes(n=0):
    return public(line("eq", n=0, r=line("lanes", n=n)["r"])["out"], "copy")[0]["out"]


def claims(rider):
    """Those at the first tick's point on lanes."""
    lanes = {"b": on_lanes()["b"]}
    return [y for x in lines[1:] if x["op"] == "gram" if (y := [c for c in x["claims"] if c["wl"] == lanes])][rider]


def on_words(n):
    """The last tick's products on rows and lanes: for its check sums, then for its copy."""
    return [x for x in public(on_lanes(-1)) if x["dims"][1:] == [32] and x["out"]["s"] == [32, 1]][n]


def word_term():
    """The sum-check that takes them, and the last summand at the tick's point on cards."""
    made = [x for x in lines[: lines.index(writing(on_lanes(-1), "copy")[0])] if x.get("op") == "copy"][-1]
    cards = made["out"]["b"]
    x = [x for x in lines[1:] if x["op"] == "sumcheck" and f'"{cards}"' in json.dumps(x["summands"])][0]
    return x, [s for s in x["summands"] if f'"{cards}"' in json.dumps(s)][-1]


def moved():
    """The copy of the first masks' weights to their sheet's."""
    return public(public(eta())[3]["out"], "copy")[0]


def renamed(old, new):
    lines[1:] = [
        json.loads(json.dumps(x).replace(f'"{old}"', f'"{new}"')) if x["op"] not in ("buf", "coins") else x
        for x in lines[1:]
    ]


def fewer_bits():
    line("buf", name=points()["out"])["n"] -= line("lanes")["along"]


def to_phi(x, *views):
    after(
        x,
        "sum",
        who="v",
        dims=[1],
        out=line("lanes")["phi"] | {"s": [0]},
        scale=1,
        add=True,
        **{"in": [v | {"s": [0]} for v in views]},
    )


def resend(behind, apart):
    """The first values, with masks from the end of the pool, which the join then takes."""
    x, on = first(), public(eta())[3]
    name, masking = x["in"]["b"], writing(x["in"])[0]
    new = masking["in"][0] | {"o": line("buf", name=masking["in"][0]["b"])["n"] - x["n"]}
    made = json.loads(json.dumps([line("buf", name=name), *writing(x["in"]), x]).replace(name, name + "0" * apart))
    made[1]["in"], on["out"]["o"] = [new], new["o"]
    public(x["in"])[0]["in"][0]["b"] += "0" * apart
    lines[lines.index(behind) + 1 : lines.index(behind) + 1] = made[not apart :]


def slopes_again():
    view, pads = line("lanes")["told"], line("lanes")["pads"]
    n, end = line("buf", name=view["b"])["n"], line("buf", name=pads["b"])["n"]
    after(line("lanes"), "send", who="pv", n=n, **{"in": view})
    after(line("lanes"), "sum", dims=[n], out=view | {"s": [1]}, scale=1, add=False, **{"in": [pads | {"o": end - n, "s": [1]}]})


def late_masks(view, never=False):
    """These masks come from a pool that is committed later, or never."""
    pool = stream(line("lanes", n=-1)["pads"])
    buf, at = line("buf", name=pool["out"]), lines.index(line("lanefolds", folds=4))
    never or (lines.remove(pool), lines.remove(buf))
    lines[at:at] = [buf | {"name": "random.0"}, pool | {"out": "random.0", "label": 2**50}] if never else [buf, pool]
    view.update(b=lines[at]["name"], o=buf["n"] - 128)


def taken_off(x, view, out):
    """By way of a copy."""
    after(x, "sum", dims=[1], out=out | {"s": [1]}, scale=-1, add=True, **{"in": [{"b": "t.0", "s": [1]}]})
    after(x, "copy", dims=[1], out={"b": "t.0", "s": [1]}, **{"in": view | {"s": [1]}})
    after(x, "buf", name="t.0", kind="field", n=1)


def answer(x, view):
    after(x, "copy", who="v", dims=[1], out=view | {"s": [1]}, **{"in": line("commit")["answers"] | {"s": [1]}})


def by_one(x, view, **more):
    after(x, "sum", who="pv", dims=[1], out=view | {"s": [1]}, scale=1, add=True, **{"in": []} | more)


def joining():
    return writing(writing(line("lanes", "along") and line("transpose")["zeta"])[1]["in"][0])[0]


def neighbours(found, key):
    """The first two in a row that have the same key."""
    return [(x, y) for x, y in zip(found, found[1:]) if key(x)["b"] == key(y)["b"]][0]


def alike(found, key):
    first, second = map(key, neighbours(found, key))
    second["o"] = first.get("o", 0)


def one_coin_for_parts():
    coins = [x["in"][-1] for y in lines[1:] if y.get("len") == 61 for x in reading(y["out"]["b"])]
    lists = [line("const", out=x["l"]["b"]) for x in coins if "l" in x and x["b"].startswith("coins.")]
    (own := [x for x in lists if any(x["data"])][0]).update(data=[0] * len(own["data"]))


def mixing():
    return reading(reading(line("open", "keep")["cols"]["b"])[0]["out"]["b"])[0]


def absent():
    return [
        x
        for y in lines[1:]
        if y["op"] == "transpose"
        for x in writing(y["out"])
        if len(x["in"]) == 4 and x["in"][3]["b"].startswith("const.")
    ][0]


def on_grams():
    return [
        x
        for x in lines[1:]
        if x["op"] == "sum" and "l" in x["out"] and x["tag"].endswith("gram") and x["in"][0]["b"].startswith("coins.")
    ][0]


def squares(x):
    [on] = [
        s["in"][1 - i]
        for y in lines[1:]
        if y["op"] == "sumcheck"
        for s in y["summands"]
        for i, z in enumerate(s["in"])
        if z | {"b": x["out"]["b"], "pow": 2} == z
    ]
    return [y for y in writing(on) if y["out"].get("o", 0) == x["out"].get("o", 0)][0]


def crossed(i):
    """The second test of a toss takes these coins of the first, in all its lines."""
    a, b = [x for x in lines[1:] if x["op"] == "sum" and x["tag"].endswith("test") and "phi." in x["out"]["b"]][:2]
    old, new = ((x["in"][i]["b"], x["in"][i].get("o", 0)) for x in (b, a))
    line("buf", name=new[0])["n"] = max(line("buf", name=x)["n"] for x, _ in (old, new))
    for x in (x for x in lines[1:] if x["op"] in ("sum", "copy", "foldrows")):
        for view in x["in"] if x["op"] == "sum" else [x.get("in") or x["w"]]:
            (view["b"], view.get("o", 0)) == old and view.update(b=new[0], o=new[1])


def late_pool(role, op, key):
    """Their coins come from the first toss."""
    coins = line(op, n=-1)[key]
    while not (drawn := [x for x in lines[1:] if x["op"] == "coins" and x["out"] == coins["b"]]):
        coins = writing(coins, "sum")[0]["in"][0] if writing(coins, "sum") else writing(coins, "eq")[0]["r"]
    line("batch", role)
    at = lines.index(line("work")) + 1
    lines.remove(drawn[0]), lines.remove(buf := line("buf", name=coins["b"]))
    lines[at:at] = [buf, drawn[0] | {"first": 10**6}]


def held():
    """The copy of a pool into its sheet."""
    return reading(masks()["out"], "copy")[-1]


def set_aside(x):
    lines.insert(lines.index(x) + 1, own := x | {"out": x["out"] | {"b": "aside.0"}})
    lines.insert(1, line("buf", name=x["out"]["b"]) | {"name": "aside.0"})
    return own


def scaled_seal():
    x, own = line("batch", "verdicts"), stream(line("batch", "verdicts")["verdicts"])
    lines.insert(1, line("buf", name=own["out"]) | {"name": "none.0"})
    after(own, "sum", dims=[x["count"]], out={"b": "none.0", "s": [1]}, scale=0, add=False, **{"in": [x["verdicts"] | {"s": [1]}]})
    x["verdicts"] = {"b": "none.0"}


def into_rows(x, before):
    part = before["parts"][0]["b"]
    out = {"b": part, "o": line("buf", name=part)["n"] - 1, "s": [0]}
    after(lines[lines.index(before) - 1], "copy", dims=[1], out=out, **{"in": x["tail"] | {"s": [0]}})


def late_folds(n):
    x = [x for x in lines[1:] if x["op"] == "commit" and '"folds.' in json.dumps(x["parts"])][n]
    at = lines.index(following(x, "open"))
    lines.insert(at, lines.pop(lines.index(x)))


def wider():
    """Behind the next root, a copy of a join's first coin and of a further one."""
    coins = reading(line("powers", "share")["out"]["b"])[-1]["in"][0]
    n = (buffer := line("buf", name=coins["b"]))["n"]
    buffer["n"] += 1
    lines.insert(1, buffer | {"name": "late", "n": 2})
    root = following(writing(coins, "coins")[0], "commit")
    after(root, "copy", dims=[2], out={"b": "late", "s": [1]}, **{"in": coins | {"s": [n - coins.get("o", 0)]}})


FAULTS = {
    "a chain's coins precede root A": lambda: [early(line("bytes", n=i), "bitcommit") for i in range(4)],
    "one level's coins do": lambda: early(writing(level("mix")["in"], "bytes")[0], "bitcommit"),
    "two levels share coins": lambda: level("mix").update({"in": level("mix", "raise")["in"]}),
    "the period is longer than the windows": lambda: line("gram", "mix").update(
        period=2 * line("gram", "mix")["period"]
    ),
    "two tables share their last coins": lambda: alike(
        [x for x in lines[1:] if x["op"] == "raise"], lambda x: x["out"]
    ),
    "a level leaves out rows": lambda: line("raise").update(R=line("raise")["R"] - 1),
    "the last coins run short": lambda: line(
        "buf", name=line("windows", out=sums()[0]["in"][0]["b"])["in"]["b"]
    ).update(n=729),
    "groups share the last coins": lambda: sums()[0]["in"][0].update(
        s=[s * (s != 12) for s in sums()[0]["in"][0]["s"]]
    ),
    "the chain's join precedes root C": lambda: early(writing(sums()[1]["in"][0], "coins")[0], "commit"),
    "a table is left out of the chain": lambda: lines.remove(line("raise", n=1)),
    "subset sums have no bits": lambda: lines.remove(bits()),
    "some have none": lambda: bits().update(n=bits()["n"] - 1),
    "their bits aren't tested": lambda: lines.remove(squares(bits())),
    "their range is too long": lambda: [x.update(width=60) for x in lines[1:] if x["op"] == "binary" and line("raise")][
        0
    ],
    "two tensors share polynomials": lambda: alike([x for x in lines[1:] if x["op"] == "ring"], lambda x: x["b3"]),
    "two indices share polynomials": lambda: line("ring").update(b2=line("ring")["b3"]),
    "two sums share a coin": one_coin_for_parts,
    "polynomials are missing": lambda: line("ring").update(len=10**6),
    "their point precedes root B": lambda: early(
        writing(writing(line("weigh", len=61)["w"], "powers")[0]["x"], "coins")[0], "commit"
    ),
    "hidden weights read a secret": lambda: writing(hidden()[1])[-1]["in"].append(
        line("lanes")["out"] | {"s": [0] * len(writing(hidden()[1])[-1]["dims"])}
    ),
    "their term is closed with a message": lambda: reading(line("at")["out"]["b"])[0]["in"][1].update(
        b=line("commit")["answers"]["b"]
    ),
    "their term ends on a sheet": lambda: reading(line("at")["out"]["b"])[0]["out"].update(
        b=[x for x in lines[1 : lines.index(line("at"))] if x["op"] == "sumcheck"][-1]["maskw"]["b"]
    ),
    "some check sums have no weights": lambda: lines.remove(writing(line("transpose")["zeta"])[-1]),
    "both sides have one matrix": lambda: line("matrix", fixed=1).update(fixed=0),
    "signs aren't secret": lambda: line("matrix", "signs").update(key="proof"),
    "a matrix isn't indexed": lambda: [
        lines.remove(x)
        for x in lines[1:]
        if x["op"] == "planes" and line("sums") and x["bits"] == line("planes", late=True)["bits"]
    ][0],
    "signs are free": lambda: lines.remove(on_signs(2)),
    "signs share a coin": lambda: on_signs(2)["in"].pop(),
    "their squares count nothing": lambda: on_signs(2).update(scale=0),
    "their weights are cleared": lambda: after(on_signs(2), "zero", out=on_signs(2)["out"]["b"]),
    "a factor blanks some": lambda: signs_summand(2)[1]["in"].insert(1, signs_summand(1)[1]["in"][0]),
    "their power is 4": lambda: signs_summand(2)[1]["in"][-1].update(pow=4),
    "they are squared twice": lambda: signs_summand(2)[0]["summands"].append(dict(signs_summand(2)[1])),
    "some aren't squared": lambda: on_signs(2).update(dims=[on_signs(2)["dims"][0] // 2]),
    "they may be bits": lambda: lines.insert(
        lines.index(on_signs(1)), on_signs(2) | {"out": on_signs(1)["out"], "scale": -1}
    ),
    "their claim is left out": lambda: lines.remove(on_signs(1)),
    "a matrix has other signs": lambda: line("matrix", "signs", n=1).update(signs=kept()["label"]),
    "they stay in the index": lambda: lines.remove(cleared(line("planes", "late"))),
    "they stay in part": lambda: cleared(line("planes", "late"))["dims"].__setitem__(-1, 1),
    "their claim ends elsewhere": lambda: on_signs(1)["out"].update(b=on_signs(2)["out"]["b"]),
    "the index has a secret": lambda: after(
        cleared(line("planes", "late")), "random", out=line("planes", "late")["out"][1], key="weights", label=2**50
    ),
    "a secret stack lacks salts": lambda: change("salt", line("given", stack="safeguard")["salt"], None),
    "it is named as the index": lambda: change("stack", line("given", stack="safeguard")["stack"], "index"),
    "index: a commitment is left out": lambda: lines.remove(sealed("given")),
    "index: answers are left out": lambda: lines.remove(reading(sealed("given")["answers"]["b"])[0]),
    "index: some rows are": lambda: sealed("check").update(n=2),
    "index: the cards' add up": lambda: lines[0]["cards"] > 1 and sealed("sum", scale=1)["out"].pop("c") or [][0],
    "index: the tape isn't weighed": lambda: lines.remove(sealed("weighindex", "file")),
    "index: the difference is cleared": lambda: lines.insert(-1, dict(sealed("zero", n=-1))),
    "index: a row is too long": lambda: sealed("weighindex")["tensors"][0].update(len=2**40),
    "index: no check": lambda: lines.remove(sealed("check")),
    "signs stay in the fold": lambda: lines.remove(cleared(line("planes"))),
    "the index's answers aren't tested": lambda: lines.remove(reading(line("given", stack="index")["answers"]["b"])[0]),
    "one of its points isn't": lambda: reading(line("given", stack="index")["answers"]["b"])[0]["dims"].__setitem__(
        -1, 1
    ),
    "its points are left out of the fold": lambda: lines.remove(line("powers", x=line("given", stack="index")["z"])),
    "the safeguard's tails have the weights' key": lambda: stream(line("open", stack="safeguard")["tail"]).update(
        key="weights"
    ),
    "its signs do": lambda: line("random", key="master2", label=line("matrix", "signs")["signs"]).update(key="master"),
    "index: answers are overwritten": lambda: lines.insert(
        lines.index(sealed("given")) + 1, dict(sealed("zero"), out=sealed("given")["answers"]["b"])
    ),
    "the index isn't fixed": lambda: line("planes") and line("batch")["stacks"].pop(),
    "the draw's bytes precede root E": lambda: early(writing(line("unroll", width=8)["in"], "bytes")[0], "commit"),
    "two tables share them": lambda: alike(
        [x for x in drawing(slice(None)) if not x["in"][0]["mod"]], lambda x: x["in"][0]["view"]
    ),
    "the sides share them": lambda: line("sums", "upper") and drawing(0)["in"][0]["view"].update(ls=0),
    "groups leave gaps": lambda: drawing(0).update(s=[s + 1 for s in drawing(0)["s"]]),
    "offsets miss some places": lambda: reading(line("unroll", width=8)["out"]["b"], "index")[-1]["in"][0].update(
        mod=2
    ),
    "a table's end isn't drawn": lambda: drawing(0).update(dims=[*drawing(0)["dims"][:-1], drawing(0)["dims"][-1] - 1]),
    "u isn't read at the offsets": lambda: [
        x["out"].pop("l") for x in writing(hidden()[1]) if "l" in x["out"] and line("clear")
    ][0],
    "a waiting term is closed with a message": lambda: reading(line("clear")["out"]["b"])[0]["in"][1].update(
        b=line("commit")["answers"]["b"]
    ),
    "two lines of coins overlap": lambda: [
        x.update(first=x["first"] - 1) for x in lines[1:] if x["op"] == "coins" and 0 < int(x["first"]) < 2**32
    ][0],
    "an output is left out": lambda: gates()["summands"].pop(),
    "an output meets a part of its sheet": lambda: line("handover")["outs"][1].update(
        n=line("handover")["outs"][1]["n"] - 1
    ),
    "some gates are left out": lambda: gates()["summands"][0]["dims"][0].update(
        n=gates()["summands"][0]["dims"][0]["n"] - 1
    ),
    "gates read other addresses": lambda: line("handover").update(addresses=line("index")["out"]["b"]),
    "the cells' coins precede their root": lambda: early(
        [x for x in lines[1 : lines.index(gates())] if x["op"] == "coins"][-1], "commit"
    ),
    "inputs aren't joined": lambda: lines.remove(reading(reading(line("handover")["x"])[0]["out"]["b"])[0]),
    "a fold's share is free": lambda: lines.remove(
        [
            x
            for x in lines[lines.index(line("handover")) :]
            if x["op"] == "sum"
            and x["dims"] < [3]
            and x["out"]["b"].startswith("weights.")
            and [y["b"][:5] for y in x["in"]] == ["coins"]
        ][0]
    ),
    "a term follows the hand-over": lambda: after(
        line("handover"), "sum", out=line("handover")["phi"] | {"s": [0]}, dims=[1], **{"in": []}
    ),
    "the thin program asks for less work": lambda: line("handover") and line("work", n=5).update(bits=30),
    "it lacks a check": lambda: beside["thin"].remove([x for x in beside["thin"] if x.startswith('{"op":"check"')][-1]),
    "it has a line of the prover's": lambda: beside["thin"][0] and beside["thin"].append('{"op":"zero","who":"p","out":"0"}\n'),
    "it is no toy": lambda: beside["thin"].insert(0, beside["thin"].pop(0).replace('"toy":true', '"toy":false')),
    "it has an escape": lambda: beside["thin"].append(escaped(beside["thin"].pop().replace('"}', '~"}'))),
    "the tape isn't compared": lambda: lines.remove(line("tapes")),
    "the steps aren't compared": lambda: line("given", keep="index/steps")
    and before_steps()[-2]["in"][1].update(s=[0, 0]),
    "the steps meet no plain coin": lambda: line("given", keep="index/steps") and before_steps()[-2]["in"].pop(),
    "the steps meet other rows": lambda: line("given", keep="index/steps")
    and [x.update(keep="index/more") for x in lines[1:] if x.get("keep") == "index/steps"],
    "the index has no frame": lambda: line("once") and line("handover") and lines[0].pop("index"),
    "Horner's rule lacks its start": lambda: lines.remove(
        [
            x
            for x in lines[
                lines.index(
                    line(
                        "buf",
                        n=0,
                        name=[y for y in lines[1:] if y.get("name", "").startswith("powers.") and y.get("each")][0][
                            "name"
                        ],
                    )
                ) :
            ]
            if x["op"] == "sum" and x["scale"] == -1 and x["dims"] == [2] and line("handover") and line("count")
        ][1]
    ),
    "one fold counts as two": lambda: [lines[0].pop(key) for key in {"folds"} & lines[0].keys()][0],
    "samples share their coin": lambda: joining()["in"][0].update(s=[0, 0, 0]),
    "most have none": lambda: joining().update(dims=[1, *joining()["dims"][1:]]),
    "samples share a point": lambda: joining()["in"][1]["s"].__setitem__(0, 0),
    "they weigh both sides alike": lambda: [x["in"][0]["s"].__setitem__(1, 0) for x in writing(joining()["in"][1])][0],
    "they share a point on the lanes": lambda: reading(line("lanes", "along")["at"]["b"], scale=-1)[0]["in"][1].update(
        s=[1, 0]
    ),
    "only the prover mixes the corners": lambda: writing(lam())[0].update(who="p"),
    "all sums are hashed": lambda: line("sums").update(hashed=16),
    "none is held": lambda: line("sums").pop("held"),
    "the samples take hashed sums": lambda: line("sums").update(hashed=line("sums")["hashed"] + 1),
    "the sides have other weights": lambda: line("sums", "upper")
    and line("transpose", n=1).update(zeta=line("transpose", n=2)["zeta"]),
    "the samples' points precede root A": lambda: early((x := points()).update(first=2**60) or x, "bitcommit"),
    "or root C": lambda: early((x := points()).update(first=2**60) or x, "commit"),
    "the whole toss does": lambda: [
        early(x.update(first=2**60 + i * 2**40) or x, "commit")
        for i, x in enumerate([tossed(uniform()), points(), tossed(line("lanes")["at"])])
    ],
    "they come late": lambda: lines.insert(lines.index(points()), dict(op="work", who="pv", tag="", bits=2)),
    "two ticks share them": lambda: renamed(points(1)["out"], points()["out"]),
    "or those on lanes": lambda: renamed(*(line("lanes", n=n)["at"]["b"] for n in (1, 0))),
    "or the corners": lambda: renamed(writing(writing(lam(1))[0]["in"][1], "copy")[-1]["in"]["b"], uniform()["b"]),
    "they lack a bit": fewer_bits,
    "they differ by card": lambda: line("buf", name=points()["out"]).update(each=True),
    "a bit serves all samples": lambda: public({"b": points()["out"]}, "copy")[0]["in"].update(s=[0, 1]),
    "two parts share bits": lambda: public({"b": points()["out"]}, "copy")[0]["in"].update(o=0),
    "a point weighs a constant": lambda: to_phi(first(), {"b": points()["out"]}),
    "so does one on lanes": lambda: to_phi(told(), line("lanes")["at"]),
    "a point weighs a corner": lambda: (x := writing(writing(lam())[0]["in"][1])[0])["in"].append(
        {"b": points()["out"], "s": [0]}
    ),
    "a point is overwritten": lambda: after(
        first(), "eq", who="pv", out=line("lanes")["at"], n=1, r=line("lanes")["at"]
    ),
    "the weights on held sums are": lambda: by_one(line("lanes"), on_half()["in"][1]),
    "most are cleared": lambda: after(x := public({"b": points()["out"]}, "copy")[0], **x)
    or after(x, "zero", who="pv", out=x["out"]["b"]),
    "so is zeta": lambda: after(x := writing(writing(line("transpose")["zeta"])[0]["in"][0])[-2], "zero", who="pv", out=x["out"]["b"]),
    "so are those with eta": lambda: by_one(on_half(), on_half()["out"]),
    "the weights on G are cleared": lambda: lines.insert(
        lines.index(x := [y for y in lines[: lines.index(line("lanes"))] if y.get("op") == "sum" and y["out"]["s"][-1:] == [line("sums")["rows"] + 1]][0]),
        dict(op="zero", who="pv", tag="", out=x["out"]["b"]),
    ),
    "a corner weighs a constant": lambda: to_phi(first(), uniform()),
    "so it does later": lambda: to_phi(told(), uniform()),
    "all four do": lambda: to_phi(told(), writing(lam())[0]["in"][1]),
    "a corner is overwritten": lambda: by_one(first(), writing(lam())[0]["in"][1] | {"o": 2 * line("sums")["rows"]}),
    "corners leave out a row": lambda: line("sums").update(rows=line("sums")["rows"] + 4),
    "lambda is overwritten": lambda: by_one(line("lanes"), lam()),
    "so are the corners' weights": lambda: by_one(line("lanes"), writing(lam())[0]["in"][0]),
    "three corners": lambda: writing(lam())[0]["dims"].__setitem__(0, 3),
    "the corners take one round": lambda: corners().update(rounds=1),
    "they have less work": lambda: corners().update(work=0),
    "or coins for weights": lambda: corners()["summands"][-1]["in"][0].update(b=line("lanes")["at"]["b"]),
    "or another equation": lambda: lines.insert(1, line("buf", name=corners()["phi"]["b"]) | {"name": "phi.x"})
    or corners().update(phi={"b": "phi.x"}),
    "lambda weighs a constant": lambda: to_phi(told(), lam()),
    "or a point": lambda: lines.insert(
        lines.index(told()),
        dict(op="powers", who="pv", tag="", out=line("lanes")["cardw"], len=1, t=1, w=eta(), x=lam(), add=False),
    ),
    "the prover tells the terms' factor": lambda: after(
        x := public(line("lanes")["coef"])[0], "send", who="pv", n=1, **{"in": {"b": x["out"]["b"]}}
    ),
    "the terms on u are dropped": lambda: [*map(lines.remove, public(line("lanes")["coef"]))],
    "the first values are sent again": lambda: resend(corners(), False),
    "or others, under new masks": lambda: resend(corners(), True),
    "they follow the corners' rounds": lambda: move(first(), following(corners(), "eq")),
    "one is overwritten": lambda: answer(first(), first()["in"]),
    "one is missing": lambda: first().update(n=first()["n"] - 1),
    "one has no mask": lambda: (x := writing(first()["in"])[0])["dims"].__setitem__(0, x["dims"][0] - 1),
    "their masks are those of lanes": lambda: writing(first()["in"])[0]["in"][0].update(line("lanes")["masks"]),
    "or the slopes'": lambda: writing(first()["in"])[0]["in"][0].update(line("lanes")["pads"]),
    "or are committed late": lambda: late_masks(writing(first()["in"])[0]["in"][0]),
    "so are the slopes'": lambda: late_masks(line("lanes")["pads"]),
    "or never": lambda: late_masks(writing(first()["in"])[0]["in"][0], True),
    "nor the slopes'": lambda: late_masks(line("lanes")["pads"], True),
    "a first mask is taken off": lambda: taken_off(x := writing(first()["in"])[0], x["in"][0], first()["in"]),
    "so is a slope's": lambda: taken_off(
        writing(line("lanes")["values"])[0], line("lanes")["pads"], line("lanes")["values"]
    ),
    "the slopes' masks are committed twice": lambda: after(
        line("lanes"), "copy", dims=[1], out=line("lanes")["out"] | {"o": 10**4, "s": [1]}, **{"in": line("lanes")["pads"] | {"s": [1]}}
    ),
    "their pool is committed in part": lambda: [
        x["dims"].__setitem__(-1, 8) for x in (moved(), reading(line("lanes")["pads"]["b"], "copy")[0])
    ]
    and after(
        line("lanes"),
        "copy",
        dims=[n := 4 * line("lanes")["along"] + line("buf", name=line("lanes")["told"]["b"])["n"]],
        out=line("lanes")["out"] | {"o": 10**4, "s": [1]},
        **{"in": writing(first()["in"])[0]["in"][0] | {"s": [1]}},
    ),
    "their weights go a second way": lambda: by_one(x := moved(), x["out"] | {"o": 0}, **{"in": [{"b": x["in"]["b"], "s": [1]}]}),
    "an empty part stands for their sheet": lambda: line("commit")["parts"].append(
        {"b": reading(line("lanes")["pads"]["b"], "copy")[0]["out"]["b"], "rows": 0, "len": 0, "stride": 0}
    ),
    "a sheet is committed twice": lambda: after(x := line("commit", n=1), **x | {"tree": "again"}),
    "or in part": lambda: (x := line("commit", n=1)["parts"][0]).update(len=x["len"] - 1),
    "their weights go to the next pool": lambda: (x := public(eta())[3])["out"].update(b=line("lanes", n=-1)["maskw"]["b"])
    or move(line("buf", name=x["out"]["b"]), x),
    "or to other masks": lambda: (x := public(eta())[3]["out"]).update(o=x.get("o", 0) + 2000),
    "the slopes are sent again": slopes_again,
    "a sum-check sends slopes": lambda: line("sumcheck", n=-1).update(
        {key: line("lanes")[key] for key in ("along", "values", "pads", "told")}
    ),
    "a slope is overwritten": lambda: answer(line("lanes"), line("lanes")["told"]),
    "a slope is left out": lambda: told()["dims"].__setitem__(0, told()["dims"][0] - 1),
    "a slope keeps its mask": lambda: (x := following(told(), "sum", 1))["dims"].__setitem__(0, x["dims"][0] - 1),
    "slopes have another point": lambda: public(eta())[1]["in"][1].update(b=points()["out"]),
    "or none": lambda: lines.remove(public(eta())[1]),
    "or its transpose": lambda: public(eta())[1]["in"][1].update(s=[line("lanes")["along"], 1]),
    "or one round's coin": lambda: public(eta())[0]["in"][1].update(s=[0, 0]),
    "only the prover weighs the slopes": lambda: [x.update(who="p") for x in public(eta())[:2]],
    "first values are joined without their corners": lambda: public(first()["in"])[0]["in"].pop(),
    "or with another sign": lambda: public(first()["in"])[0].update(scale=-1),
    "their masks have no weights": lambda: lines.remove(public(eta())[3]),
    "or other ones": lambda: public(eta())[3]["in"][1].update(s=[0, 0]),
    "or lose them": lambda: after(x := public(eta())[3], "zero", who="pv", out=x["out"]["b"]),
    "or one is changed": lambda: by_one(x := public(eta())[3], {"b": x["out"]["b"], "o": x["out"].get("o", 0)}),
    "or was before": lambda: by_one(first(), {"b": (x := public(eta())[3]["out"])["b"], "o": x.get("o", 0)}),
    "or get them too late": lambda: move(moved(), public(eta())[3]),
    "or lose them in their sheet": lambda: after(moved(), "zero", who="pv", out=moved()["out"]["b"]),
    "or one there": lambda: by_one(moved(), {"b": moved()["out"]["b"], "o": moved()["out"].get("o", 0)}),
    "their sheet is opened in part": lambda: [
        s for x in lines[1:] if x["op"] == "sumcheck" for s in x["summands"] if s["in"][0]["b"] == moved()["out"]["b"]
    ][0]["dims"][-1].update(n=33),
    "a further word counts as a mask": lambda: after(
        x := following(told(), "sum", 1), **x | {"out": x["out"] | {"o": 0}, "dims": [1, 1]}
    ),
    "values share eta": lambda: [x["in"][i].update(s=[0, 0]) for x, i in zip(public(eta())[2:], (1, 0))],
    "eta serves two ticks": lambda: renamed(eta(1)["b"], eta()["b"]),
    "eta is zeta's": lambda: renamed(eta()["b"], writing(line("transpose")["zeta"])[0]["in"][1]["b"]),
    "eta precedes root E": lambda: early((x := tossed(eta())).update(first=2**60) or x, "commit"),
    "eta weighs a constant": lambda: to_phi(told(), eta()),
    "or further words": lambda: after(
        max(told(), line("zero", out=following(told(), "at")["summands"][0]["in"][0]["b"]), key=lines.index),
        "sum",
        who="v",
        dims=[1],
        out={"b": following(told(), "at")["summands"][0]["in"][0]["b"], "o": 1, "s": [0]},
        scale=1,
        add=True,
        **{"in": [eta() | {"s": [0]}]},
    ),
    "the prover tells its products": lambda: after(
        on_half(), "send", who="pv", n=1, **{"in": {"b": on_half()["out"]["b"]}}
    ),
    "root E precedes the lanes' end": lambda: [
        move(y, x)
        for x in [line("lanes")]
        for y in lines[lines.index(following(x, "random")) - 1 : lines.index(following(x, "commit")) + 1]
    ],
    "halves lack eta": lambda: on_half()["in"].pop(0),
    "an offset is left out": lambda: lines.remove(offsets(0)),
    "a held one is": lambda: lines.remove(offsets(4)),
    "one has another width": lambda: offsets(1).update(scale=2 * offsets(1)["scale"]),
    "or lacks lambda": lambda: offsets(3)["in"].pop(),
    "or a row of it": lambda: (x := writing(offsets(2)["in"][-1])[0]).update(dims=[x["dims"][0] - 1]),
    "the total is changed": lambda: by_one(x := writing(offsets(0)["in"][-1])[0], x["out"]),
    "only the prover has it": lambda: writing(offsets(0)["in"][-1])[0].update(who="p"),
    "it weighs a rider": lambda: by_one(x := thetas(0), x["out"], **{"in": [offsets(0)["in"][-1], lam() | {"s": [0]}]}),
    "the signs' half is left out": lambda: halved().update(scale=1),
    "it lacks a row": lambda: halved().update(dims=[halved()["dims"][0] - 1]),
    "it is changed": lambda: by_one(halved(), halved()["out"]),
    "it is lost": lambda: [*map(lines.remove, public(halved()["out"]))],
    "held sums have no term": lambda: lines.remove(closing()),
    "it has another coefficient": lambda: closing()["in"][0].update(o=1),
    "or a factor less": lambda: closing()["in"].pop(),
    "or a sample less": lambda: closing().update(dims=[closing()["dims"][0] - 1]),
    "or meets hashed sums": lambda: writing(closing()["in"][1])[0]["in"][1].update(o=0),
    "or one dealing": lambda: writing(closing()["in"][3])[0]["in"][0]["s"].__setitem__(-1, 0),
    "or another point": lambda: writing(closing()["in"][2])[0]["in"][1].update(
        b=writing(closing()["in"][4])[0]["in"][1]["b"]
    ),
    "its share of phi is lost": lambda: lines.remove(reading(closing()["out"]["b"], dims=[16])[0]),
    "their weights aren't summed": lambda: over_sums()["summands"].pop(0),
    "they meet in part": lambda: over_sums()["summands"][0]["dims"][1].update(n=2),
    "two axes share rounds": lambda: over_sums()["summands"][0]["dims"][0].update(at=0),
    "they lack the held sums": lambda: lines.remove(writing(over_sums()["summands"][0]["in"][0])[-1]),
    "check sums lack their claim": lambda: unclaimed(0),
    "it lacks lambda": lambda: writing(writing(thetas(0)["in"][1])[0]["in"][0])[0]["in"].pop(),
    "or has its square": lambda: (x := writing(writing(thetas(0)["in"][1])[0]["in"][0])[0]["in"]).append(x[-1]),
    "or lacks the cards": lambda: line("lanes", sides=1 + (lines[0]["cards"] > 2)) and lines[0]["cards"] > 1
    and lines.index(line("lanes", sides=1 + (lines[0]["cards"] > 2))) < lines.index(thetas(0))
    and thetas(0)["in"].pop(0) or [][0],
    "or has other lanes": lambda: claims(-1)[0].update(wl=line("eq", r=line("lanes")["r"])["out"]),
    "or older ones": lambda: claims(-1)[0].update(wl={"b": uniform()["b"]}),
    "or one row's weight": lambda: writing(writing(thetas(0)["in"][1])[0]["in"][0])[0]["in"][-1].update(s=[0]),
    "or leaves out a row": lambda: (x := writing(thetas(0)["in"][1])[0])["dims"].__setitem__(0, x["dims"][0] - 1),
    "a copy leaves out rows": lambda: (x := writing(thetas(1)["in"][-1], "copy")[0])["dims"].__setitem__(0, 1),
    "it lacks one, and other rows are ruled 0": lambda: [
        x["out"].update(o=x["out"]["o"] - x["out"]["s"][0])
        for x in lines[1:]
        if x["op"] == "sum" and x["tag"].endswith("gram") and x["dims"] < [8] and x["out"]["s"][0] > 4 and len(x["in"]) == 1
        if "o" in x["out"] and x["in"][0]["b"].startswith("coins.")
    ][0]
    or [x["dims"].__setitem__(-1, x["dims"][-1] - 1) for x in public(lam(), "copy")],
    "the last one does": lambda: on_words(1)["dims"].__setitem__(0, on_words(1)["dims"][0] - 1),
    "so do plain check sums": lambda: on_words(0)["dims"].__setitem__(0, on_words(0)["dims"][0] - 1),
    "it isn't taken": lambda: lines.remove(public(thetas(0)["out"])[0]),
    "it is taken twice": lambda: lines.insert(lines.index(x := public(thetas(0)["out"])[0]), x),
    "only the prover takes it": lambda: public(thetas(0)["out"])[0].update(who="p"),
    "a masked weight is closed without it": lambda: lines.remove(public(thetas(0)["out"], who="v")[0]),
    "it meets other values": lambda: (x := public(thetas(0)["out"])[0]["out"]).update(o=x.get("o", 0) + 4),
    "a copy lacks its claim": lambda: unclaimed(1),
    "it has other rows": lambda: writing(thetas(1)["in"][-1], "copy")[0]["in"].update(b=uniform()["b"]),
    "or older ones too": lambda: writing(thetas(1)["in"][-1], "copy")[0]["in"].update(
        b=writing(writing(lam())[0]["in"][1], "copy")[0]["in"]["b"]
    ),
    "plain check sums lack the lanes": lambda: on_words(0)["in"][1].update(s=[0, 0]),
    "the last copy does": lambda: on_words(1)["in"][1].update(s=[0, 0]),
    "it lacks the rows": lambda: on_words(1)["in"].pop(0),
    "or its term": lambda: word_term()[0]["summands"].remove(word_term()[1]),
    "or the cards": lambda: word_term()[1]["in"].pop(1) if lines[0]["cards"] > 1 else [][0],
    "or its places": lambda: lines.remove(writing(word_term()[1]["in"][0])[0]),
    "zeta repeats": lambda: [x["s"].__setitem__(-1, 0) for x in writing(line("transpose")["zeta"])[0]["in"]],
    "blank pages have no rule": lambda: lines.remove(
        [x for x in lines[1:] if x["op"] == "sum" and x["out"]["s"] == [257] and line("sums", "regions")][0]
    ),
    "they take another kind's": lambda: [x for x in lines[1:] if x["op"] == "copy" and x["out"]["b"].startswith("k.")][
        0
    ]["in"].update(o=0),
    "they aren't shown whole": lambda: [
        x
        for x in lines[1:]
        if x["op"] == "sum" and x["dims"] == [line("sums", "regions")["regions"][0]["pages"], 256] and len(x["in"]) == 3
    ][0]["dims"].__setitem__(0, 4),
    "two pieces share a page": lambda: [
        x["tables"][1].update(first=x["tables"][0]["first"])
        for x in lines[1:]
        if x["op"] == "sums" and len(x.get("regions", ())) > 2
    ][0],
    "labels are free": lambda: beside["class"].remove(
        [x for x in beside["class"] if re.search(r'phi.*"in":.."b":"coins[^{]*."b":"t\.[^{]*"scale":-1,', x)][-1]
    ),
    "a bit of them is": lambda: beside["class"].append(
        beside["class"]
        .pop([i for i, x in enumerate(beside["class"]) if '"in":[{"b":"pages' in x][0] + 3)
        .replace('"o":1,', "")
    ),
    "only two outside points are joined": lambda: reading(line("commit", "points")["answers"]["b"])[0][
        "dims"
    ].__setitem__(-1, 2),
    "outside points share a coin": lambda: reading(line("commit")["answers"]["b"])[0]["in"][1]["s"].__setitem__(-1, 0),
    "positions share theirs": lambda: reading(line("open")["cols"]["b"])[0]["in"][1]["s"].__setitem__(-1, 0),
    "a second fold is the first": lambda: mixing()["in"][-2]["s"].__setitem__(mixing()["in"][-1]["s"].index(0), 0),
    "it isn't tested": lambda: mixing()["dims"].__setitem__(mixing()["in"][-1]["s"].index(0), 1),
    "folds share their coin": lambda: [
        x for x in (mixing(), *reading(mixing()["out"]["b"])) if x["out"]["b"].startswith("phi.")
    ][0]["in"][0].update(s=[0, 0]),
    "a tie's points are one coin": lambda: line("tie").update(z=line("given")["z"]),
    "a tie books its points as positions": lambda: line("tie", "skip").pop("skip"),
    "or counts with a wider pad": lambda: line("tie", "skip").update(pad=line("tie")["tails"] // 2),
    "an open counts with a shorter one": lambda: line("open", "keep", "salt").update(pad=2),
    "its answers read the whole tail": lambda: line("tie", "skip")
    and line("evaluate").update(tail=padding("pad.")["in"] | {"o": 0}),
    "they read coins for a pad": lambda: padding("pad.")["in"].update(o=0),
    "its words are coins": lambda: padding("tails.")["in"].update(o=0),
    "outside points weigh coins": lambda: [x["in"][-1].update(o=0) for x in sampling()[:1]][0],
    "they weigh other words": lambda: sampling()[0]["out"].update(o=sampling()[0]["out"]["o"] - 16),
    "or all cards": lambda: [x["in"].pop(1) for x in sampling() if len(x["in"]) == 3][0],
    "or replace the positions' weights": lambda: sampling()[0].update(add=False),
    "or come twice": lambda: lines.insert(lines.index(x := sampling()[0]), x),
    "or have other powers": lambda: line("powers", out={"b": sampling()[0]["in"][-1]["b"]}).update(len=16),
    "a pad is cleared": lambda: after(x := padding("pad."), "zero", out=x["out"]["b"]),
    "rows lack pads": lambda: [padding(name)["dims"].__setitem__(0, 1) for name in ("pad.", "tails.")],
    "they miss the pad": lambda: lines.remove(sampling()[0]),
    "positions use up the pad": lambda: [
        x.update(t=x["tails"] - 15) for x in lines[1:] if x["op"] == "open" and "keep" in x
    ][0],
    "own answers read the whole tail": lambda: line("commit", "skip").pop("skip"),
    "they have no pad": lambda: line("commit", "skip").update(skip=line("commit", "skip")["tails"]),
    "they skip fewer coins": lambda: line("commit", "skip").update(skip=line("commit", "skip")["skip"] - 1),
    "the last ones do": lambda: line("commit", "skip", n=-1).update(skip=line("commit", "skip", n=-1)["skip"] - 1),
    "own points weigh coins": lambda: sampling(of="commit")[0]["in"][-1].update(o=0),
    "they miss their pad": lambda: lines.remove(sampling(of="commit")[0]),
    "the last ones miss it": lambda: lines.remove(sampling(of="commit")[-1]),
    "they weigh it twice": lambda: lines.insert(lines.index(x := sampling(of="commit")[0]), x),
    "or other words": lambda: (x := sampling(of="commit")[0]["out"]).update(o=x["o"] - 1),
    "one fold has no rest": lambda: [lines.remove(x) for x in (ahead(), sampling("ahead.", "commit")[0], resting()[0])],
    "its rest isn't joined": lambda: lines.remove(resting()[0]),
    "nor the tail to it": lambda: lines.remove(sampling("ahead.", "commit")[0]),
    "it has the answers' coins": lambda: [
        x.update(o=x["o"] - ahead()["t"] - 1) for x in (resting()[0]["in"][-1], ahead()["w"])
    ],
    "or one coin": lambda: resting()[0]["in"][-1]["s"].__setitem__(-1, 0),
    "or the test's": lambda: [x.update(o=x["o"] - 1) for x in (resting()[0]["in"][-1], ahead()["w"])],
    "its points share a word": lambda: resting()[0]["out"]["s"].__setitem__(-1, 0),
    "the cards share its rows": lambda: resting()[0]["in"][1].pop("c") * [1][lines[0]["cards"] < 2],
    "it lies with the folded rows": lambda: resting()[0]["out"].update(b=sampling("ahead.", "commit")[0]["out"]["b"]),
    "the values do too": lambda: [
        x["out"].update(b=sampling("ahead.", "commit")[0]["out"]["b"])
        for y in [resting()[0]]
        for x in writing(y["out"])
        if x["in"][0] | {"s": 0} == y["in"][0] | {"s": 0}
    ],
    "its powers aren't woven": lambda: ahead().pop("woven") if ahead().get("woven") else [][0],
    "or short": lambda: ahead().update(len=1),
    "or cleared": lambda: after(ahead(), "zero", out=ahead()["out"]["b"]),
    "a tail meets one position": lambda: on_tail().update(t=1),
    "or other coins": lambda: on_tail()["w"].update(o=on_tail()["w"].get("o", 0) + 1),
    "a last pad is tested in one row": lambda: sampling(of="commit")[-1]["dims"].__setitem__(0, 1),
    "they are one power": lambda: sampling("ahead.", "commit")[0]["in"][-1].update(s=[0]),
    "they are joined under one": lambda: reading(line("tie")["in"]["b"])[0]["in"][1].update(s=[0, 0]),
    "absent places are free": lambda: lines.remove(absent()),
    "only the prover rules them": lambda: lines.remove(following(absent(), "sum", who="v", **{"in": absent()["in"]})),
    "one of them is": lambda: absent()["in"][3].update(o=absent()["in"][3]["o"] - 1),
    "they share weights": lambda: absent()["in"][2].update(c=0),
    "drawn places share weights": lambda: writing(
        [x for x in writing(hidden()[1]) if "l" in x["out"] and line("clear")][0]["in"][0]
    )[0]["in"][-1].update(s=[0] * 9),
    "bits share weights": lambda: squares(bits())["in"][1]["s"].__setitem__(-1, 0),
    "cells share weights": lambda: reading(gates()["summands"][0]["in"][0]["b"], scale=-1)[0]["in"][0].update(c=0),
    "two corners are one": lambda: writing(writing(line("lanes", "along")["lambda"])[0]["in"][1], "copy")[-1]["in"][
        "s"
    ].__setitem__(0, 0),
    "the chain's sums share weights": lambda: [
        x
        for x in lines[lines.index(sums()[0]) :]
        if x["op"] == "sum" and x["dims"][1:] == [12] and x["out"]["b"].startswith("weights.")
    ][0]["in"][1].update(s=[0, 0]),
    "e' precedes the totals": lambda: lines.insert(
        lines.index(line("check", n=-1)) - 1,
        lines.pop(lines.index([x for x in lines[1:] if x["op"] == "send" and x["in"]["b"].startswith("masked.")][0])),
    ),
    "a message follows the last toss": lambda: lines.append(
        [x for x in lines[1:] if x["op"] == "send" and x["in"]["b"].startswith("masked.")][0]
    ),
    "the equation isn't checked": lambda: lines.remove(
        [
            x
            for x in lines[1:]
            if x["op"] == "check"
            and x["in"]["b"] == reading(line("sumcheck", n=-1)["phi"]["b"], dims=[2])[0]["out"]["b"]
        ][0]
    ),
    "it is checked on a second buffer": lambda: checked_on("{}_1", "pages of x.{}"),
    "or under a name with an escape": lambda: checked_on("{}~"),
    "or on a constant": lambda: lines.insert(
        lines.index(x := line("check", who="v", n=-1)), dict(op="const", who="v", tag="", out=x["in"]["b"], data=[0, 0])
    ),
    "the running claim is cleared": lambda: after(x := line("sumcheck"), "zero", who="v", out=x["phi"]["b"]),
    "or the binary one": lambda: after(x := line("bitfold"), "zero", who="v", out=x["phi"]["b"]),
    "a buffer is declared twice": lambda: line("work") and lines.append(line("buf")),
    "a key comes twice": lambda: line("random").update({"op~": "random", "op": "zero"}),
    "a client reads by a list": lambda: (x := line("sum", who="c")["in"][0]).update(
        l={"b": [y["name"] for y in lines if y.get("kind") == "list" and "const" in y["name"]][0], "s": [0] * len(x["s"])}, ls=1
    ),
    "only the prover checks": lambda: (x := line("check")).update(who="p")
    or lines.insert(lines.index(x), dict(op="zero", who="p", tag="", out=x["in"]["b"])),
    "only the prover works": lambda: line("work", n=5).update(who="p"),
    "a client checks nothing": lambda: lines.remove(reading(line("input")["out"])[0]),
    "a client's question may leave its slot": lambda: line("input", "marked") and lines.remove(line("check", who="c")),
    "a client forgets a piece's mark": lambda: lines.remove(line("sum", who="c", scale=2)),
    "a client's factor is right only modulo 2^31 - 1": lambda: line("sum", who="c", dims=[2]).update(scale=2**31),
    "its term cancels in the field": lambda: lines.insert(
        lines.index(x := line("sum", who="c", dims=[2])), x | {"scale": str(-pow(SMALL, -1, PRIME) % PRIME * SMALL)}
    ),
    "a sample's factor is right only modulo 2^31 - 1": lambda: [
        x.update(scale=x["scale"] + 2**31 - 1) for x in [reading(line("lanes", "told")["told"]["b"])[-1]]
    ],
    "N's digits count fourfold": lambda: [x.update(scale=4) for x in on_digits(0)],
    "its parities threefold": lambda: [x.update(scale=3) for x in on_digits(1)],
    "a client's rows share weights": lambda: writing(
        [x for x in lines[1:] if x.get("who") == "c"][-2]["in"][-1], "sum"
    )[0]["in"][-1]["s"].__setitem__(-1, 0),
    "a client's tokens share weights": lambda: writing(line("input", "w")["w"], "sum")[0]["in"][-1]["s"].__setitem__(-1, 0),
    "a client forgets its score": lambda: lines.remove(line("sum", who="c", dims=[2])),
    "the bits check nothing": lambda: lines.remove(line("reveal")),
    "no bits are heard": lambda: line("reveal", "bits").update(bits=0),
    "the bits' values weren't sent": lambda: writing(line("reveal", "bits")["values"])[0]["in"][0].update(
        b=line("commit")["answers"]["b"]
    ),
    "a client's value is another message": lambda: writing(line("input")["values"])[0]["in"][0].update(
        b=line("send")["in"]["b"]
    ),
    "a client's value is a constant": lambda: line("input")["values"].update(b=line("input")["table"]["b"]),
    "one row's value isn't joined": lambda: (
        x := reading(reading(reading(line("open")["cols"]["b"])[0]["out"]["b"])[0]["in"][1]["b"], scale=-1)[0]
    )["dims"].__setitem__(-1, x["dims"][-1] - 1),
    "a fold's last word isn't tested": lambda: (x := reading(line("powers", "pos")["out"]["b"])[-1])[
        "dims"
    ].__setitem__(-1, x["dims"][-1] - 1),
    "two folds' words share weights": lambda: [
        x for x in reading(line("powers", "pos")["out"]["b"]) if x["dims"][0] == 2 and not x["in"][-1]["s"][0]
    ][0]["in"].pop(0),
    "entry rules stay behind": lambda: [
        *map(
            lines.remove,
            reading(
                [x for x in lines[1:] if x["op"] == "sum" and "l" in x["out"] and x["tag"].endswith("gram")][0]["out"][
                    "b"
                ],
                "copy",
            ),
        )
    ],
    "a fingerprint's point has one variable": lambda: reading(line("powers", len=6, t=1, who="pv")["out"]["b"])[0][
        "in"
    ].pop(0),
    "two kept roots share row weights": lambda: [
        y["in"].update(x["in"])
        for x, w, y in zip(lines[1:], lines[2:], lines[6:])
        if (x["op"], w["op"], y["op"]) == ("copy", "work", "copy") and x["dims"] == y["dims"]
    ][0],
    "parts take the cards' coins": lambda: (
        x := [x["in"] for x in lines[1:] if x["op"] == "sum" and x["tag"].endswith("whole") and len(x["in"]) == 3][0]
    )[1].update(b=x[0]["b"], o=x[0].get("o", 0)),
    "the last rows follow their positions": lambda: lines.insert(
        lines.index(line("open", n=-1)), lines.pop(lines.index(line("send", n=-1)))
    ),
    "a mask is taken off again": lambda: after(
        pad(), "sum", out=pad()["out"], dims=pad()["dims"], scale=-1, add=True, **{"in": [pad()["in"]]}
    ),
    "or a copy of it": lambda: after(
        x := set_aside(pad()), "sum", out=pad()["out"], dims=x["dims"], scale=-1, add=True, **{"in": [x["out"]]}
    ),
    "a pool changes in its sheet": lambda: after(
        held(), "sum", out=held()["out"], dims=[1], scale=0, add=False, **{"in": []}
    ),
    "it is cleared there": lambda: after(held(), "zero", out=held()["out"]["b"]),
    "it gets there times 0": lambda: held().update(op="sum", scale=0, add=False, **{"in": [held()["in"]]}),
    "binary masks change in their sheet": lambda: after(
        x := line("unpack"), "sum", out=x["out"] | {"s": [1]}, dims=[1], scale=0, add=False, **{"in": []}
    ),
    "seals have no masks": scaled_seal,
    "a call reads masks": lambda: after(masks(), "call", name="any", args={}, bufs={"in": masks()["out"]}, writes=[]),
    "or their sheet": lambda: after(
        line("lanes"), "call", name="any", args={}, bufs={"in": held()["out"]["b"]}, writes=[]
    ),
    "a told value does": lambda: [
        after(y, "sum", out=y["out"], dims=y["dims"], scale=-1, add=True, **{"in": [held()["out"] | {"s": y["out"]["s"]}]})
        for x in [[x for x in lines[1:] if x["op"] == "send" and line("buf", name=x["in"]["b"])["each"]][0]]
        for y in writing(x["in"])[:1] * x["in"]["b"].startswith("t.")
    ][0],
    "a buffer isn't cleared": lambda: lines.remove(line("zero", out=line("foldrows", "add")["out"]["b"])),
    "nor is a sheet's room": lambda: lines.remove(
        [x for x in lines[1:] if x.get("in") == [] and x["who"] == "p" and not (x["scale"] or "counts." in x["out"]["b"])][0]
    ),
    "a row holds its own tail": lambda: into_rows(x := line("commit", "woven", n=1), x),
    "or an older one": lambda: into_rows(line("commit"), line("commit", "woven", n=1)),
    "a model names a stream": lambda: tail().update(private="config"),
    "a term is overwritten": lambda: [
        y
        for terms in [[x for x in lines[1:] if x["op"] == "sum" and "v" in x["who"] and "weights." in x["out"]["b"]]]
        for x, y in zip(terms, terms[1:])
        if x["out"] == y["out"]
    ][0].update(add=False),
    "the closing has older masks": lambda: gates().update(
        {
            key: line("sumcheck")[key] | {"o": line("buf", name=line("sumcheck")["masks"]["b"])["n"]}
            for key in ("masks", "maskw")
        }
    ),
    "a fold is too long at its points": lambda: [
        x for x in lines[1:] if x["op"] == "powers" and x.get("x") == line("commit")["z"] and "v" in x["who"]
    ][0].update(len=line("commit")["n"]),
    "an open leaves out a row": lambda: line("open").update(rows=line("open")["rows"] - 1),
    "one outside point": lambda: line("commit").update(points=1),
    "two trees have one name": lambda: change("tree", line("commit", n=1)["tree"], line("commit")["tree"]),
    "two binary roots do": lambda: line("bitcommit", n=1).update(tree=line("bitcommit")["tree"]),
    "cells are too few": lambda: line("bitopen").update(cell=line("bitopen")["n"]),
    "far strings overlap": lambda: [
        y.update(first=int(x["first"]) + 1)
        for x, y in zip(lines[1:], lines[3:])
        if x["op"] == y["op"] == "coins" and line("buf", name=x["out"])["n"] > 1
    ][0],
    "the first corners read the last": lambda: (x := writing(writing(line("lanes", "along")["lambda"])[0]["in"][1]))[0][
        "in"
    ].append(writing(x[0]["out"], "copy")[-1]["in"] | {"s": [0] * len(x[0]["dims"])}),
    "the thin program goes on": lambda: beside["thin"].append(
        [x for x in beside["thin"] if x.startswith('{"op":"check"')][-1]
    ),
    "a set has one point": lambda: line("products", n=1, tag="sets").update(x=line("products", tag="sets")["x"]),
    "two sets share their points": lambda: [
        x["x"].update(o=x["x"].get("o", 0) % 2)
        for x in lines[1:]
        if x["op"] == "products"
        and x["x"]["b"].startswith("coins.")
        and line("count", n=-1)["out"] != line("count")["out"]
    ][0],
    "some other bits aren't tested": lambda: lines.remove(
        squares(
            [
                x
                for x in lines[1:]
                if x["op"] == "binary" and x["out"]["b"].startswith("u.") and x["n"] * lines[0]["cards"] == 128
            ][0]
        )
    ),
    "the last copy's cards share a coin": lambda: [
        s
        for x in lines[1:]
        if x["op"] == "sumcheck"
        for s in x["summands"]
        if s["in"][-1]["b"].startswith("words.") and s["in"][-1]["pow"] == 2
    ][0]["in"].pop(0),
    "the polynomial's cards share a coin": lambda: [
        x
        for x in lines[1:]
        if x["op"] == "sum" and x["tag"].endswith("whole") and x["in"][-1:] and x["in"][-1]["b"].startswith("powers.")
    ][0]["in"][0].update(c=0),
    "rows' values aren't joined": lambda: lines.remove(
        reading(reading(reading(line("open")["cols"]["b"])[0]["out"]["b"])[0]["in"][1]["b"], scale=-1)[0]
    ),
    "the equation is checked on one row": lambda: line("check", who="v", n=-1).update(n=1),
    "masks' weights miss their place": lambda: (
        x := reading(line("sumcheck", "maskw")["maskw"]["b"], "copy")[0]["out"]
    ).update(o=x.get("o", 0) + 1),
    "a pool's end isn't committed": lambda: [
        x["dims"].__setitem__(-1, x["dims"][-1] - 1)
        for key in ("masks", "maskw")
        for x in reading(line("sumcheck", "maskw", n=-1)[key]["b"], "copy")[:1]
    ][1],
    "a sum-check weighs other masks": lambda: (x := line("sumcheck", "maskw", n=1)["maskw"]).update(o=x.get("o", 0) + 1),
    "last weights are one word off": lambda: (x := on_shown()[0]["in"][1]).update(o=x["o"] - 1),
    "last weights are left out": lambda: lines.remove(on_shown()[0]),
    "some of them are": lambda: (x := on_shown()[0]).update(dims=[2, x["dims"][1] - 1]),
    "last weights meet other rows": lambda: on_shown()[0]["in"][1].update(b=on_shown()[1]["in"][1]["b"]),
    "values beside the last masks are free": lambda: lines.remove(
        [x for x in writing(line("handover")["outs"][1]["spot"]) if x["scale"] == -1][0]
    ),
    "a fold's shares take one coin": lambda: [
        x
        for x in lines[lines.index(line("handover")) :]
        if x["op"] == "sum" and x["dims"] == [2] and len(x["in"]) == 1 and x["out"]["b"].startswith("weights.")
    ][0]["in"][0].update(s=[0]),
    "coins on G come early": lambda: [
        early(x := writing(on_grams()["in"][0], "coins")[0], "commit"),
        x.update(first=2**50),
    ],
    "entry rules take constants": lambda: on_grams()["in"][0].update(b=on_grams()["in"][1]["b"], o=0),
    "totals share a coin": lambda: [
        x
        for x in lines[1:]
        if x["op"] == "sum" and x["scale"] == -1 and len(x["in"]) == 1 and x["out"]["s"][-1] == x["dims"][-1] + 1 > 9
        if any(x["in"][0]["s"])
    ][0]["in"][0]["s"].__setitem__(-1, 0),
    "told values share a coin": lambda: [
        x
        for y in lines[1:]
        if y["op"] == "send" and y["in"]["b"].startswith("t.") and line("reveal")
        for x in reading(y["in"]["b"])
        if x["in"][1:] and "c" in x["in"][1]
    ][0]["in"][1].update(c=0),
    "a section has no range": lambda: line(
        "const",
        out=[
            x["in"][1]["b"]
            for x in lines[lines.index(line("digitsum")) :]
            if x["op"] == "sum"
            and x["tag"].endswith("advice")
            and len(x["in"]) == 2
            and x["in"][1]["b"].startswith("const.")
            and x["in"][0].get("c")
            and x["who"] == "pv"
        ][0],
    )["data"].__setitem__(0, 0),
    "a set's points are constants": lambda: line("products", tag="sets")["x"].update(b=line("const")["out"], o=0),
    "too few samples": lambda: line("lanes", "along").update(along=line("lanes")["along"] - 1),
    "no samples": lambda: line("lanes", "along").pop("along"),
    "the samples' points come early": lambda: early(writing(line("lanes", "along")["at"], "coins")[0], "sumcheck"),
    "their slopes aren't joined": lambda: lines.remove(reading(line("lanes", "along")["told"]["b"])[0]),
    "their first values aren't": lambda: lines.remove(public(first()["in"])[0]),
    "their masks are a sum-check's": lambda: line("lanes", "along").update(pads=line("lanes")["masks"]),
    "a round states its degree": lambda: ([] if beside["class"] else [line("sumcheck")])[0].update(degree=9),
    "advice: S isn't checked": lambda: lines.remove(following(line("digitsum"), "check")),
    "advice: S isn't joined": lambda: lines.remove(reading(following(line("digitsum"), "send")["in"]["b"])[-1]),
    "advice: S is longer": lambda: following(line("digitsum"), "send").update(n=30),
    "advice: a section is left out": lambda: lines.remove(line("digitsum")),
    "advice: two axes share coins": lambda: writing(line("digitsum")["wl"], "eq")[0]["r"].update(
        writing(line("digitsum")["wa"], "eq")[0]["r"]
    ),
    "advice: its point comes early": lambda: early(
        (x := writing(writing(line("digitsum")["wl"], "eq")[0]["r"], "coins")[0]).update(first=2**60) or x, "advice"
    ),
    "advice: Y comes before S": lambda: early(
        (x := following(line("digitsum"), "coins")).update(first=2**60) or x, "send"
    ),
    "tenants: a house has two bits": lambda: [t for t in line("sums", "houses")["tables"] if "tenant" in t][0].update(
        tenant="9:0"
    ),
    "tenants: pages overlap": lambda: [t for t in line("sums", "houses")["tables"] if "tenant" in t][-1].update(
        first=line("sums", "houses")["houses"][-1]["first"]
    ),
    "tenants: blanks are free": lambda: lines.remove(blank()[0]),
    "tenants: one is left out of the blanks' rule": lambda: lines.remove(blank()[1]),
    "tenants: idle entries aren't counted": lambda: lines.remove(
        reading([x for x in blank() if x["dims"] == [1]][0]["out"]["b"])[0]
    ),
    "tenants: nothing ends on the bits": lambda: lines.remove(
        [
            x
            for x in lines[1:]
            if x["op"] == "sum" and x["tag"].endswith("tenants") and x["out"]["b"].startswith("weights.")
        ][0]
    ),
    "tenants: one counts a further page": lambda: (
        x := [x for x in lines[1:] if x["op"] == "sum" and x["out"]["b"].startswith("pages.")][1]
    )["dims"].__setitem__(-2, x["dims"][-2] + 1),
    "tenants: one counts blank places": lambda: (
        x := [
            x
            for x in lines[1:]
            if x["op"] == "copy"
            and x["out"]["b"].startswith("padded.")
            and x["in"]["b"].startswith("const.")
            and x["tag"].endswith("lanes")
            and blank()
        ][0]
    )["dims"].__setitem__(-1, x["dims"][-1] + 1),
    "tenants: a copy isn't laid": lambda: lines.remove(
        [x for x in lines[1:] if x["op"] == "copy" and x["out"]["b"].startswith("house of copy")][0]
    ),
    "tenants: other coins for the chain": lambda: line("raise", "tenant", n=1)["out"].update(o=192),
    "tenants: places have other weights": lambda: writing(writing(reach()["in"][3])[0]["in"][1], "copy")[0][
        "in"
    ].update(reach()["in"][0]),
    "tenants: all places of one do": lambda: writing(reach(0)["in"][3])[0]["in"][1].update(b=reach()["in"][0]["b"]),
    "tenants: a blank place gets one later": lambda: after(
        x := writing(writing(reach()["in"][3])[0]["in"][1], "copy")[0],
        "sum",
        out=x["out"] | {"o": 70},
        dims=[1],
        scale=1,
        add=True,
        **{"in": []},
    ),
    "tenants: blocks share a mask": lambda: writing(reach()["in"][3])[0]["in"][1].update(s=[0, 1]),
    "tenants: the first block's counts for all": lambda: reach()["in"][3].update(s=[0]),
    "tenants: one ends at another point": lambda: writing(reach()["in"][3])[0]["in"][0].update(
        b=line("lanes")["lambda"]["b"]
    ),
    "tenants: one has the other side's bit": lambda: other_side(reach()),
    "tenants: its claims have": lambda: other_side(starting("sum", "owed.", "coef", "weights")[1]),
    "tenants: its idle claims have": lambda: starting("sum", "owed.", "t", "eq")[0]["out"].update(o=0),
    "tenants: its claims are lost": lambda: lines.remove(starting("sum", "owed.", "coef", "weights")[1]),
    "tenants: or doubled": lambda: starting("sum", "owed.", "coef", "weights")[-1].update(scale=2),
    "tenants: an idle claim is lost": lambda: lines.remove(starting("sum", "owed.", "t", "eq")[-1]),
    "tenants: claims lie on other pages": lambda: (
        x := writing(starting("sum", "owed.", "coef", "weights")[1]["in"][1])[0]["in"][1]
    ).update(o=x["o"] + 1),
    "tenants: lambda is read from another row": lambda: writing(starting("sum", "owed.", "k")[-1]["in"][1])[0]["in"][0].update(o=1),
    "tenants: squares have the other factor": lambda: writing(reach()["in"][1])[1]["in"][0].update(o=1),
    "tenants: a bit weighs another term": lambda: [x for x in starting("sum", "hidden.") if "tenant" not in x][0]["in"].append(
        starting("sum", "tenants.")[0]["out"] | {"s": []}
    ),
    "tenants: one takes a term off": lambda: after(x := on_u(), "sum", **{key: x[key] for key in ("out", "dims", "in", "add", "tenant")}, scale=-1),
    "tenants: one weighs other words": lambda: on_u()["out"].update(o=0),
    "tenants: by another factor": lambda: writing(on_u()["in"][0])[0].update(scale=2),
    "tenants: it has another's k": lambda: [
        x["in"][1].update(o=x["in"][1]["o"] - 2) for x in writing(reach()["in"][1])
    ],
    "tenants: more idle entries": lambda: [x.update(scale=x["scale"] + 64) for x in starting("sum", "owed.", "k")[:2]][
        0
    ],
    "tenants: more blanks": lambda: (x := starting("sum", "owed.")[0]).update(scale=x["scale"] + 1),
    "tenants: sides add up": lambda: line(
        "const", out=starting("sum", "weights.", tag="tenants")[0]["in"][2]["b"]
    ).update(data=[1, 1]),
    "tenants: bits share a weight": lambda: starting("sum", "weights.", tag="tenants")[0]["out"].update(s=[0, 0]),
    "tenants: a term replaces another": lambda: starting("sum", "owed.")[3].update(add=False),
    "tenants: a stage's terms do": lambda: starting("sum", "weights.", tag="tenants")[-1].update(add=False),
    "tenants: they are wiped": lambda: after(
        x := starting("sum", "weights.", tag="tenants")[0], "zero", out=x["out"]["b"]
    ),
    "tenants: sides share a weight": lambda: writing(starting("sum", "weights.", tag="tenants")[0]["in"][1])[0]["in"][1].update(s=[0]),
    "tenants: bits end at another point": lambda: (x := starting("sum", "weights.", tag="tenants")[0]["in"])[0].update(
        b=writing(x[1])[0]["in"][1]["b"]
    ),
    "tenants: another bit": lambda: starting("sum", "weights.", tag="tenants")[-1]["out"].update(o=1),
    "tenants: the bits' sum-check is bare": lambda: [
        [x.pop(key, 0) for key in ("masks", "maskw", "last")]
        for x in lines[1:]
        if x["op"] == "sumcheck" and x["tag"].endswith("tenants")
    ][0],
    "tenants: a bare one reads a bit": lambda: bare_operand()["in"].append(
        starting("sum", "tenants.")[0]["out"] | {"s": [0] * len(bare_operand()["dims"])}
    ),
    "tenants: or a line that may be left out": lambda: blank()[0] and bare_operand().update(tenant="0:0"),
    "masks may be left out": lambda: masks().update(tenant="0:0"),
    "late masks may be": lambda: reading(line("values", planes={"b": late()["out"]})["out"]["b"])[0].update(tenant="0:0"),
    "a sample's mask may be": lambda: starting("sum", "t.", "random.")[-1].update(tenant="0:0"),
    "a fingerprint's table may be": lambda: line("bitproduct")["tables"][0].update(tenant="0:0"),
    "tenants: a line has another name": lambda: line("copy", "tenant").update(tenant="99:0"),
    "tenants: another's line reads it": lambda: line("raise", "tenant").pop("tenant"),
    "vacancies: their sum-check is bare": lambda: [vacancy().pop(key, 0) for key in ("masks", "maskw", "last")],
    "switches: they aren't claimed": lambda: lines.remove(reading(on_bits()["w"]["b"])[-1]),
    "switches: the cards read the same": lambda: on_bits()["in"].pop("c"),
    "switches: limbs have other weights": lambda: [
        x["data"].reverse() for x in lines[1:] if x["op"] == "const" and x["data"][3:] == [str(2**59)] and on_bits()
    ][0],
    "switches: limbs share a weight": lambda: [
        x["in"][1].update(s=[0]) for y in lines[1:] if y["op"] == "const" and y["data"][3:] == [str(2**59)] and on_bits() for x in reading(y["out"])
    ][0],
    "vacancies: columns share a weight in the claim": lambda: reading(vacancy()["coef"]["b"])[0]["in"][2].update(s=[0]),
    "vacancies: limbs do": lambda: reading(reading(vacancy()["coef"]["b"])[0]["out"]["b"])[0]["in"][1].update(s=[0, 0]),
    "vacancies: a term on the bits replaces another": lambda: reading(vacancy()["coef"]["b"])[4].update(add=False),
    "switches: 2 is a bit": lambda: [x for x in lines[1:] if x["op"] == "const" and len(x["data"]) == 12 and vacancy()][
        0
    ]["data"].__setitem__(9, str(2**70)),
    "switches: they are in another set": lambda: [
        x["x"].update(o=x["x"]["o"] - 10) for x in starting("products", "", "all/tenants")
    ][0],
    "switches: they are in none": lambda: [lines.remove(x) for x in starting("products", "", "all/tenants")][0],
    "switches: the set reads another place": lambda: vacancy()
    and reading(starting("limbsums", "", "all/tenants")[-1]["w"]["b"])[-1]["out"].update(o=9),
    "vacancies: one is left out": lambda: (x := vacancy()["summands"][0]["dims"][0]).update(n=x["n"] - 1),
    "vacancies: they share a coin": lambda: vacancy()["summands"][0]["in"][0].update(o=0),
    "vacancies: a row is left out": lambda: (
        x := writing(starting("sum", "folds.", "limb")[0]["in"][0], "limbsums")[0]
    ).update(rows=x["rows"] - 1),
    "vacancies: rows share a weight": lambda: writing(
        writing(starting("sum", "folds.", "limb")[0]["in"][0], "limbsums")[0]["w"]
    )[0]["in"][1].update(s=[0]),
    "vacancies: cards do": lambda: writing(writing(starting("sum", "folds.", "limb")[0]["in"][0], "limbsums")[0]["w"])[
        0
    ]["in"].pop(0),
    "vacancies: limbs have fixed weights": lambda: reading(reading(vacancy()["coef"]["b"])[0]["out"]["b"])[0]["in"][
        1
    ].update(b=line("const", data=[1])["out"]),
    "vacancies: one isn't claimed": lambda: lines.remove(
        reading(writing(starting("sum", "folds.", "limb")[0]["in"][0], "limbsums")[0]["w"]["b"])[-1]
    ),
    "vacancies: it is claimed elsewhere": lambda: reading(
        writing(starting("sum", "folds.", "limb")[0]["in"][0], "limbsums")[0]["w"]["b"]
    )[-1]["out"].update(o=4),
    "vacancies: it has another's columns": lambda: reading(vacancy()["coef"]["b"])[0]["in"][1].update(o=1),
    "vacancies: it has no bit": lambda: lines.remove(reading(vacancy()["coef"]["b"])[1]),
    "vacancies: 1 - s lacks its 1": lambda: lines.remove(reading(vacancy()["coef"]["b"])[2]),
    "advice: no range": lambda: lines.remove(range_term()),
    "advice: the range has an older coin": lambda: with_old_point(range_term()),
    "advice: a spare plane is read": lambda: form(128, 32)["data"].__setitem__(126, 2**30),
    "masks are the filler": lambda: masks().update(label=0),
    "masks are the batch's salts": lambda: masks().update(label=line("batch")["salt"]),
    "masks are a tail": lambda: masks().update(label=tail()["label"]),
    "masks serve all proofs": lambda: masks().update(key="weights"),
    "masks aren't drawn": lambda: masks().update(who="v"),
    "a mask is overwritten": lambda: overwrite(masks()),
    "two sum-checks share masks": lambda: line("sumcheck", n=1).update(masks=line("sumcheck")["masks"]),
    "a product of secrets is bare": lambda: [line("sumcheck").pop(key, 0) for key in ("masks", "maskw", "last")],
    "the last one with masks is bare": lambda: [
        x.pop(key, 0) for x in [parting()] for key in ("masks", "maskw", "last")
    ],
    "the signs don't cancel": lambda: [x for x in lines[1:] if x["op"] == "sum" and "signed low" in x["out"]["b"]][0][
        "in"
    ].pop(),
    "one sign cancels all": lambda: [x for x in lines[1:] if x["op"] == "sum" and "signed low" in x["out"]["b"]][0][
        "in"
    ][-1].update(s=[0, 0]),
    "a bare sum-check reads words": lambda: worded_factor(),
    "words weigh what a bare one leaves": lambda: worded_factor(True),
    "a tail is the filler": lambda: tail().update(label=0),
    "a tail is a tree's salts": lambda: tail().update(label=line("commit", "salt")["salt"]),
    "a tail is overwritten": lambda: overwrite(tail()),
    "the cards share a tail": lambda: share(tail()),
    "two trees share a tail": lambda: line("commit", n=1).update(tail=line("commit")["tail"]),
    "two trees share salts": lambda: change("salt", *(line("commit", "salt", n=n)["salt"] for n in (0, 1))),
    "a tree lacks its salts": lambda: change("salt", line("commit", "salt")["salt"], None),
    "clients' masks serve all proofs": lambda: stream(line("batch", "masks")["masks"]).update(key="weights"),
    "the cards share clients' masks": lambda: [
        x["in"] for x in lines[1:] if x["op"] == "copy" and x["out"]["b"].startswith("random.")
    ][0].update(c=0),
    "the cards share g": lambda: share(stream(pad()["in"])),
    "g' and g'' overlap": lambda: pad()["in"].update(s=[1, 1]),
    "a message's masks are cleared": lambda: after(pad(), "zero", out=pad()["out"]["b"]),
    "one of them is overwritten": lambda: after(pad(), "sum", out=pad()["out"], dims=[1, 1], **{"in": []}),
    "one element gets none": lambda: pad()["out"].update(o=pad()["out"]["o"] - 1),
    "a fold's entries aren't tested": lambda: lines.remove(reading(line("powers", "share")["out"]["b"])[-1]),
    "they have the factor 0": lambda: reading(line("powers", "share")["out"]["b"])[-1].update(scale=0),
    "a point has no powers": lambda: line("powers", "x", len=3, who="pv", t=1).update(t=0),
    "a woven test forgets the cards": lambda: [
        x["in"].pop() for x in lines[lines.index(line("powers", "woven", "pos", who="pv")) :][:12] if x["op"] == "sum" and x["in"][-1].get("c")
    ][1],
    "a rider's first values are blanked": lambda: [
        after(next(x for x in lines[1:] if y in x.get("claims", ())), "sum", dims=[4], out=y["z"] | {"s": [1]}, scale=0, add=False, **{"in": []})
        for y in claims(-1)
    ],
    "a buffer is tossed again": lambda: lines.insert(lines.index(x := line("coins", n=3)) + 1, x | {"first": 10**6}),
    "clients' masks are committed late": lambda: late_pool("masks", "input", "w"),
    "those of bits are": lambda: late_pool("verdicts", "reveal", "k"),
    "two oracles share their factor": lambda: crossed(0),
    "or their row weights": lambda: crossed(1),
    "the first folds follow their positions": lambda: late_folds(0),
    "the second do": lambda: late_folds(1),
    "they share a place": lambda: (x := reading(line("powers", "share")["out"]["b"])[-1]["out"]).update(
        s=[*x["s"][:-1], 0]
    ),
    "a late view begins on a used coin": wider,
    "the weights' tail is their salts": lambda: change("label", kept()["label"], line("given", "salt")["salt"]),
    "the weights' tail is overwritten": lambda: overwrite(kept()),
    "the cards share the weights' tail": lambda: share(kept()),
    "two sets of weights share a tail": lambda: change("label", kept()["label"], kept(1)["label"]),
    "a code without salts passes 2^31 points": lambda: [
        x.update(n=2**32, used=x.get("used", x["n"]))
        for x in (line("commit"), line("open", tree=line("commit")["tree"]))
    ],
    "the weights lack salts": lambda: change("salt", line("given", "salt")["salt"], None),
    "a binary tail is the filler": lambda: change("label", line("bitcommit")["label"], 0),
    "a binary tail is the batch's salts": lambda: change("label", line("bitcommit")["label"], line("batch")["salt"]),
    "two binary roots share a tail": lambda: change(
        "label", line("bitcommit")["label"], line("bitcommit", n=1)["label"]
    ),
    "binary masks are a binary tail": lambda: masks("bitfold").update(label=line("bitcommit")["label"]),
    "binary masks serve all proofs": lambda: masks("bitfold").update(key="weights"),
    "binary masks aren't weighed": lambda: lines.remove(on_spelled()[0]),
    "half of them are": lambda: (x := on_spelled()[0]).update(dims=[x["dims"][0] // 2, 128]),
    "they have a further term": lambda: lines.insert(lines.index(x := on_spelled()[0]), x | {"dims": [1, 128]}),
    "their weights reach a later sheet": lambda: lines.insert(
        lines.index(y := last_like(x := on_spelled()[0])) + 1,
        x | {"dims": [1, 128], "out": y["out"] | {"o": line("buf", name=y["out"]["b"])["n"] - 128}},
    ),
    "they miss T's point": lambda: (x := on_spelled()[0])["in"][1].update(b=on_spelled()[-1]["in"][1]["b"], o=0),
    "they aren't bits": lambda: lines.remove([x for x in on_spelled() if x["scale"] == -1][0]),
    "two binary folds share a mask": lambda: line("bitfold", n=1).update(
        {key: line("bitfold")[key] for key in ("masks", "maskw")}
    ),
    "the cards share late masks": lambda: share(late()),
    "late masks serve all proofs": lambda: late().update(key="weights"),
    "a call overwrites late masks": lambda: after(
        late(), "call", name="any", args={}, bufs={"table": late()["out"]}, writes=["table"]
    ),
}

names = re.findall(r'^    (".*?"): ', Path(__file__).read_text().partition("\nFAULTS = {")[2].partition("\n}")[0], re.M)
assert len(names) == len({*names}), "two faults have one name"
# These pass on a toy, which has no targets, but some round must err more.
COUNTED = {
    "the folds have no work": lambda: line("lanes", "work")
    and [x.update(work=0) for i, x in enumerate(lines[1:]) if x["op"] == "lanes" or x["op"] == "sumcheck" and x["rounds"] == 2],
    "nor have the samples' points": lambda: [x for x in lines[: lines.index(points())] if x.get("op") == "work"][-1].update(bits=0),
}


def errors(path):
    """Of each round, with its work."""
    a = reader(path)(path)
    a.conclude()
    return a.errors()[:, 0]


def trial(path, name):
    """The audit's report on the program with this fault, if it has a place for it."""
    global lines, beside
    lines = [*map(json.loads, open(path))]
    beside = {kind: [*open(other)] if os.path.exists(other := f"{path}.{kind}") else [] for kind in ("thin", "class")}
    try:
        (FAULTS | COUNTED)[name]()
    except IndexError:
        return None
    with TemporaryDirectory() as folder:
        body = escaped("\n".join(map(json.dumps, lines[1:])))
        if lines[0]["name"] == "index":
            lines[0]["index"] = lines[0]["index"][:-64] + tagged(body.encode())
        Path(folder, "program").write_text(f"{json.dumps(lines[0])}\n{body}")
        for kind in filter(beside.get, beside):
            Path(folder, f"program.{kind}").write_text("".join(beside[kind]))
        report = audit(f"{folder}/program")
        if name in COUNTED and "passed" in report and (errors(f"{folder}/program") > errors(path)).any():
            report = "AssertionError: counted"
    return report


tried, missed = set(), set()
names = [name for name in FAULTS | COUNTED if re.search(os.environ.get("ONLY", ""), name)]
with ProcessPoolExecutor(int(os.environ.get("ABREAST", 2)), get_context("fork")) as pool:
    for path in sys.argv[1:]:
        assert "passed" in (report := audit(path)), report
        for name, report in zip(names, pool.map(partial(trial, path), names)):
            if report:
                print(f"{name}: {report}", flush=True)
                tried.add(name)
                missed |= set() if "AssertionError" in report else {name}
print(f"Of {len(FAULTS | COUNTED)} faults, {len(tried)} were tried and {len(missed)} missed.")
sys.exit(missed and f"false accept: the audit passed {sorted(missed)}" or not tried)
