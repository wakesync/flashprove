# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Rules on which a planner may slip are proved as they stand, or refused: python3 tests/shares.py DIR"""

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from own import scratch
from plan.audit import audit
from plan.function import Function, axes
from plan.once import Once
from plan.rationals import PRIME
from plan.rooms import roomy
from plan.tensors import Map, Virtual

random, top = np.random.default_rng(0).integers, scratch(sys.argv[1])


def noise(F, name, place, lane):
    t = F.table(name, place, (), lane, {"bits": 8}, hashed=True)
    F.call("noise", {"seed": 1}, writes={"out": t})
    F.hash(t)
    return t


def weights(F, out, name, rows, columns, data):
    (out / name).mkdir(parents=True)
    data.astype(np.int8).tofile(out / name / "x")
    F.fetch(w := F.weights(name, {"x": (rows, columns, 1)}))
    F.wait(w)
    return w


def proved(F, out, *more):
    F.finish(out / "program", out / "setup")
    return not subprocess.run([sys.executable, "tests/prove.py", out, out / "out", "cpu/prove", *more]).returncode


def shares(out, summed):
    """Six ticks read each card's share of one tensor. With 'summed' they hold the sum of the shares, which breaks the rules."""
    F, n = Function("shares", 2), 6
    part, share, row, col, lane = axes(part=2, share=2, row=256, col=4, lane=32)
    w = weights(F, out, "w", (part, share, row), (col, lane), x := random(-60, 60, (2, 2, 256 * 128)))
    a = F.stored("own", (F.public(part, [0, 1]) * w["x"]).sum(part).at({share: F.card}), (F.card, row, col, lane), 1)
    F.program.copy(a.array, w["x"].array.at(part=1).by_card(share))
    for i in range(n):
        u = weights(F, out, f"u{i}", (F.card, row), (col, lane), x[1] + summed * x[1, ::-1])
        t = noise(F, f"t{i}", (row, col), lane)
        F.rule(a - u["x"])
        F.tick(t, open=[u, *[w] * (i == n - 1)])
    return proved(F, out)


def one_card(out):
    """The card's axis gives way to another of size 1."""
    F, (home, row, k, col) = Function("one", 1), axes(home=1, row=64, k=4, col=32)
    by, x = random(1, 4, (4, 64)), random(-9, 9, (64, 32))
    w, u = weights(F, out, "w", (home, row), col, x), weights(F, out, "u", (F.card, row), col, x * by.sum(0)[:, None])
    given = F.given((F.card, k, row), F.program.const(by.ravel().tolist(), card=1, i=256).by_card("card"))
    given.most = 3
    noise(F, "t", (row, k), col)
    F.rule((given * w["x"].at({home: F.card})).sum(k) - u["x"])
    return proved(F, out)


def refuses(why, state, **settings):
    """state(F, x, t) may read a weight on (card, row, owner, j) and a table. What it returns is a rule."""
    try:
        F = Function("refused", 2, **{"large": 2**40} | settings)
        owner, (row, j, *table) = F.another_card("owner"), axes(row=2, j=2**13, place=16, lane=32)
        F.fetch(w := F.weights("w", {"x": ((F.card, row), (owner, j), 1)}))
        F.wait(w)
        F.rule(state(F, w["x"], F.program.once or noise(F, "t", *table)))
        F.finish(settings.get("rooms") and top / "refused")
    except ValueError as end:
        assert why in str(end), end
    else:
        sys.exit(f"planned, but {why}")


refuses("leaves no bits", None, toy=True, query_work=17)


def on_second_card(F, x, _):
    _, row, owner, j = x.axes
    a, b, c = (F.public((y, j), np.arange(y.size * j.size) % 3) for y in (owner, owner, row))
    return (x * a * b * c).sum(owner, j)


def swapped(F, x, _):
    _, row, owner, _ = x.axes
    m = F.map(axes(tile=3), (row, owner), [0, 2, 3])
    return (m * m.at({(row, owner): (owner, row)}) * x).sum(row, owner)


def listed(F, x, _):
    card, other = F.card, axes(other=2)
    m = Map((card,), (other,), array=F.program.const([0, 1], "list", card=2).by_card("card"))
    return (m * x.at({card: 0})).sum(card, other)


def copied(F, x, t, read):
    """A table that isn't hashed has a copy, which reads at drawn places."""
    u = F.table("u", place := axes(far=256), (), t.lanes, {"bits": 8})
    F.call("noise", {"seed": 1}, writes={"out": u})
    u.rule(u.bits - read(place))
    F.tick(u)
    return x


def on_other_cards(F, x, t):
    card, row, owner, _ = x.axes
    a = lambda on: F.stored("a", t.bits.sum(t.place), (card, on, row, t.lanes), 1)
    return copied(F, x, t, lambda on: a(on).at({(card, row): (owner, card)}).sum(owner))


def on_live_places(F, x, t):
    return copied(F, x, t, lambda on: F.stored("a", x.sum(x.axes[1:]), (F.card, part(on, 40), t.lanes), 1))


def varying(F, x, t):
    form, plane = axes(form=1, digit=2)
    u = F.table("u", t.place, (), t.lanes, {"bits": 8})
    F.call("noise", {"seed": 1}, writes={"out": u})
    u.rule(u.bits + u.varying_forms(F.public((form, plane), [0, Fraction(1, 2**32)]), form, plane)[0])
    F.tick(u)
    return x


def partly_hot(F, x, t):
    F.rule(t.bits.sum(t.lanes) - 1, on=part(*t.place, 5))
    return t.bits.sum(t.lanes) * 2**116


def varying_by(coefs):
    """coefs(F, chunk, plane) are those of a form that varies by chunk."""

    def state(F, x, t):
        chunk, form, plane = axes(chunk=4, form=1, digit=9)
        u = F.table("u", (chunk, t.place), (), t.lanes, {"bits": 8}, chunk, hashed=True)
        F.call("noise", {"seed": 1}, writes={"out": u})
        F.hash(u)
        return u.varying_forms(F.public(form, [1]) * coefs(F, chunk, plane), form, plane)[0]

    return state


def stated(F, *on):
    given = F.given(on, F.program.sum("i", F.program.const([2**60] * 36, i=36)))
    given.most = 2**60
    return given * 2**66


def one_share(F, x, t):
    own = Virtual("own", t.bits.at({F.card: (share := axes(share=2))}), (part(share, 1), *t.axes[1:]))
    return (own * F.public(t.axes[1:], np.arange(512) % 3)).sum(share, t.lanes)


def too_late(F, x, _):
    F.fetch(w := F.weights("more", {"y": (*axes(line=16, col=32), 3)}))
    F.wait(w)
    once = Once(F)
    once.within(x, 0, 1)
    once.within(w["y"], 0, 2**20)
    once.prove()
    once.member(w["y"], (0, 1))


def left_over(F, x, t):
    form, plane = axes(form=2, digit=4)
    F.fetch(w := F.weights("coefs", {"x": (form, plane, 1)}))
    F.wait(w)
    u = F.table("u", t.place, (), t.lanes, {"bits": 8})
    F.call("noise", {"seed": 1}, writes={"out": u})
    F.rule(u.varying_forms(w["x"], form, plane)[0] - F.public((t.place, t.lanes), range(512)))
    F.tick(u, open=[w])
    return x


def two_sums(F, x, t):
    a = F.public(t.place + t.lanes, range(512))
    return x - a.sum(t.place) * 2 - (a * F.public(part(*t.place, 5), [1] * 16)).sum(t.place)


def part(axis, live, **more):
    return axis.sized(roomy(axis, axis.size, live, **more))


def some(F, t):
    return F.local(F.stored("a", t.bits, t.axes, 1), part(*t.place, 5))


def unlike(F, t):
    (place,) = t.place
    return sum(F.local(F.stored(f"a{n}", t.bits, t.axes, 1), place.sized(roomy(f"m{n}", 16, n))) for n in (5, 3))


def late_reach(F, x, t):
    F.whole(a := F.stored("a", t.bits / 2, t.axes, 1), 8)
    F.call("noise", {"seed": 2}, writes={"out": a})
    F.tick(t)
    a.reach = 1
    return x


def through_a_list(out):
    """A list moves the view along the mask, so the class's program must mask the read again."""
    F, (two, four, lane), n = Function("listed", 1, rooms=True), axes(two=2, four=4, lane=32), roomy("m", 4, 3)
    p = F.program
    read = p.filled(p.const([1] * 16, x=4, four=n)).reshape(i=16).substitute("i", 0, v=(4, 1), four=(n, 1))
    given = F.given((two, four.sized(n)), p.sum("two four", read.take("v", p.const([0, 2], "list", two=2))))
    given.most = 1
    F.rule(given.sum(two, four.sized(n)) * weights(F, out, "w", lane, (), np.zeros(32))["x"])
    noise(F, "t", axes(place=16), lane)
    F.finish(out / "program", out / "setup")
    return next(x["in"][1:] for x in map(json.loads, open(out / "program.class")) if "ls" in str(x.get("in")))


def on_pages(out, past):
    """A mask stays on a chunk that the cards divide. The table must be 0 past it."""
    F, (c, row, lane) = Function("paged", 2, rooms=True, pages=((256, 8, 8),), group=64), axes(c=4, row=256, lane=32)
    t = F.table("t", (c, part(row, None, like=roomy("on", 1, 1))), (), lane, {"bits": 8}, c)
    q = random(1, 200, (4, 256))
    out.mkdir()
    t.pack({"bits": np.tile((q * [[1], [1], [1], [past]])[..., None], (2, 1, 1, 32))}).tofile(out / "t")
    F.call("fetch", {"file": "t"}, writes={"out": t})
    t.rule(t.bits - F.public((part(c, 3), row), q))
    F.tick(t)
    return proved(F, out, "--words", out / "program.words")


one, eight, to = axes(one=1, eight=8, to=8)
off = part(axes(place=16), None, like=roomy("unit", 1, 0))
refuses("along owner", on_second_card)
refuses("tie its own axes", swapped)
refuses("count one card", listed)
refuses("two sizes", lambda F, x, t: F.public(axes(row=1), [1]) + x)
refuses("two sizes", lambda F, x, t: x.at({axes(row=1): axes(first=1)}))
refuses("two sizes", lambda F, x, t: x.sum(axes(row=1)))
refuses("on other cards", on_other_cards, sides=2)
refuses("had closed", left_over, large=16)
refuses("mask of another", two_sums, large=1024, rooms=True)


def turned(F, x, _):
    a, b, two = axes(a=4, b=4, two=2)
    on_a, on_b = (y.sized(n) for n in [roomy("m", 4, 3)] for y in (a, b))
    masked = F.terms.evaluate(F.public((a, on_b), [1] * 16) * 2, (a, on_b))
    given = F.given((on_a, b), F.program.copy(F.buffer("g", "field", (on_a, b)), masked))
    given.most = 2
    return (F.map(two, (a, b), [0, 12]) * given).sum(a, b, two) * x


for why, state in {
    "lose its mask": lambda F, x, t: F.local(F.stored("a", t.bits, t.axes, 1), off).sum(off),
    "mask on far": on_live_places,
    "single entry": lambda F, x, t: (x * F.public(part(one, 0), [1])).sum(one),
    "pass over the mask": lambda F, x, t: (F.map(to, eight, range(8)) * x * F.public(part(eight, 5), [1] * 8)).sum(
        eight
    ),
    "on a single entry": lambda F, x, t: (x + F.public(dead := part(eight, 5), [1] * 8)).at({dead: 7}),
    "less of its copy": lambda F, x, t: copied(F, x, t, lambda on: F.public(part(*t.lanes, 5), [1] * 32)),
    "along the cards": one_share,
    "may wrap": partly_hot,
    "card has a mask": lambda F, x, t: part(F.card, 1),
    "came twice": lambda F, x, t: F.rule(t.bits - 1, on=part(*t.place, 5)) or t.bits - 1,
    "elsewhere in its buffer": lambda F, x, t: F.given(
        (to.sized((on := part(eight, 5)).size), on), F.terms.evaluate(F.public((to, on), [1] * 64) * 2, (to, on))
    ),
    "its array lacks": lambda F, x, t: Virtual("a", t.bits, (F.card, off, *t.lanes), F.buffer("a", "int", t.axes)),
    "on all of it": lambda F, x, t: eight.sized(roomy("m", 16, 6) // 2),
    "no loop meets": lambda F, x, t: (
        t.bits * Virtual("a", F.map(part(*t.place, 3), one, [0] * 16).sum(one) + F.public(t.place, [1] * 16), t.place)
    ).sum(t.place),
    "along its lanes": lambda F, x, t: noise(F, "u", t.place, part(*t.lanes, 5)).bits,
    "on place would be": lambda F, x, t: t.bits.at({part(*t.place, 5): axes(other=16)}),
    "no term has": lambda F, x, t: F.public(part(*t.place, 3), [1] * 16) * 0 + t.bits - 1 + t.bits * t.bits,
    "is no number": lambda F, x, t: x * part(eight, 5).size,
    "can't divide": lambda F, x, t: x / F.told("m", eight, [1] * 8, 1),
    "isn't 0 past its mask": turned,
    "on place would be lost": lambda F, x, t: t.bits.sum(part(*t.place, 5)),
    "on far would be lost": lambda F, x, t: copied(
        F, x, t, lambda on: Virtual("a", x.sum(x.axes[1:]), (F.card, part(on, 40), *t.lanes))
    ),
    "eight isn't among": lambda F, x, t: F.local(F.stored("a", t.bits, t.axes, 1), part(eight, 5)),
    "differ in their masks": lambda F, x, t: ((some(F, t) - 3) * F.public(t.place, [1] * 16)).sum(t.place),
    "place must name": lambda F, x, t: Virtual("a", (some(F, t) - 3) * F.public(t.place, [1] * 16), t.axes),
    "eight must name": lambda F, x, t: F.terms.evaluate(F.public(part(eight, 5), [1] * 8) + 1, (eight,)),
    "other must name": lambda F, x, t: (some(F, t).at({part(*t.place, 5): (b := axes(other=16))}) + x).sum(b),
    "on eight would be lost": lambda F, x, t: F.terms.evaluate(F.public(eight, [1] * 8) * 2, (part(eight, 5),)),
    "mask on a single": lambda F, x, t: F.map((), part(eight, 5), 0).sum(part(eight, 5)) * x,
    "with a room is": lambda F, x, t: x * 2 ** part(eight, 5).size,
    "room is no": lambda F, x, t: x * F.public(eight, np.arange(8) * part(eight, 5).size),
    "differs from its place": lambda F, x, t: F.table("u", (eight, t.place), (), t.lanes, {"a": 1}, part(eight, 5)),
    "would end at a mask": lambda F, x, t: ((F.local(x, part(j := x.axes[3], 5)) - 3) * x).sum(j),
    "place must name the": lambda F, x, t: Virtual("v", unlike(F, t) + 3, t.axes),
    "mask of a term": lambda F, x, t: ((unlike(F, t) + 3) * t.bits).sum(t.place),
    "must be exact": lambda F, x, t: F.program.const([part(eight, 5).size] * 8) and x,
    "on chunk would be lost": varying_by(
        lambda F, chunk, plane: F.public(plane, [1] * 9) + F.public(part(chunk, 2), [1] * 4)
    ),
}.items():
    refuses(why, state, rooms=True)
refuses(
    "lose its mask",
    lambda F, x, t: (x * F.public(part(j := x.axes[1], 1), [1, 1])).sum(j),
    rooms=True,
    tiled=True,
    weight_running=2**16,
)
refuses("may wrap", lambda F, x, t: t.bits[:4] - t.bits[4:] / 2)
refuses("may wrap", lambda F, x, t: x * F.public(x.axes[1], [1, Fraction(1, 2)]) - x.at({x.axes[1]: 0}))
refuses("may wrap", lambda F, x, t: x * 2**128 - x.at({x.axes[1]: 0}))
refuses("may wrap", lambda F, x, t: (t.bits * 2**115).sum(t.axes[1:]) - 1)
refuses("may wrap", lambda F, x, t: x * (PRIME - 5) - x.at({x.axes[1]: 0}))
refuses("may wrap", varying)
refuses("may wrap", varying_by(stated))
refuses("has a fraction", lambda F, x, t: t.never(t.bits / 2, t.bits))
refuses("has a fraction", lambda F, x, t: F.known(x / 2, 1) or x)
refuses("has a fraction", lambda F, x, t: F.known(x * (t.bits / 2), 1) or x)
refuses("has a fraction", lambda F, x, t: F.known(x * F.public((), [Fraction(1, 2)]), 1) or x)
refuses("has a fraction", lambda F, x, t: F.known((x + 1) / 2 * t.bits, 1) or x)
for name in "row'1", "which", "drawn_groups_64", "card", "digits":
    refuses("keeps the name", lambda F, x, t: axes(**{name: 2}) and x)
refuses("forms already", lambda F, x, t: [t.varying_forms(F.public(on, [0, 1]), *on) for on in [axes(a=1, b=2)] * 2])
refuses("isn't among", varying_by(lambda F, chunk, plane: F.public((eight, plane), [1] * 72)))
refuses("isn't among", lambda F, x, t: F.terms.evaluate(F.public((to, eight), [1] * 64), (to,)))
refuses("two sizes", lambda F, x, t: F.terms.evaluate(F.public(eight, [1] * 8), (axes(eight=1),)))
refuses(
    "axis of its coefficients",
    lambda F, x, t: varying_by(lambda F, *on: F.public(on, [1] * 36))(F, x, t) * F.public(axes(digit=9), range(9)),
)
refuses("keeps the name", lambda F, x, t: F.stored("nothing", x, x.axes, 1))
refuses("variables of the planner", lambda F, x, t: noise(F, "u", (to.prime(1), to), t.lanes).bits)
refuses("plain number", lambda F, x, t: (15 - t.bits)[:2])
refuses("power above 2", lambda F, x, t: t.bits * t.bits * t.bits)
refuses("stands alone", lambda F, x, t: t.form({~0: 1, ~1: 1}))
refuses("plane past", lambda F, x, t: t.form({9: 1}) - 1)
refuses("already used", lambda F, x, t: F.program.clear(F.program.const([1, 2])))
refuses("already used", lambda F, x, t: F.program.clear(F.given(to, F.program.field("a", i=8)).array))
refuses("may wrap", lambda F, x, t: x / F.public(x.axes[1], [1, PRIME + 1]))
refuses("must be exact", lambda F, x, t: x * F.public(x.axes[1], [1, 1.5]))
refuses("isn't laid out", lambda F, x, t: F.given((to, eight), F.program.field("a", eight=8, to=8)))
refuses("empty axis", lambda F, x, t: x * F.public(axes(none=0), []))
refuses("after the end", lambda F, x, t: F.rule(x) or F.finish() or x * 2)
refuses("one list of facts", lambda F, x, t: Once(F) and Once(F), once=True)
refuses("weren't proved", lambda F, x, t: Once(F) and x, once=True)
refuses("after the end", lambda F, x, t: t.rules.clear())
refuses("after the end", lambda F, x, t: F.tick(t) or t.exact_rules.append(t.bits))
refuses("after its test", late_reach)
refuses("no exact rules", lambda F, x, t: F.exact(x), once=True)
refuses("has a fraction", lambda F, x, t: x * F.told("m", eight, [Fraction(3, 2)] * 8, 2), rooms=True)
refuses("don't lie on", lambda F, x, t: x * F.public((x.axes[1], eight), np.ones((8, 2), int)))
refuses(
    "plane past",
    lambda F, x, t: (u := F.table("u", t.place, (), t.lanes, {"a": 1}, hashed=True)).bit(u.form({3: 1})) or F.hash(u),
)
refuses("keeps the name", lambda F, x, t: noise(F, "zeros", t.place, t.lanes).bits)
for width in 0, -32, True:
    refuses("power of two", None, running_width=width)
assert through_a_list(top / "listed")
refuses("a set already", lambda F, x, t: [*map(Once(F).member, [x, x], [(0, 1), (0, 2)])], once=True)
refuses("after the proof", too_late, once=True)
assert shares(top / "true", False) and one_card(top / "one")
assert not shares(top / "false", True), "false accept"
assert on_pages(top / "paged", 0)
assert not on_pages(top / "full", 1), "false accept"

lines = [*map(json.loads, open(program := top / "true/program"))]
assert "passed" in audit(program)
next(x for x in lines if x.get("rounds") == 16)["summands"][0]["in"][0]["c"] = 2**15  # the weight on w
program.write_text("".join(json.dumps(x) + "\n" for x in lines))
assert "only the weights depend on the card" in audit(program)
print("ok")
