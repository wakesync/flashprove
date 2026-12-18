# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Closed forms for the closing's long weights (spec/MACHINE.md, section 17).

A box covers a run of entries, cut into axes with the slowest first. Each of its factors is read at an affine index.
"""

from collections import namedtuple
from itertools import product
from math import prod

from plan.program import PRIME, ceil_div, log2

Factor = namedtuple("Factor", "kind of o c s")  # of a buffer ("view"), of an eq line ("eq"), or an exponent ("pow")
Box = namedtuple("Box", "o axes factors scale points")
LONG, LONGEST = 512, 2**16


class Unfit(Exception):
    pass


def need(x):
    if not x:
        raise Unfit


def twos(n):
    return (n & -n).bit_length() - 1 if n else 64


def split(box, k, inner):
    need(box.axes[k] % inner == 0)
    return box._replace(
        axes=(*box.axes[:k], box.axes[k] // inner, inner, *box.axes[k + 1 :]),
        factors=[f._replace(s=(*f.s[:k], f.s[k] * inner, *f.s[k:])) for f in box.factors],
    )


def merged(box):
    for k in reversed(range(1, len(box.axes))):
        if all(f.s[k - 1] == f.s[k] * box.axes[k] for f in box.factors):
            box = box._replace(
                axes=(*box.axes[: k - 1], box.axes[k - 1] * box.axes[k], *box.axes[k + 1 :]),
                factors=[f._replace(s=f.s[: k - 1] + f.s[k:]) for f in box.factors],
            )
    return box


def cut(box, start, n):
    inner = prod(box.axes[1:])
    need(start % inner == n % inner == 0)
    return box._replace(
        o=box.o + start,
        axes=(n // inner, *box.axes[1:]),
        factors=[f._replace(o=f.o + start // inner * f.s[0]) for f in box.factors],
    )


def parted(box, at):
    """In pieces that can be cut at this entry."""
    inner, size = prod(box.axes[1:]), prod(box.axes)
    if not 0 < at - box.o < size or (at - box.o) % inner == 0:
        return [box]
    start = (at - box.o) // inner * inner
    return [
        y
        for run in ((0, start), (start, inner), (start + inner, size - start - inner))
        if run[1]
        for y in parted(tidy(cut(box, *run)), at)
    ]


def refined(box, sizes):
    """With an axis ending at each of these numbers of entries."""
    for size in sizes:
        k = max(k for k in range(len(box.axes)) if prod(box.axes[k:]) >= size)
        if prod(box.axes[k + 1 :]) < size < prod(box.axes[k:]):
            need(size % prod(box.axes[k + 1 :]) == 0)
            box = split(box, k, size // prod(box.axes[k + 1 :]))
    return box


def ends(axes):
    return [prod(axes[k:]) for k in range(len(axes))]


def times(box, k, term, cards):
    """Puts one term of a buffer for the factor that reads it."""
    view = box.factors[k]
    had = [d for d, s in enumerate(view.s) if s] or [len(box.axes)]
    if (
        any(view.s)
        and (view.o, view.c, [(box.axes[d], view.s[d]) for d in had])
        == (term.o, 0, [*zip(term.axes, ends((*term.axes[1:], 1)))])
        and not term.points
    ):
        own = [
            f._replace(s=tuple(dict(zip(had, f.s)).get(d, 0) for d in range(len(box.axes)))) for f in term.factors
        ]  # Its axes may lie apart.
        return box._replace(factors=[*box.factors[:k], *box.factors[k + 1 :], *own], scale=box.scale * term.scale)
    n, below = prod(box.axes[had[0] : had[-1] + 1]), prod(box.axes[had[-1] + 1 :])
    need(all(view.s[d] * below == prod(box.axes[d + 1 :]) for d in range(had[0], had[-1] + 1) if d < len(box.axes)))
    low, high = max(view.o, term.o), min(view.o + n, term.o + prod(term.axes))
    if view.c:
        need(
            len(term.axes) == 1
            and term.o <= view.o <= term.o + term.axes[0] - n - view.c * (cards - 1)
            and all(f.kind != "eq" for f in term.factors)
        )
        term = term._replace(factors=[f._replace(c=f.c + view.c * f.s[0]) for f in term.factors])
    if low >= high:
        return None
    if high - low < n:
        need(had[0] == 0)
        box = cut(box, (low - view.o) * below, (high - low) * below)
    term = cut(term, low - term.o, high - low)
    box = refined(box, [size * below for size in ends(term.axes)])
    term = refined(term, [size // below for size in ends(box.axes) if below < size <= below * (high - low)])
    by_end = lambda f: dict(
        zip(
            (size * below for size, m in zip(ends(term.axes), term.axes) if m > 1),
            (s for s, m in zip(f.s, term.axes) if m > 1),
        )
    )
    own = [
        f._replace(s=tuple(by_end(f).get(size, 0) * (m > 1) for size, m in zip(ends(box.axes), box.axes)))
        for f in term.factors
    ]
    need(not (box.points and term.points))
    return Box(
        box.o,
        box.axes,
        [*box.factors[:k], *box.factors[k + 1 :], *own],
        box.scale * term.scale,
        box.points or term.points,
    )


class Closer:
    def __init__(self, lines, cards, chosen, longest):
        self.buffers, self.longest = {x["name"]: x for x in lines if x["op"] == "buf"}, longest
        self.cards, self.chosen, self.boxes, self.dealt, self.out, self.made = cards, chosen, {}, {}, [], {}
        for x in lines:
            self.at = out = x.get("out", {}).get("b") if isinstance(x.get("out"), dict) else x.get("out")
            if out in chosen:
                self.write(x, out)
            if x["op"] == "sumcheck":
                x = x | {"summands": [s | {"in": [self.operand(v, s["dims"]) for v in s["in"]]} for s in x["summands"]]}
            if out not in chosen or chosen[out]:
                self.out.append(x)

    def write(self, x, out):
        op, o, c = x["op"], *((x["out"].get(key, 0) for key in "oc") if x["op"] != "zero" else (0, 0))
        need(op == "zero" or self.dealt.setdefault(out, c) == c)
        if op == "eq":
            new = [Box(o, (x["n"],), [Factor("eq", x, 0, 0, (1,))], 1, None)]
        elif op == "powers":
            ways = self.cards if x.get("woven") else 1
            new = [
                Box(
                    o,
                    (x["len"],),
                    [Factor("pow", None, 0, int(ways > 1), (ways,))],
                    1,
                    {key: x[key] for key in ("t", "w", "x", "pos", "n") if key in x},
                )
            ]
        else:
            new = [Box(0, (self.buffers[out]["n"],), [], 0, None)] if op == "zero" else self.runs(x)
        old = self.boxes.get(out, [])
        for box in () if x.get("add") else new:
            apart = [y.o >= box.o + prod(box.axes) or box.o >= y.o + prod(y.axes) for y in old]
            need(all(far or box.o <= y.o <= box.o + prod(box.axes) - prod(y.axes) for y, far in zip(old, apart)))
            old = [y for y, far in zip(old, apart) if far]
        self.boxes[out] = old + [y for box in new if box.scale for y in self.expand(box)]

    def runs(self, x):
        """The line as boxes, one for each index of the dims that break its output's run."""
        views, strides, run, step = x["in"] if x["op"] == "sum" else [x["in"]], x["out"]["s"], [], 1
        need(all("l" not in v for v in (x["out"], *views)))
        need(
            self.buffers[x["out"]["b"]]["each"]
            or x["out"].get("c")
            or not any(v.get("c") or self.buffers[v["b"]]["each"] for v in views)
        )
        while found := [d for d, s in enumerate(strides) if s == step and d not in run]:
            run, step = [found[0], *run], step * x["dims"][found[0]]
        rest = [d for d in range(len(strides)) if d not in run]
        need(prod(x["dims"][d] for d in rest) <= 256)
        for index in product(*(range(x["dims"][d]) for d in rest)):
            start = lambda v: v.get("o", 0) + sum(i * v["s"][d] for d, i in zip(rest, index))
            factors = [Factor("view", v["b"], start(v), v.get("c", 0), (0, *(v["s"][d] for d in run))) for v in views]
            yield Box(start(x["out"]), (1, *(x["dims"][d] for d in run)), factors, int(x.get("scale", 1)), None)

    runs = lambda self, x, runs=runs: [*runs(self, x)]

    def expand(self, box):
        box = tidy(box)
        for k, f in enumerate(box.factors):
            if f.kind == "view" and f.of in self.chosen:
                if c := self.dealt.get(f.of):
                    need(f.c == c)
                    box.factors[k] = f._replace(c=0)
                end = f.o + 1 + sum((n - 1) * s for n, s in zip(box.axes, f.s))
                terms = (z for x in self.boxes[f.of] for y in parted(x, f.o) for z in parted(y, end))
                return [y for term in terms if (new := times(box, k, term, self.cards)) for y in self.expand(new)]
        return [box]

    def operand(self, view, dims):
        if view["secret"] or view["b"] not in self.chosen:
            return view
        self.at, has = view["b"], [d for d, s in enumerate(view["s"]) if s]
        need(view["pow"] == 1)
        sizes = tuple(dims[d]["n"] for d in has)
        boxes = self.expand(
            Box(
                0,
                sizes,
                [Factor("view", view["b"], view.get("o", 0), view.get("c", 0), tuple(view["s"][d] for d in has))],
                1,
                None,
            )
        )
        return {
            "has": has,
            "each": bool(view.get("c") or self.buffers[view["b"]]["each"]),
            "terms": [y for box in boxes for y in self.terms(box, twos(sizes[-1]))],
        }

    def terms(self, box, most):
        """One, or else those of each index of a short first axis."""
        try:
            return [self.term(box, most)]
        except Unfit:
            need(len(box.axes) > 1 and box.axes[0] <= 256)
            n = prod(box.axes[1:])
            return [y for i in range(box.axes[0]) for y in self.terms(tidy(cut(box, i * n, n)), most)]

    def helper(self, n, each, line):
        if (key := repr([line, kind := self.buffers[self.at]["kind"]])) not in self.made:
            name = self.made[key] = f"t{len(self.made)}"
            self.buffers[name] = {"op": "buf", "name": name, "kind": kind, "n": n, "each": each}
            self.out += [
                self.buffers[name],
                line | {"who": "v", "out": line["out"] | {"b": name} if "out" in line else name},
            ]
        return self.made[key]

    def term(self, box, most):
        low, taken, most = [], [0] * len(box.factors), min(most, twos(box.o))
        while box.axes:
            on = [k for k, f in enumerate(box.factors) if f.s[-1]]
            f, bits = on and box.factors[on[0]], min(most, twos(box.axes[-1]))
            if f and f.kind == "eq":
                bits = (
                    min(bits, *(twos(s) - taken[on[0]] for s in (f.o, *f.s[:-1])))
                    if f.s[-1] == 1 << taken[on[0]]
                    else 0
                )
            if len(on) > 1 or f and f.kind == "view" or bits <= 0 and box.axes[-1] > 1:
                break
            box, most = split(box, len(box.axes) - 1, 1 << bits), most - bits
            part = (
                {"pow": f.s[-1]}
                if f and f.kind == "pow"
                else {"eq": f.of["r"] | {"o": f.of["r"].get("o", 0) + taken[on[0]]}} if f else {}
            )
            low += [{"bits": bits} | part] * (bits > 0)
            taken = [n + bits * (k in on) for k, n in enumerate(taken)]
            drop = 1 + (box.axes[-2] == 1)
            box = box._replace(
                o=box.o >> bits, axes=box.axes[:-drop], factors=[g._replace(s=g.s[:-drop]) for g in box.factors]
            )
        factors = []
        for f, bits in zip(box.factors, taken):
            if f.kind == "eq" and log2(f.of["n"]) > bits:
                n, r = ceil_div(f.of["n"], 1 << bits), f.of["r"] | {"o": f.of["r"].get("o", 0) + bits}
                need(n <= self.longest)
                f = Factor(
                    "view",
                    self.helper(n, False, {"op": "eq", "out": {}, "n": n, "r": r}),
                    f.o >> bits,
                    0,
                    tuple(s >> bits for s in f.s),
                )
            factors += [f] * (f.kind != "eq")
        box = tidy(box._replace(axes=(1, *box.axes), factors=[f._replace(s=(0, *f.s)) for f in factors]))
        view = (
            lambda f, s, c=True: {"b": f.of}
            | ({"o": f.o} if f.o else {})
            | ({"c": f.c} if f.c and c else {})
            | ({"s": [*s]} if s else {})
        )
        if len(box.axes) > 1:
            need(prod(box.axes) <= self.longest and all(f.s[0] for f in box.factors if f.kind == "pow"))
            joined = [f for f in box.factors if f.kind == "view" and any(f.s)]
            each, steps = any(f.c or self.buffers[f.of]["each"] for f in joined), (*ends(box.axes)[1:], 1)
            name = self.helper(
                prod(box.axes),
                each,
                {
                    "op": "sum",
                    "dims": [*box.axes],
                    "out": {"s": [*steps]},
                    "in": [view(f, f.s) for f in joined],
                    "scale": 1,
                    "add": False,
                },
            )
            box = merged(
                box._replace(factors=[f for f in box.factors if f not in joined] + [Factor("view", name, 0, 0, steps)])
            )
        need(len(box.axes) == 1 and box.axes[0] <= self.longest)
        term = {"scale": [], "card": [], "low": low, "from": box.o, "n": box.axes[0], "run": []}
        for f in box.factors:
            if f.kind == "pow":
                term["points"] = box.points | {"shift": f.o}
                term["card"] += [{"pow": f.c}] * bool(f.c)
                term["run"] += [{"pow": f.s[0]}] * bool(f.s[0])
            elif f.s[0] or self.buffers[f.of]["each"]:
                term["run"].append(view(f, f.s))
            else:
                term["card" if f.c else "scale"].append(view(f, [f.c] * bool(f.c), False))
        if box.scale != 1:
            term["scale"].append({"b": self.helper(1, False, {"op": "const", "data": [str(box.scale % PRIME)]})})
        return term


def tidy(box):
    keep = [k for k, n in enumerate(box.axes) if n > 1] or [0]
    return merged(
        box._replace(
            axes=tuple(box.axes[k] for k in keep),
            factors=[f._replace(s=tuple(f.s[k] * (box.axes[k] > 1) for k in keep)) for f in box.factors],
        )
    )


def names(x):
    return (
        [y for v in (x.values() if isinstance(x, dict) else x) for y in names(v)]
        if isinstance(x, (dict, list))
        else [x]
    )


def closed_forms(lines, cards, toy):
    """chosen says of each buffer that becomes terms whether it is laid out too."""
    long = {
        x["name"]
        for x in lines
        if x["op"] == "buf" and x["kind"] == "field" and x["n"] * (cards if x["each"] else 1) >= LONG
    }
    long |= {x["out"]["b"] for x in lines if x["op"] == "eq" and x["n"] >= 16}
    uses = [
        (
            x,
            x["out"]["b"] if isinstance(x.get("out"), dict) else x.get("out"),
            long.intersection(names({**x, "data": 0})),
        )
        for x in lines
        if x["op"] != "buf"
    ]
    eqs = {out for x, out, _ in uses if x["op"] == "eq"} - {out for x, out, _ in uses if x["op"] != "eq"}
    chosen, longest = {out: False for x, out, _ in uses if out in long}, LONGEST
    while True:
        for x, out, named in reversed(uses):
            fine = {v["b"] for s in x.get("summands", ()) for v in s["in"]} - set(names({**x, "summands": 0}))
            if x["op"] in ("zero", "eq", "powers", "sum", "copy") and x["who"] == "v" and "prime" not in x:
                fine = named if out in chosen and x["op"] in ("sum", "copy") else {out}
            for b in named - fine & chosen.keys():
                chosen.update({b: True}) if b in eqs else chosen.pop(b)
        closer = Closer.__new__(Closer)
        try:
            closer.__init__(lines, cards, chosen, longest)
            break
        except Unfit:
            if toy or closer.buffers[closer.at]["n"] <= LONGEST:
                chosen.pop(closer.at)
            else:
                longest *= 2  # With few cards the runs are longer.
                assert longest <= 8 * LONGEST, f"the thin program's buffer {closer.at} has no closed form"
    used = set(names([{**x, "data": 0} for x in closer.out if x["op"] != "buf"]))
    return [x for x in closer.out if x["op"] != "buf" or x["name"] in used]
