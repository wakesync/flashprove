# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The settings of functions.ints and the widths that its rules derive, as the kernel's side reads them. See FUNCTION.md."""

import json
import re
from functools import cache

from functions.ends.rules import LINES, VOCABULARY
from functions.ints.rules import Llama
from functions.ints.settings import bits_for, finer_v, logit_bits, weight_bits


class Seen(Llama):
    def schedule(self, layers):
        self.fields, self.exps, table = {}, {}, self.F.table

        def noted(name, place, slots, lanes, fields, *more, **options):
            self.fields[name] = fields
            return table(name, place, slots, lanes, fields, *more, **options)

        self.F.table = noted
        super().schedule(layers)

    def place_exp(self, curve, bound):
        found = super().place_exp(curve, bound)
        self.exps[self.name] = bound, found[1]
        return found


def text(x):
    return (
        " ".join([str(len(x)), *map(text, x)])
        if isinstance(x, list)
        else " ".join(map(text, x)) if isinstance(x, tuple) else str(int(x) if x is True or x is False else x)
    )


def form(f):
    plane = lambda name: re.sub(r"(above|below)0", r"\1", re.sub(r"^(low|gate)s?", r"\1 ", name))
    return f.get("one", 0), [
        (plane(name), c) for name, c in f.items() if name != "one" and (c or not name.startswith("over"))
    ]


def cells_of(e, direct):
    n, (coarse, fine) = len(e["lengths"]), e["forms"]
    low = lambda f: [f.get(f"gap{i}", 0) for i in range(e["cell"] - 6, e["cell"] + e["pins"])]
    code = lambda f: [f.get(f"code{i}", 0) for i in range(n)]
    units = [(y, pinned + i) for y, pinned, width in e["cells"] for i in range(width)]
    return (
        e["cell"],
        e["pins"],
        units,
        e["lengths"],
        e["rule"],
        [(g.get("one", 0), low(g)) for g in e["gates"]],
        code(coarse),
        fine["one"],
        low(fine),
        [*code(fine), fine["top0"], *(fine[f"gates{i}"] for i in range(len(e["gates"])))],
        direct,
    )


def soft(l, at, seen, direct):
    """KL/Soft. direct: the mark isn't stored."""
    e, o, (bound, ceiling), heads, scores = (
        l["exp"],
        l["o"],
        seen.exps[at],
        seen.fields[f"{at}/heads"],
        seen.fields[f"{at}/scores"],
    )
    tail = o.get("bits", 16) % 16, o.get("down", 0)
    if "cells" not in e:
        curve = e["low"], e["offset"], list(map(form, e["gates"])), *map(form, e["forms"])
        return (
            curve,
            o["shift"],
            bound,
            ceiling,
            heads["top"],
            scores["over"],
            bits_for(2 * bound >> e["low"] | 1),
            heads["m"],
            heads["rest"],
            *(("more", "none", *tail) if any(tail) else ()),
        )
    return (
        (0,) * 7,
        o["shift"],
        bound,
        ceiling,
        heads["top"],
        scores["gap"],
        0,
        heads["m"],
        heads["rest"],
        "more",
        "some",
        cells_of(e, direct),
        *tail,
    )


def joined(join):
    if not join:
        return 0, 0, []
    return join["live"], join["finer"], join.get("weights", [1 << e for e in range(join["live"], -1, -1)])


def lines(s, seen):
    def norm(at, name, n):
        table = seen.fields[f"{at}/stream/rest" if name == "outer" else f"{at}/inner"]
        scale = seen.fields[f"{at}/{name}/scale"]
        return (
            n["eps"],
            n["target"],
            n.get("gain", 0),
            n["shift"],
            n["top"],
            table["excess"] - 1,
            scale["rest"],
            scale["m"],
            scale.get("over", 0),
            *lean(less(n), 24 - n.get("carry", 24), n.get("unsigned", 0)),
        )

    def half(at, name, h):
        groups = [
            (
                g["gate"],
                g["cut"],
                *g["line"][:2],
                g["lag"],
                g["slope"],
                g["lift"],
                *lean(g["line"][2:], g.get("spread", [])),
            )
            for g in h["groups"]
        ]
        return (
            seen.fields[f"{at}/{name}neurons"]["left"],
            list(map(tuple, h["stages"])),
            h["shift"],
            groups,
            h["weight"],
            h.get("loud", 1),
        )

    less, lean = lambda n: 3 - n.get("extra", 3), lambda *x: ("lean", *x) if any(x) else ()
    more = lambda x, key: ("more", x[key]) if key in x else ()
    curve = lambda c: (c["low"], c["offset"], list(map(form, c["gates"])), *map(form, c["forms"]))
    yield s.get("code", "TWO").lower(), s["sum"], s["logit"], s["unit"], weight_bits("embedding", s, {}), norm(
        "start", "outer", s["start"]
    )
    yield from (x.ravel().tolist() for x in (seen.rotary if seen.most_keys else (seen.cos, seen.sin)))
    yield len(s["layers"])
    for i, l in enumerate(s["layers"]):
        at, router = f"layer{i}", l["router"]
        share = seen.fields.get(f"{at}/share")
        yield l["rotary"], *((l[x]["scale"], l[x]["shift"], l[x].get("reach", [])) for x in "qk"), l["q"].get(
            "boost", 1
        )
        yield l["v"]["shift"] + finer_v(l), l["v"]["bits"], l["v"]["top"], seen.fields[f"{at}/keys"][
            "excess"
        ] - 1, *more(l["v"], "finer")
        yield soft(l, at, seen, logit_bits(s) <= 32)
        yield l["o"]["scale"], l["o"]["weight"], l["keep"], weight_bits("o", s, l), norm(at, "inner", l["inner"]), norm(
            at, "outer", l["outer"]
        ), l["inner"].get("code", "THREE").lower()
        yield half(at, "", l["halves"][0]), weight_bits("down", s, l), *more(l["halves"][0], "sum"), *lean(
            *(l["halves"][0].get(key, 0) for key in ("gate_sum", "column"))
        )
        yield (
            (
                "some",
                curve(router["sigmoid"]),
                router["bits"],
                weight_bits("router", s, l),
                half(at, "routed_", l["halves"][1]),
                weight_bits("routed_down", s, l),
                *more(l["halves"][1], "sum"),
                *lean(*(l["halves"][1].get(key, 0) for key in ("gate_sum", "column"))),
                share["over"],
                share["under"],
                seen.fields[f"{at}/choice"]["gap"],
                *("more", less(l["inner"])) * bool(less(l["inner"])),
            )
            if router
            else "none"
        )
        if last := lean(less(s["layers"][i - 1]["outer"] if i else s["start"]), l["o"].get("column", 0)):
            yield last
    words = {"vocabulary": VOCABULARY, "lines": LINES} | s.get("words", {})
    sized = *(s["shape"][key] for key in ("width", "queries", "key_heads", "experts")), words["vocabulary"], words["lines"]
    yield "sized", *sized, words.get("used", words["vocabulary"])
    if "chunk" in s:  # The 1 is added to a position before its chunk names its warmth.
        joins = [joined(l.get("join")) for l in s["layers"]]
        keys = next((l["join"].get("keys") for l in s["layers"] if "join" in l), None) or s["chunk"]
        yield "longer", s["chunk"], keys, s["warmth"][0].bit_length() - 1, 1, s["warmth"], joins


def lineup(settings, cards, positions, turns=0):
    """With turns it is the same at all lengths."""
    seen = Seen(settings, cards, *((cards, 32) if turns else (1, positions)), turns=turns, plan=False)
    return "ten\n" + "".join(text(x) + "\n" for x in lines(settings, seen))


@cache
def constants(line, turns):
    """The file that a spec names: the settings' line of JSON, and the line-up, if it serves all lengths."""
    return f"{line}\n{lineup(json.loads(line), 1, 32, turns) if turns else ''}".encode()
