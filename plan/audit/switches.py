# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The audit of committed bits that switch tables and weights off (spec/MIXED.md, section 2). A yes tests only the setting that a model has."""

from collections import defaultdict
from functools import cache
from math import inf, prod
from operator import mul
from types import SimpleNamespace

import numpy as np

from plan.audit.common import PRIME, Mark, need
from plan.audit.tenants import SharedAudit
from plan.rationals import rational

WHOLE = Mark("whole", "", 0)  # on the weights that read four limbs as a whole number
LIMBS = [pow(2, 64 * i - 133, PRIME) for i in range(4)]


def spot(view):
    return view["b"], view.get("o", 0)


def one_to_one(dims, out, *views):
    """Whether each entry has a place of its own, and its own choice of the views' entries."""
    at = [sum(s * i for s, i in zip(v["s"], np.indices(dims).reshape(len(dims), -1))) for v in (out, *views)]
    return len(np.unique(at[0])) == np.unique(at[1:], axis=1).shape[1] == prod(dims)


class SwitchAudit(SharedAudit):
    def __init__(self, *args):
        self.files, self.rows, self.values_at = (
            {},
            {},
            {},
        )  # by buffer; the lines that weigh a file's rows; a set's point -> its values' limbs
        self.claimed, self.sets_of = defaultdict(list), defaultdict(set)  # by file
        self.fold_of, self.by_coef, self.vacancies = {}, {}, []
        super().__init__(*args)

    def reads_all(self, view, n):
        """Whether each card reads its share of a file."""
        each, size = (self.buffers[view["b"]].get(key) for key in ("each", "n"))
        return (
            view["b"] in self.files
            and "o" not in view
            and (n == size if each else n * self.cards == size and view.get("c", size) == n)
        )

    def on_call(self, line):
        super().on_call(line)
        if line["name"] in ("fetch", "unpack"):
            self.files[line["bufs"]["out"]] = line["args"]["file"]

    def on_const(self, line):
        super().on_const(line)
        if [*map(int, line["data"][:5])] == LIMBS:
            self.write({WHOLE}, {"b": line["out"]}, n=4)

    def on_products(self, line):
        super().on_products(line)
        if line["tag"] == "sets" and self.reads_all(line["in"], line["n"] * line["run"]):
            self.sets_of[self.files[line["in"]["b"]]].add(spot(line["x"]))

    def on_limbsums(self, line):
        if line.get("down") and self.reads_all(line["in"], line["rows"] * line["len"]):
            self.rows[line["out"]["b"]] = self.rows[line["w"]["b"]] = line

    def on_sumcheck(self, line):
        super().on_sumcheck(line)
        if (operands := line["summands"][0]["in"])[-1]["b"].startswith("vacant."):
            (*_, coins, folds, vacant), n = operands, self.buffers[operands[-2]["b"]]["n"]
            need(
                len(line["summands"]) == 1
                and prod(d["n"] for d in line["summands"][0]["dims"]) == max(n, 2)
                and len(operands) == 3 + (n < 2)
                and "o" not in folds | vacant,
                "some vacancies are left out",
            )
            own = self.by_coef[line["coef"]["b"]] = [
                SimpleNamespace(r=line["r"], mark=Mark("vacancy", (folds["b"], i), self.time), signs=[])
                for i in range(n)
            ]
            for i, x in enumerate(own):
                sums, x.b, x.limb = (
                    y["b"] if k < 1 else spot(y) for k, y in enumerate(self.fold_of[folds["b"], i]["in"])
                )
                need(sums in self.rows, "a part of a tensor may be in use")
                x.file, x.a = self.files[self.rows[sums]["in"]["b"]], self.rows[sums]["w"]
                views = [
                    {"b": b, "o": o, "s": [k == j for j in range(4)]}
                    for k, (b, o) in enumerate((spot(x.a), x.b, x.limb, spot(coins)))
                ]
                need(
                    self.apart(views, [self.rows[sums]["rows"], self.rows[sums]["len"], 4, n], True),
                    "entries of a vacant tensor share a weight",
                )
            self.vacancies += own

    def on_sum(self, line):
        super().on_sum(line)
        if line["op"] != "sum" or not (views := line["in"]):
            return
        out, dims = line["out"], line["dims"]
        if out["b"].startswith("folds."):
            self.fold_of[spot(out)] = line
        if line["who"] == "p":
            return
        if any(self.small.get(x["b"]) == LIMBS and (dims, x, out["s"] != [0]) != ([4], {"b": x["b"], "s": [1]}, True) for x in views):
            [marks.discard(WHOLE) for marks in self.marks[out["b"]].values()]
        if line["tag"] == "sets" and dims[::2] == [2, 4] and [x["s"] for x in views] == [[5, 0, 1], [0, 4, 1]]:
            self.values_at |= {(views[0]["b"], views[0]["o"] + i): self.small.get(views[1]["b"]) for i in (-1, 4)}
        if own := self.by_coef.get(views[0]["b"]):
            x, [eq] = own[views[1].get("o", 0)], self.makers[views[1]["b"]]
            need(eq.get("r") == x.r if own[1:] else eq.get("data") == [1], "a vacancy ends at another point")
            if "o" in views[0]:
                x.signs.append((spot(out), line["scale"], len(views)))
            elif [*map(spot, views[2:])] == [x.b] and dims == [self.rows[x.a["b"]]["len"]] and one_to_one(dims, out, views[2]):
                self.fold_of[out["b"]] = x
        if (
            (x := self.fold_of.get(views[0]["b"]))
            and [*map(spot, views[1:])] == [x.limb]
            and prod(dims) == 4 * self.buffers[views[0]["b"]]["n"]
            and [n * s for n, s in zip(dims, views[1]["s"]) if s] == [4]
            and one_to_one(dims, out, *views)
        ):
            self.write({x.mark}, out, dims)
        for x in (
            x
            for x in views[2:3]
            if x["b"] in self.rows and line["tag"].endswith("weights") and out["b"].startswith("weights.")
        ):
            self.write({mark := Mark("rows", x["b"], self.time)}, out, dims)
            self.claimed[self.files[self.rows[x["b"]]["in"]["b"]]].append(
                (x["b"], self.read(views[0]), (out.get("o", 0), *dims, *out["s"]), mark)
            )

    def place(self, rows, mark):
        """The file on which a claim with these row weights ends, and where it lies."""
        need(rows in self.rows, "a claim leaves out rows")
        claims = self.claimed[file := self.files[self.rows[rows]["in"]["b"]]]
        places = {
            (file, *(name.removeprefix("master/") for kind, name in self.reach[end] if kind == "weights"), at)
            for *_, at, end in claims
        }
        need(
            any(name == rows and mark in marks for name, marks, *_ in claims) and [*map(len, places)] == [3],
            f"a claim doesn't end on {file}",
        )
        return places.pop()

    def conclude(self):
        super().conclude()
        self.bits = {self.place(rows, WHOLE) for rows in {*self.spent["on bits"]}}
        self.side_names = {(file, x.label) for file, *_ in self.bits for x in self.tenants.values()}
        need(len(self.bits) == bool(self.tenants), "tenants have no bits, or several")
        self.vacant = set()
        for x in self.vacancies:
            need(x.signs, "a vacancy has no bit")
            ((rows, bit), sign, n), *constant = x.signs
            need(
                n == 2
                and sign in (1, -1)
                and [(out[:4], scale, n) for (out, _), scale, n in constant] == [("phi.", -1, 2)] * (sign < 0),
                "a vacancy's factor is neither s nor 1 - s",
            )
            file, *_ = place = self.place(rows, WHOLE)
            sets, own = [self.values_at.get(point) for point in self.sets_of[file]], [
                self.claimed[name] for name in (file, x.file)
            ]
            need(
                len(sets) == 2
                and all(x and all(sum(map(mul, y, LIMBS)) % PRIME < 2 for y in zip(*[iter(x)] * 4)) for x in sets),
                f"{file} may hold other numbers than bits",
            )
            need(
                all(
                    any(all(m.kind not in ("whole", "vacancy") for m in marks) for _, marks, *_ in claims)
                    for claims in own
                ),
                "a set's claim is missing",
            )
            self.place(x.a["b"], x.mark)
            self.bits.add(place)
            self.side_names.add((file, f"{bit}:{int(sign > 0)}"))
            self.vacant.add((x.file, file, bit, int(sign > 0)))

    def find_rules(self, F):
        """F.vacant names the weights that are 0 while a bit has a value, and F.idle gives a table's planes for the sum 0."""
        need(not self.once or self.vacant == getattr(F, "vacant", set()), "the vacancies aren't the function's")
        rules = defaultdict(set)  # by what a factor reads
        for a, leaf in (
            (a, leaf) for a, _ in F.joined * bool(self.tenants) for term in a.terms for leaf, _ in term.factors
        ):
            rules[frozenset(leaf.reads)].add(a)
        for t in (
            t for t in F.tables if self.tenants and getattr(t, "tenancy", None) and not t.name.endswith("/second")
        ):
            need(idles(F, t, min(self.bits)[0], rules), f"{t} may have no witness while it has no places")
        for t in (t.handle for t in F.tables + F.exact_copies if self.target(t)[1] in self.tenants):
            own = [*t.tenancy.idle * t.slots, *[0] * (t.R - t.slots * t.width)]
            need(self.tenants[t.planes.buffer.name].entry == own, f"{t.name} has another idle entry")
        return super().find_rules(F)


def idles(F, table, bits, rules):
    """Whether the idle entry meets a tenant's rules for all other weights. Words are 0 if all rules on them allow it."""

    @cache
    def value(a):
        if hasattr(a, "definition"):
            return value(a.definition)
        if hasattr(a, "coefs"):
            return (
                None
                if (bits := planes(a.table)) is None
                else rational(a.c0) + sum(rational(c) * bits[i] for i, c in a.coefs.items())
            )
        if hasattr(a, "commitment"):
            return 0 if a.name in vacant else None
        if [leaf for term in a.terms for leaf, _ in term.factors] == [a]:
            return None
        terms = [(term, [value(leaf) for leaf, _ in term.factors]) for term in a.terms]
        terms = [(term, numbers) for term, numbers in terms if 0 not in numbers]
        if not any(None in numbers or {*term.variables} - {*a.axes} for term, numbers in terms):
            return sum(rational(term.coef) * prod(numbers) for term, numbers in terms)

    @cache
    def planes(t):
        if t in zeros:
            return [0] * t.width
        if getattr(t, "tenancy", ())[:2] == table.tenancy[:2]:
            return t.tenancy.idle
        if len(sites := getattr(t, "sites", ())) == 1 and not t.hashed and value(sites[0].S) == 0:
            return F.idle(t)

    vacant = {name for name, *switch in F.vacant if switch == [bits, *table.tenancy[:2]]}
    zeros = {
        t for site in table.sites for t in site.S.reads if hasattr(t, "fields") and t.hashed and not hasattr(t, "sites")
    }
    while failed := {t for t in zeros for a in rules[frozenset([t])] if value(a) != 0}:
        zeros -= failed
        value.cache_clear(), planes.cache_clear()
    return all(value(a) == 0 for a in table.exact_rules) and all(
        abs(inf if (x := value(site.psi)) is None else 2 * x) <= 1 for site in table.sites
    )
