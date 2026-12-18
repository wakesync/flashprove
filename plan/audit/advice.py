# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The audit of programs with advice (spec/PROTOCOL.md, section 9)."""

from math import inf, prod
from types import SimpleNamespace

from plan.audit.common import COINS, LATE_COINS, PRIME, Mark, need
from plan.audit.program import Audit


class AdviceAudit(Audit):
    """PROTOCOL.md, section 9. Spelled arrays count as public. This looks for the tests that make them so."""

    POWERS = [2**b for b in range(126)]
    FORMS = {tuple((i < 126) << i % width for i in range(128)): width for width in (8, 16, 32, 64)}
    FORMS[*POWERS, 0, 0, *(PRIME - x for x in POWERS[:-1]), POWERS[-1], 0, 0] = "range"

    def __init__(self, *args):
        self.pages, self.sections = [], {}  # the latter by their numbers, and by these when spelled
        self.spells, self.by_entry = (
            {},
            {},
        )  # spell lines by their outputs, and by the coefficient of the words that they have weighed
        self.kinds_of, self.range_terms = {}, []
        self.prime_of, self.on_forms = {}, []  # by an equation's phi; the marks of each term on one of FORMS
        super().__init__(*args)

    def on_const(self, line):
        super().on_const(line)
        if len(line["data"]) < 2**16 and {*line["data"]} <= {0, 1}:
            self.kinds_of[line["out"]] = line["data"]
        if len(line["data"]) in (128, 256) and (form := self.FORMS.get(tuple(int(x) % PRIME for x in line["data"]))):
            self.write({Mark("form", form, 0)}, {"b": line["out"]}, n=inf)

    def on_eq(self, line):
        if (
            line["op"] == "eq"
            and (r := line["r"])["b"] in self.coins
            and self.pages
            and (page := self.pages[-1]).prime == line.get("prime")
        ):
            need(self.spent.setdefault(("point", page.table), r["b"]) == r["b"], "the advice's test has two points")
            self.write(
                {Mark("coordinate", (r["b"], r.get("o", 0) + i), 0) for i in range((line["n"] - 1).bit_length())},
                line["out"],
                n=line["n"],
            )
            if page.S and line["who"] == "v":  # The verifier may cut this point in other ways.
                return
        super().on_eq(line)

    def on_advice(self, line):
        sections = {
            s["in"]: SimpleNamespace(mark=Mark("gathered", s["in"], 0), width=None, summed=False, weights=None)
            for s in line["sections"]
        }
        self.pages.append(
            SimpleNamespace(
                table=line["out"],
                sections=sections,
                prime=line["q"]["b"],
                S=None,
                checked=set(),
                point=set(),
                claims=[],
            )
        )
        self.sections |= sections

    def on_digitsum(self, line):
        self.pages[-1].sections[line["in"]["b"]].summed = (
            32 * line["A"] * line["chunks"] == self.buffers[line["in"]["b"]]["n"]
        )
        self.write({Mark("digit sums", self.pages[-1].table, 0)}, line["out"], n=inf)

    def on_gram(self, line):
        super().on_gram(line)
        for page in (page for page in self.pages if page.table == line["planes"]["b"]):
            page.claims += [
                self.read(claim["wa"], n=line["A"]) | self.read(claim["wl"], n=32) for claim in line["claims"]
            ]

    def on_send(self, line):
        if not self.pages or Mark("digit sums", (page := self.pages[-1]).table, 0) not in self.read(
            line["in"], n=line["n"]
        ):
            return super().on_send(line)
        need(
            line["n"] == 29 and not page.S and not self.buffers[line["in"]["b"]].get("each"),
            "the advice's test sends more than S",
        )
        page.S = Mark("samples", line["in"]["b"], self.time)
        self.marks[page.S.name] = {(0, inf): {page.S}}

    def on_check(self, line):
        if not self.pages or self.pages[-1].S not in (marks := self.read(line["in"], n=line["n"])):
            return super().on_check(line)
        self.pages[-1].checked = marks if "v" in line["who"] else set()

    def on_spell(self, line):
        if section := self.sections.get(name := line["in"]["b"]):
            self.sections[line["out"]["b"]], section.width = section, line["width"]
        elif point := {m for m in self.read(line["in"], n=line["n"]) if m.kind == "coordinate"}:
            self.pages[-1].point |= point
            self.write(point | self.read(line["w"], n=8), line["out"], n=line["n"])
        else:
            super().on_spell(line)
            self.spells[line["out"]["b"]] = line
            if name in self.primes:  # Its digits have the same weights as phi's.
                self.primes[name].closing = self.primes[name].closing or self.read(line["w"], n=4)

    def on_copy(self, line):
        super().on_copy(line)
        if prime := self.prime_of.get(line["in"]["b"]):
            self.write({Mark("late phi", prime, 0)}, line["out"], line["dims"])

    def on_sum(self, line):
        need(line["out"]["b"] not in self.sections, "advice is overwritten")
        if (
            line["op"] == "sum"
            and line["in"]
            and (spell := self.by_entry.get((line["in"][0]["b"], line["in"][0].get("o", 0))))
        ):
            line = line | {
                "in": [line["in"][-1] | {"b": spell["in"]["b"]}, line["in"][0] | {"o": 0} | spell["w"], *line["in"][1:]]
            }
        super().on_sum(line)
        if self.pages and line["op"] == "sum" and line["out"]["b"].startswith("theta.") and "prime" not in line:
            marks = set().union(*(self.read(x, line["dims"]) for x in line["in"]))
            self.on_forms += [marks] * any(m.kind == "form" for m in marks)
            if Mark("form", "range", 0) in marks:
                [on_chunk] = self.makers[line["in"][1]["b"]]
                need(
                    len(on_chunk["in"]) == 2 and self.apart(on_chunk["in"][:1], on_chunk["dims"], True),
                    "some residues have no range",
                )
                self.range_terms.append((marks, prod(on_chunk["dims"]), self.kinds_of.get(on_chunk["in"][1]["b"])))

    def write(self, marks, view, *extent, **more):
        """A closing's coin and point are older than the table. They may reach it only through the gathering, whose digits check_page finds fixed."""
        if self.pages and view["b"].startswith("theta."):
            for page in (
                page for m in marks if m.kind == "gathered" for page in self.pages if m.name in page.sections and page.S
            ):
                marks = marks - self.primes[page.prime].closing
        super().write(marks, view, *extent, **more)

    def on_sumcheck(self, line):
        coef, self.prime_of[line["phi"]["b"]] = line["coef"].get("o", 0), line.get("prime")
        for operands in (summand["in"] for summand in line["summands"]):
            first, last = operands[0], operands[-1]
            if section := self.sections.get(last["b"]):  # The trail of a public operand's term ends here.
                section.weights, self.marks[first["b"]] = self.read({"b": first["b"]}, n=inf), {
                    (0, inf): {section.mark}
                }
                self.open.discard(last["b"])
            elif self.primes and first["b"].startswith("numbers.") and last["b"].startswith("spelled."):
                self.by_entry[line["coef"]["b"], coef] = self.spells[last["b"]]
            coef += sum(bool(x.get("secret")) for x in operands)
        super().on_sumcheck(line)

    def conclude(self):
        super().conclude()
        need(
            not self.pages or self.primes.keys() <= {page.prime for page in self.pages if page.S},
            "a prime's advice isn't tested",
        )
        for page in self.pages:
            self.check_page(page)

    def check_page(self, page):
        def require(condition, complaint):
            need(condition, f"{page.table}: {complaint}")

        def coins_of(form, *marks):
            """Those of each term on the table that has this form, these marks and a coin of its own."""
            terms = [
                {m for m in x if m.kind in COINS}
                for x in self.on_forms
                for claim in page.claims
                if claim & x and {Mark("form", form, 0), *marks} <= x | claim
            ]
            return [
                x
                for x in terms
                if any(
                    m.kind == "rule" and table in self.reach[m] and sum(m in y for y in self.on_forms) == 1 for m in x
                )
            ]

        table, root, bits = (
            ("table", page.table),
            self.hashed[page.table],
            (self.cards * self.buffers[page.table]["n"] // 8 - 1).bit_length(),
        )
        require(page.table in self.tick_of and bits <= 48, "it isn't shown to be bits, or S could wrap")
        for s in page.sections.values():
            require(table in self.reach[s.mark], "a section isn't gathered")
            require(
                s.width and s.summed and page.S and any({s.mark, Mark("form", s.width, 0)} <= x for x in self.on_forms),
                "digits are read that no test covers",
            )
        if page.S:
            require(len(self.range_terms) == sum(bool(x.S) for x in self.pages), "ranges and pages don't pair")
            sizes = [
                self.buffers[name]["n"] for name in page.sections
            ]  # A page on held tables joins late, so its claims tell its term.
            require(
                any(
                    kinds
                    == [
                        s.summed for s, n in zip(page.sections.values(), sizes) for _ in range(n * chunks // sum(sizes))
                    ]
                    for marks, chunks, kinds in self.range_terms
                    if [x for x in self.pages if any(claim & marks for claim in x.claims)] == [page]
                ),
                "some residues have no range",
            )
            [toss] = {id(r): r for r in (self.toss_of[m.name[0]] for m in page.point)}.values()
            require(
                root < toss.time < page.S.time and len(page.point) == bits,
                "the test's point is too short, or comes before the root",
            )
            require(
                {Mark("late phi", page.prime, 0), *page.point} <= page.checked,
                "S isn't checked against phi and the residues",
            )
            require(
                any(
                    len(x) == 2
                    and min(self.toss_of[m.name if m.kind == "vector" else m.name[0]].time for m in x) > page.S.time
                    and x <= self.joined[page.S]
                    for x in coins_of(16, *page.point)
                ),
                "S isn't joined at a later point",
            )
            ranges = [
                m.name
                for x in coins_of("range")
                for m in x
                if m.kind == "vector" and all(("eq", m.name, i) in self.spent for i in range(bits))
            ]
            require(ranges, "the residues have no range")
            toss.error += bits / LATE_COINS
            self.toss_of[ranges[0]].error += bits / PRIME
