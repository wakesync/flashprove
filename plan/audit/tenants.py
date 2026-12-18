# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The audit of tables that share places (spec/MIXED.md, section 2)."""

from collections import defaultdict
from math import ceil, inf, prod
from types import SimpleNamespace

import numpy as np

from plan.audit.common import PRIME, Mark, kept, named, need
from plan.audit.pages import PagedAudit
from plan.audit.riders import inputs, small
from plan.audit.samples import SMALL, eq, product, same, scale

OWN, ENDS = ("t.", "mix.", "L."), ("G and z.", "house of ", "L2.", "L3.", "hidden.")  # what tenants' lines write


class SharedAudit(PagedAudit):
    """A house stands for its tenants in all that reads places. The bits count as public until a sum-check ends their terms."""

    def __init__(self, *args):
        self.houses, self.tenants, self.spots = {}, {}, {}  # by name; a listed spot and side -> its tenant
        self.lays, self.unreached, self.owner, self.met, self.twin_on = {}, [], {}, set(), {}
        self.wrote = defaultdict(list)  # the prover's lines, by what they write, since the last sum-check on the bits
        self.moved, self.paid, self.house_draw = {}, defaultdict(list), None
        self.small, self.idle, self.owing, self.debts = (
            {},
            {},
            [],
            defaultdict(list),
        )  # the last: k and an entry -> the terms that have it
        super().__init__(*args)

    def housed(self, line):
        tick, block = self.ticks[-1] if line["op"] == "lanes" else None, line["block"]
        houses, listed = tick.houses if tick else line["houses"], [t for t in line["tables"] if "tenant" in t]
        tables, names = [t for t in line["tables"] if "tenant" not in t], iter(listed)
        need(not any("pitch" in t for t in tables), "a pitch has no tenant")
        for h in houses:
            pitch, used, own = ceil(h["A"] / block) * block, [0, 0], [*zip(h["tenants"], names)]
            need(len({t["tenant"].split(":")[0] for _, t in own}) == 1, "a house has two bits")
            for name, t in own:
                side, real = int(t["tenant"][-1]), t["planes"]["b"] == h["name"]
                need(
                    t["first"] == h["first"] + used[side] * pitch
                    and t["pitch"] == pitch
                    and t["A"] <= h["A"]
                    and t["R"] <= h["R"],
                    "a tenant leaves its pages",
                )
                need(
                    t["planes"].get("o", 0) == real * used[side] * h["A"] * h["R"]
                    and (real or t["planes"]["b"] == name),
                    "a tenant lies on other pages",
                )
                x = SimpleNamespace(
                    house=h, page=used[side], pages=t["J1"] * t["J2"], side=side, real=real, label=t["tenant"]
                )
                need(self.tenants.setdefault(name, x) == x, "a tenant moves")
                used[side] += x.pages
            need(max(used) == h["pages"], "a house has other pages")
            tables.append(
                dict(
                    planes={"b": h["name"]},
                    J1=h["pages"],
                    A=h["A"],
                    J2=1,
                    R=h["R"],
                    places=h["pages"] * h["A"],
                    first=h["first"],
                    claims=own[0][1].get("claims"),
                )
            )
        need(not [*names], "a tenant has no house")
        return line | {"tables": tables}, dict(zip((name for h in houses for name in h["tenants"]), listed))

    def guard(self, line):
        """A line that the prover may leave out touches no mask, and ends in what a stage tests."""
        op, names, s = line["op"], {*named(line)} & self.buffers.keys(), self.secrets
        need(op in ("sums", "lanes") or not any("tenant" in t for t in line.get("tables", ())), "a table may be left out")
        if (label := line.get("tenant")) is not None:
            [out] = named(line["L" if op == "gram" else "out"])[:1] if op in ("sum", "copy", "gram", "raise") else [""]
            need(line.get("who") == "p" and out.startswith((*OWN, *ENDS)) and not line.get("claims"), "a line may be left out")
            need(
                not any(names & x.keys() for x in (s.states, s.labels, s.pads, s.sums, self.random, self.mask_bits, self.sealing)),
                "masks may be left out",
            )
            if out.startswith(OWN) and out not in self.met:
                self.owner[out] = label
            need(out.startswith(ENDS) or out in self.owner, "a line that others need may be left out")
            self.spent["labels"].append(label)
            if out.startswith("hidden."):
                self.spent["twins", label, line["out"].get("o", 0)].append(line)
                self.twin_on[out] = self.ticks[-1].u
        need(
            op in ("buf", "lanes") or all(self.owner.get(x, label) == label for x in names),
            "a line that others need may be left out",
        )
        need(
            label
            or not any(x.startswith("tenants.") for x in names)
            or (line["out"]["b"].startswith(("G.", "tenants.")) if op == "sum" else op in ("buf", "sumcheck")),
            "the bits weigh something else",
        )
        need(
            op != "zero" or line["out"] not in (*self.spent["on bits"], *(x["out"]["b"] for x in self.owing)),
            "terms on the bits are wiped",
        )
        self.met |= names if op != "buf" else set()
        for name in self.outs(line) if self.tenants and "p" in line.get("who", "") and op != "const" else ():
            self.wrote[name].append((self.time, line))
        super().guard(line)

    def follow_grams(self, line, views):
        super().follow_grams(line, views)
        if line["op"] == "sums" and "houses" in line:
            self.grams[0].update(
                {t["G"].get("o", 0): (name, 0) for name, t in self.housed(line)[1].items()}
                | {h["G"]: None for h in line["houses"]}
            )
        elif line["op"] == "sum" and line["tag"].endswith("gram/blank") and line["out"]["b"].startswith("weights."):
            [coin], [R] = self.read(*views), line["dims"]
            need(
                line["out"]["s"] == [R + 1] and coin.name not in self.on_grams,
                "the rule on blanks has no coin of its own",
            )
            self.spent["blank", coin].append((line["out"].get("o", 0), R, line["scale"]))

    def on_sums(self, line):
        before, (whole, listed) = self.ticks[-1:], self.housed(line) if "houses" in line else (line, {})
        super().on_sums(whole)
        tick = self.ticks[-1]
        tick.houses, tick.listed, tick.by_side, tick.kinds = line.get("houses", []), listed, {}, {}
        tick.R |= {name: t["R"] for name, t in listed.items()}
        for h in tick.houses:
            self.houses[h["name"]] = h
            self.claims[h["z"][0]].append((h["z"][1], h["z"][1] + h["z"][2], h["name"]))
            for old in (
                old
                for x in before
                for old in x.houses
                if [x.copies.get(name, [0])[0] for name in old["tenants"]] == h["tenants"]
            ):
                need(
                    [self.tenants[name].label for name in old["tenants"]]
                    == [self.tenants[name].label for name in h["tenants"]],
                    "copies change sides",
                )
                before[0].copies[old["name"]] = h["name"], old["draws"]

    def on_bitcommit(self, line):
        super().on_bitcommit(line)
        for h in (self.houses[name] for name in line["pieces"] if name in self.houses):
            for name in h["tenants"]:
                need(
                    self.moved.get(name) == (h["name"], self.tenants[name].page * h["A"] * h["R"]),
                    "a tenant isn't laid in its house",
                )
                self.hashed[name] = self.time

    def on_gram(self, line):
        if "mix" in line and (x := self.tenants.get(line["planes"]["b"])):
            line = line | {
                "planes": {"b": x.house["name"]},
                "J1": x.house["pages"],
                "J2": 1,
                "A": x.house["A"],
                "R": x.house["R"],
                "of": x,
            }
        super().on_gram(line)

    def on_raise(self, line):
        if x := self.levels[line["in"]["b"]].get("of"):
            line = line | {
                "out": line["out"] | {"o": line["out"].get("o", 0) - 192 * x.page},
                "chunks": x.house["pages"],
                "R": x.house["R"],
            }
            if "raised" in x.house:
                return need(
                    self.levels.pop(line["in"]["b"]) and x.house["raised"] == line["out"],
                    "tenants have other coins than their pages",
                )
            x.house["raised"] = line["out"]
        super().on_raise(line)

    def by_table(self, marks, public, z, low, high):
        if not (h := next((h for h in self.ticks[-1].houses if h["z"] == [z, low, high - low]), None)):
            return super().by_table(marks, public, z, low, high)
        weights, (own, *counts), n = self.laid_at.get(public[0]["b"], public[0]["b"]), h["claims"], h["pages"] * h["R"]
        found = [(h["name"], self.read({"b": weights, "o": low}, n=own * n))]
        for name, x in ((name, self.tenants[name]) for name in h["tenants"]):
            found += [
                (
                    name,
                    self.read(
                        {"b": weights, "o": low + (own + counts[0] * x.side + i) * n + x.page * h["R"]},
                        n=x.pages * h["R"],
                    ),
                )
                for i in range(counts[x.side])
            ]
        return found

    def on_lanes(self, line):
        tick, (whole, listed) = self.ticks[-1], self.housed(line)
        super().on_lanes(whole)
        self.unreached += [(tick, name) for name in listed]
        tick.lanes = line | {"tables": listed}
        tick.points |= {
            name: [self.read(t["claims"][-1][key], n=2) for key in ("wa", "wl")]
            for name, t in listed.items()
            if t["claims"]
        }

    def follow_offsets(self, line, x, **term):
        """Each side's tenants take bytes of their own among their houses'."""
        tick, name = self.ticks[-1], line["out"]["b"]
        if not name.startswith("drawn on side"):
            self.house_draw = Mark("draw", name, 1)
            return super().follow_offsets(line, x, **term)
        used, tick.used = tick.used, tick.by_side.setdefault(name.split(".")[0], np.zeros_like(tick.used))
        super().follow_offsets(line, x, **term)
        need((tick.used <= used).all(), "a tenant draws outside its house")
        tick.used = used

    def gathered(self, inputs, out):
        super().gathered(inputs, out)
        for name in (
            name for name in inputs if self.ticks and name in self.ticks[-1].listed and not self.tenants[name].real
        ):
            tick, h, draw = self.ticks[-1], self.tenants[name].house, Mark("draw", inputs[0], 1)
            if (
                self.longest.get(draw.name) == tick.listed[name]["places"] - 1
                and self.longest[self.house_draw.name] == tick.places[h["name"]] - 1
            ):
                tick.copies[name], h["draws"] = (out, [draw]), [self.house_draw]

    def riding(self, tick):
        """A house's copy holds those of its tenants."""
        need(all(h["name"] in tick.copies for h in tick.houses), "a house has no copy")
        return {table: copy for table, copy in super().riding(tick).items() if table not in tick.listed}

    def note_open(self, line):
        super().note_open(line)
        if line["op"] == "sum" and (name := line["out"]["b"]).startswith("tenants."):
            self.open, self.closed = self.open | {name}, self.closed - {name}

    def on_sum(self, line):
        if line["out"]["b"].startswith("house of "):
            self.moved[line["in"]["b"]], self.lays[line["in"]["b"]] = (line["out"]["b"], line["out"].get("o", 0)), line
        if line["out"]["b"].startswith("padded."):
            self.lays[line["out"]["b"]] = (
                line["out"]["b"] not in self.lays
                and line["op"] == "copy"
                and self.small.get(line["in"]["b"]) == [1]
                and line
            )
        if line["out"]["b"].startswith("owed."):
            self.owing.append(line)
        if self.tenants and line["tag"].endswith("lanes") and "v" in line["who"]:
            if (
                line["op"] == "copy"
                and line["in"]["b"].startswith("weights.")
                and line["in"]["s"] == [line["dims"][0], 1]
            ):
                self.ticks[-1].kinds.setdefault(
                    line["in"].get("o", 0), line["out"].get("o", 0) // line["out"]["s"][0] ** 2
                )
            if (
                line["op"] == "sum"
                and line["in"][1:]
                and len(bits := self.kinds_of.get(line["in"][1]["b"], ())) == line["dims"][0]
            ):
                self.idle[line["out"]["b"]] = bits
        if line["tag"].endswith("tenants") and line["out"]["b"].startswith("weights."):
            (on_bit, on_side, signs), (first, n) = line["in"], self.spent["owed bits"]
            need(
                self.small.get(signs["b"]) == [1, PRIME - 1]
                and signs["s"] == on_side["s"]
                and on_bit["s"] == line["out"]["s"]
                and "o" not in on_bit
                and (2 * line["out"].get("o", 0), prod(line["dims"]), line["scale"]) == (first, n, 1)
                and sorted(zip(line["out"]["s"], on_side["s"], line["dims"])) == [(0, 1, 2), (1, 0, n // 2)][: 1 + (n > 2)]
                and "o" not in on_side | signs
                and self.at_owed(on_bit, on_side),
                "a side's term ends on another bit",
            )
            self.spent["on bits"].append(line["out"]["b"])
        if not ("tenant" in line and line["out"]["b"].startswith("hidden.")):  # That stands for no other term.
            super().on_sum(line)

    def at_owed(self, on_bit, on_side):
        """Whether these are eq and the bits' factor, at the point of the last sum-check on terms that are owed."""
        (coef, *points), [made] = self.spent["owed at"], self.makers[on_side["b"]]
        own = [[x.get("r") for x in self.makers.get(v["b"], ()) if x["op"] == "eq"] for v in (on_bit, *made["in"][1:])]
        return (
            [made["op"], made["dims"], made["scale"], made["out"].get("o", 0), made["out"]["s"]] == ["sum", [2], 1, 0, [1]]
            and made["in"] == [coef | {"s": [0]}, {"b": made["in"][-1]["b"], "s": [1]}]
            and own[-len(points) :] == [[x] for x in points]
            and (points[1:] or self.small.get(on_bit["b"]) == [1])
        )

    def on_const(self, line):
        super().on_const(line)
        self.small |= {line["out"]: [*map(int, line["data"])]} if len(line["data"]) <= 12 else {}

    def check_owed(self, first):
        """Each term has the bit and side of its tenant. Claims stand beside the terms on G."""
        owing, self.owing, last = [(first + x["out"].get("o", 0), x) for x in self.owing], [], None
        claims, known = defaultdict(list), {}
        for (slot, line), (following, _) in zip(owing, owing[1:] + owing[-1:]):
            x, *more = line["in"]
            if not more:
                self.paid[self.read(x).pop()].append((slot, line["scale"]))
            elif x["b"].startswith("k."):
                self.debts[x["b"], x.get("o", 0)].append((last := slot, line["scale"], *(y["b"] for y in more)))
                folded = more[0]["b"]
            elif more[1]["b"].startswith("pages."):
                tick, name = self.unreached.pop(0)
                t, along = self.tenants[name], self.check_reach(
                    tick, name, line, *(self.makers[y["b"]] for y in more[1:])
                )
                k, i = [y["in"][1] for y in self.makers[more[0]["b"]]], 2 * tick.kinds[
                    tick.listed[name]["G"].get("o", 0)
                ]
                [(other, n, f), (*same, g, h)] = [y for at in k for y in self.debts[at["b"], at.get("o", 0)]]
                need(
                    [y.get("o", 0) for y in k] == [i + 1, i] and t.label == "{}:{}".format(*divmod(slot, 2)),
                    "a tenant's G has another's weights or bit",
                )
                need(
                    [other, n] == same == [slot ^ 1, 32 * self.cards * t.pages * len(along)] and f == g == h and f in self.idle,
                    "idle entries are counted otherwise",
                )
                t.idle, t.entry = (other, n * sum(self.idle[f])), self.idle[f]
                self.check_claims(tick, name, along, line, f, claims.pop(f, []), claims.pop(None, []), known)
            else:
                need(slot == (following if x["b"].startswith("coef.") else last), "a tenant's claims have another bit")
                claims[None if x["b"].startswith("coef.") else folded].append(line)
        need(not (claims or any(key[0] == "twins" for key in self.spent)), "claims or weights have no tenant")
        self.wrote.clear()

    def numbers_of(self, name, before, leaves, known):
        """A shared buffer's entries by the prover's lines. What other lines wrote may be any numbers."""
        made = [x for x in self.wrote.get(name, ()) if x[0] < before]
        if (key := (name, len(made))) not in known:
            need(not self.buffers[name].get("each"), "a tenant's weights differ by card")
            out = np.random.default_rng([hash(name) % 2**32, self.salt, len(made)]).integers(SMALL, size=(1, self.buffers[name]["n"]))
            out[:] = small(data) if (data := self.small.get(name) or self.kinds_of.get(name)) else out
            plain = name not in leaves and all(y["op"] in ("zero", "eq", "sum", "copy") and not y.keys() & {"tenant", "prime"} for _, y in made)
            for time, y in made * plain:
                if y["op"] == "zero":
                    out[:] = 0
                elif y["op"] == "eq":
                    out[:, y["out"].get("o", 0) :][:, : y["n"]] = eq(self.numbers_of(y["r"]["b"], time, leaves, known)[:, y["r"].get("o", 0) :], y["n"])
                else:
                    self.run_line(y, out, time, leaves, known, self.numbers_of)
            known[key] = out
        return known[key]

    def check_claims(self, tick, name, along, reach, f, idle, live, known):
        """The terms of both values of the bit have the same claims. So a yes for one value shows those of the other."""

        def get(view, n=1):
            return self.numbers_of(view["b"], self.time, leaves, known)[0, view.get("o", 0) :][:n]

        def total(line):
            arrays = ((a := self.numbers_of(v["b"], self.time, leaves, known))[self.cells_of(a, v, line["dims"])] for v in line["in"])
            return np.broadcast_to(product(arrays, scale(line)), (1, *line["dims"])).sum() % SMALL

        x, t, lanes, block = self.tenants[name], tick.lanes["tables"][name], tick.lanes, tick.numbering.block
        weights = [[inputs(self.wrote[v["b"]][0][1])[0] for v in line["in"][2:]] for line in idle]
        leaves = {v["b"] for v in (lanes["lambda"], lanes["cardw"], t["omega"], *sum(weights, []))}
        k, [pages], [mask] = (self.makers[v["b"]] for v in reach["in"][1:])
        coefs = [(y["in"][0], len(y["in"]), y["scale"]) for y in k]
        need(
            len(live) == 1 and self.spent.setdefault(("opened by", tick.tag, tick.u), coefs) == coefs and t["omega"].get("o", 0) == x.page,
            "a tenant's claims are lost, or have other factors",
        )
        r, lane, sides = get(lanes["r"], 16), np.arange(32), tick.sides
        omega, on_card, on_lane = get(t["omega"], x.pages), get(lanes["cardw"], self.cards), eq(r[:5], 32)[(lane >> 3) + 4 * (lane & 7)]
        folded = get(lanes["lambda"], len(self.idle[f])) @ self.idle[f] % SMALL
        good, on_a = same(get({"b": f}), folded), np.zeros(t["pitch"], int)
        for line, own in zip(idle, weights):
            need(len(own) in (1, 2), "a claim has other weights")
            w = product([get(own[0], len(along))[:, None], get(own[1], 32)]) if own[1:] else get(*own, 32 * len(along)).reshape(-1, 32)
            good &= same(total(line), product([folded, get(line["in"][1]), *(a.sum() % SMALL for a in (on_card, omega, w))]))
            on_a[along] += product([get(line["in"][1]), w, on_lane]).sum(1) % SMALL
        on_side = product([get(lanes["coef"]), on_card.reshape(sides, -1), eq(r[5:], self.cards // sides)]).sum(1) % SMALL
        high = get({"b": pages["in"][0]["b"]}, None).reshape(sides, -1)[:, t["first"] // block :][:, : x.pages * t["pitch"] // block]
        on_block = product([on_side[:, None, None], omega[:, None], high.reshape(sides, x.pages, -1)]).sum((0, 1)) % SMALL
        within = product([on_a.reshape(-1, block) % SMALL, get(mask["in"][0], block)]).sum(1) % SMALL
        need(
            good and same(total(*live), product([get(coefs[0][0]), on_block, within]).sum()),
            "a tenant's claims differ by its bit",
        )

        # The prover adds just these weights on u, and so takes no other term off.
        first, n = lanes["out"].get("o", 0) + t["first"] // self.cards, x.pages * t["pitch"] // self.cards
        twins, on_G = self.spent.pop(("twins", x.label, first), []), product([get(lanes["coef"]), get(k[1]["in"][1], 2)])
        given = self.wrote[live[0]["in"][2]["b"]][0][1]["in"][1]["b"], *[mask["in"][1]["b"]] * 2
        need(len(twins) == 3, "a tenant has other weights on u")
        for y, a, due, at in zip(twins, given, (product([on_side[:, None], omega]).ravel(), on_G, on_G), (0, 1, 0)):
            [(time, made)] = self.wrote[y["in"][0]["b"]]
            need(self.buffers[y["in"][0]["b"]]["n"] == len(due), "a tenant has other weights on u")
            self.run_line(made, out := np.zeros((1, len(due)), int), time, leaves, known, self.numbers_of)
            need(
                same(out, due * get(made["in"][0]))
                and made["in"][0]["b"].startswith("tenants.")
                and [v["b"] for v in y["in"][1:]] == [a]
                and (y["in"][0].get("o", 0), y["scale"], y["add"], prod(y["dims"])) == (at, 1, True, sides * n)
                and self.span(y["out"], [1] * (sides - 1) + y["dims"][sides - 1 :]) == (first, first + n)
                and y["out"]["s"][: sides - 1] == [lanes["numbers"] // self.cards] * (sides - 1),
                "a tenant has other weights on u",
            )

    def check_reach(self, tick, name, line, pages, mask):
        """A tenant's G counts only its own places. Elsewhere an honest u is 0, so a yes doesn't show it."""

        def entries(view, dims, least=0):
            dims = [n if s >= least else 1 for n, s in zip(dims, view["s"])]
            return np.unique(view.get("o", 0) + sum(s * i for s, i in zip(view["s"], np.indices(dims, sparse=True))))

        t, h, block, ([pages], [mask]) = (
            tick.listed[name],
            self.tenants[name].house,
            tick.numbering.block,
            (pages, mask),
        )
        own = (
            np.arange(t["J1"] * t["J2"] * t["pitch"] // block)
            + t["first"] // block
            + np.c_[: tick.sides] * tick.numbering.count // block
        )
        need(
            len(pages["in"]) == 1
            and np.array_equal(entries(*pages["in"], pages["dims"]), own.ravel())
            and prod(pages["dims"]) == own.size,
            "a tenant counts other pages",
        )
        along, lay = np.arange(t["A"]), self.lays.get(name)
        if self.tenants[name].real and lay["out"]["s"][-2:-1] == [h["R"]]:
            along = np.unique(entries(lay["out"], lay["dims"], h["R"]) // h["R"] % h["A"])
        elif self.tenants[name].real:
            along = np.unique(
                (entries(lay["out"], lay["dims"], 2)[:, None] // h["R"] + np.arange(lay["dims"][-1] // h["R"])) % h["A"]
            )
        (low, given), blocks, many = mask["in"], t["pitch"] // block, [1] * (t["pitch"] > block)
        ones, steps = self.lays.get(given["b"]), [
            [*filter(None, x["s"])] for x in (pages["out"], mask["out"], *line["in"][2:])
        ]
        need(ones or self.small.get(given["b"]) == [1], "a tenant's places have other weights than 1")
        need(
            np.array_equal(entries(ones["out"], ones["dims"]) if ones else np.arange(t["pitch"]), along),
            "a tenant counts other places",
        )
        need(
            steps == [many] * 4
            and line["dims"] == [blocks]
            and mask["dims"] == [blocks] * len(many) + [block]
            and (not many or pages["out"]["s"][-1] == pages["in"][0]["s"][-1] == mask["out"]["s"][0])
            and low["s"] == [0] * len(many) + [1]
            and given["s"] == ([block] * len(many) + [1] if ones else [0] * len(low["s"]))
            and not any("o" in x for x in (low, given, *line["in"][1:]))
            and line["scale"] == pages["scale"] == mask["scale"] == 1,
            "a tenant's blocks are mixed up",
        )
        need(
            self.spent.setdefault(
                ("point of u", tick.tag, tick.u), at := [low["b"], pages["in"][0]["b"], line["in"][0]]
            )
            == at,
            "tenants end at different points",
        )
        return along

    def on_sumcheck(self, line):
        bits, *owed = (x["b"] for x in sorted(line["summands"][0]["in"], key=lambda x: x["b"].startswith("owed.")))
        for names in ({x["b"] for x in s["in"]} for s in line["summands"]):
            need(all(self.twin_on.get(x, x) in names for x in names), "a tenant weighs another sheet")
        if not bits.startswith("tenants."):
            return super().on_sumcheck(line)
        s, y = sorted(line["summands"][0]["in"], key=lambda x: x["b"] != bits)
        self.spent["owed bits"] = s.get("o", 0), prod(d["n"] for d in line["summands"][0]["dims"])
        need(
            s["s"] == y["s"] and "o" not in y and self.spent["owed bits"][1] == self.buffers[y["b"]]["n"],
            "terms meet other bits",
        )
        at = lambda view, o: {"b": view["b"]} | ({"o": x} if (x := view.get("o", 0) + o) else {})
        secret = [x["b"] for x in line["summands"][0]["in"] if x["secret"]]
        need(s["s"] == [2, 1][-len(s["s"]) :], "terms meet other bits")
        self.spent["owed at"] = at(line["coef"], secret.index(bits)), *(at(line["r"], d["at"]) for d in line["summands"][0]["dims"])
        self.check_owed(s.get("o", 0))
        self.marks[owed[0]], self.open = {(0, inf): {Mark("owed", owed[0], self.time)}}, self.open - {bits}
        self.spent["owed"].append(Mark("owed", owed[0], self.time))
        super().on_sumcheck(line)
        self.open.add(bits)

    def add_pieces(self):
        super().add_pieces()
        for name, x in self.tenants.items():
            tick = self.tick_of[name] = self.tick_of[x.house["name"]]
            tick.read[name] = tick.read[x.house["name"]]

    @kept
    def fixed(self, target):
        if target[1] in self.hashed or target[1] not in self.houses:
            return super().fixed(target)
        return max(self.fixed(("table", name)) for name in self.houses[target[1]]["tenants"])

    def conclude(self):
        super().conclude()
        need({*self.spent["labels"]} <= {x.label for x in self.tenants.values()}, "a line has no tenant's name")
        need(not self.unreached, "a tenant's G has no term on u")
        for tick, h in ((tick, h) for tick in self.ticks for h in tick.houses):
            terms = [
                (h["G"], h["R"], 1),
                *((tick.listed[name]["G"].get("o", 0), tick.R[name], -1) for name in h["tenants"]),
            ]
            need(
                any(
                    key[0] == "blank"
                    and x == terms
                    and self.paid[key[1]] == [self.tenants[name].idle for name in h["tenants"]]
                    and tick.root < key[1].time < tick.draw.time
                    for key, x in self.spent.items()
                ),
                f"{h['name']}: blanks are free",
            )
        ends = [{kind for kind, _ in self.reach[mark]} for mark in self.spent["owed"]]
        need(
            len(ends) >= sum(bool(tick.houses) for tick in self.ticks) and all("weights" in x for x in ends),
            "terms on the bits don't end on weights",
        )
