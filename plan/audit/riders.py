# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Where a tick's row weights go (spec/PROTOCOL.md, section 7). Weights are computed on random numbers, as in samples.py."""

from collections import defaultdict
from math import prod
from types import SimpleNamespace

import numpy as np

from plan.audit.common import PRIME, named, need
from plan.audit.samples import RANDOM, SMALL, at, eq, product, same, scale


def inputs(line):
    return line["in"] if line["op"] == "sum" else [line["in" if line["op"] == "copy" else "r"]]


def small(data):
    return np.array([scale({"scale": c}) for c in data])


def inverse(a):
    """0 for 0."""
    out = 1
    for bit in f"{SMALL - 2:b}":
        out = out * out % SMALL * (a if bit == "1" else 1) % SMALL
    return out


def places(line, summand):
    """Numbers for a summand's entries, by its point and shape."""
    return (hash(str([line["r"], summand["dims"]])) % 2**30 << 32) + np.arange(prod(d["n"] for d in summand["dims"]))


class Riders:
    def begin_fold(self, line, tick, k):
        """Two sets of numbers, which differ in the point and by a factor on each entry of lambda."""
        lam, r, coef = (line[key]["b"] for key in ("lambda", "r", "coef"))
        del self.makers[lam]
        self.left_by |= {r: self.time, coef: self.time}
        self.numbered[lam] = RANDOM.integers(SMALL, size=self.buffers[lam]["n"])
        x = tick.fold = SimpleNamespace(
            tick=tick, lam=lam, coef=coef, factors=0, offsets=0, by=RANDOM.integers(1, SMALL, size=len(self.numbered[lam])),
            thetas={}, claims=[], grams={}, entries={}, paired=set(), closed=False,
            A={name: self.number(name) for name in (lam, r, coef)},
        )  # fmt: skip
        x.B = {name: RANDOM.integers(SMALL, size=len(v)) for name, v in x.A.items()} | {lam: x.A[lam] * x.by % SMALL}
        lane = np.arange(32)
        x.on_lane = [eq(y[r][:5], 32)[(lane >> 3) + 4 * (lane & 7)] for y in (x.A, x.B)]
        x.on_card = [np.tile(eq(y[r][5:], 2 ** (k - 5)), tick.sides)[:, None] for y in (x.A, x.B)]
        self.tainted |= {lam: (x, {"fold"}), r: (x, set()), coef: (x, set())}

    def misses(self, line, first, end):
        low, high = self.span(line["out"], line.get("dims", ()), line.get("n", 1))
        return high <= first or end <= low

    # Numbers on all cards

    def index(self, view, dims):
        card = np.arange(self.cards).reshape(-1, *[1] * len(dims))
        own = at(view, dims) + view.get("c", 0) * (card if view.get("c") else 0) + np.zeros([1] * card.ndim, int)
        if "l" in view:
            need(view["l"]["b"] in self.lists, "the fold's weights follow an unknown list")
            own = own + view["ls"] * np.array(self.lists[view["l"]["b"]])[self.index(view["l"], dims)]
        return own

    def cells_of(self, array, view, dims):
        own = self.index(view, dims)
        need(0 <= own.min(initial=0) and own.max(initial=0) < array.shape[1], "a view passes its buffer")
        return np.arange(len(array)).reshape(-1, *[1] * len(dims)), own

    def value(self, name, before, leaves, known):
        """A buffer's entries on (card, entry), before that line. What isn't made of the leaves may be any numbers."""
        if name in leaves:
            return leaves[name][None]
        made = [y for y in self.made(name) if y[0] < before and "v" in y[1]["who"]]
        if (key := (name, len(made))) in known:
            return known[key]
        plain = name in self.open and all(y["op"] in ("zero", "const", "eq", "sum", "copy") for _, y in made)
        own = name in self.tainted and self.tainted[name][0].A.keys() == leaves.keys()
        need(plain or not own, f"the fold's weights in {name} are made in an unknown way")
        if not own and not (plain and all(prod(y.get("dims", ())) < 2**20 for _, y in made)):
            key, made = (name, -len(made)), []
        shape = self.cards if self.buffers[name].get("each") else 1, self.buffers[name]["n"]
        out = np.random.default_rng([hash(name) % 2**32, self.salt, len(made) or -key[1]]).integers(SMALL, size=shape)
        for time, y in made:
            if y["op"] in ("zero", "const"):
                out[:] = small(y.get("data", [0]))
            elif y["op"] == "eq":
                r = self.value(y["r"]["b"], time, leaves, known)[:, y["r"].get("o", 0) :]
                out[:, y["out"].get("o", 0) :][:, : y["n"]] = eq(r, y["n"])
            else:
                self.run_line(y, out, time, leaves, known)
        return known.setdefault(key, out)

    def run_line(self, line, out, time, leaves, known, value=None):
        dims, arrays = line["dims"], [(v, (value or self.value)(v["b"], time, leaves, known)) for v in inputs(line)]
        term = product((a[self.cells_of(a, v, dims)] for v, a in arrays), scale({"scale": 1} | line))
        places = self.cells_of(out, line["out"], dims)
        cards = max(len(places[0]), len(places[1]), len(np.atleast_1d(term)))
        term, *places = (np.broadcast_to(a, (cards, *dims)) for a in (term, *places))
        if not line.get("add"):
            out[*places] = 0
        np.add.at(out, tuple(places), term)
        out %= SMALL

    # Where lambda goes

    def follow_riders(self, line):
        op, public = line["op"], "v" in line.get("who", "")
        if op == "buf" or not self.ticks:
            return
        need(not public or self.retired.isdisjoint(named(line)), "the corners weigh something else")
        for out in line["outs"] if op == "handover" else ():
            out["spot"]["b"] in self.unopened and self.open_sheet(out["spot"], out["n"])
        if op == "gram":
            return self.label_claims(line)
        if op in ("sumcheck", "at"):
            self.hear_weights(line)
        if op == "sumcheck":
            return self.meet_weights(line)
        if op not in ("sum", "copy", "eq", "zero"):
            need(op != "send" or line["in"]["b"] not in self.tainted, "the prover tells the fold's weights")
            return need(
                not public or op == "lanes" or not any(self.tainted.get(y, (0, 0))[1] for y in named(line)),
                "lambda weighs something else",
            )
        out = named(line["out"])[0]
        need(
            not public or all(op != "zero" and self.misses(line, *span[:2]) for span in self.under_masks.get(out, ())),
            "the weights of the samples' masks change",
        )
        need(out not in self.settled, "the fold's weights change")
        if op == "copy" and public and any(line["in"]["b"] in x.samples.on_masks for x in self.ticks if hasattr(x, "samples")):
            self.under_masks[out].append((*self.span(line["out"], line["dims"]), line["in"]["b"]))
            self.unopened.add(out)
        if op == "sum" and len(line["in"]) == 2 and line["in"][1]["b"].startswith("words.") and not public:
            self.folded_words |= {out: line} if self.tainted.get(line["in"][0]["b"], (0, 0))[1] else {}
        self.move_labels(line, out, public)
        if op == "zero" or not self.reads_open and not public:
            return
        views = [y for v in inputs(line) for y in (v, *filter(None, [v.get("l")]))]
        if public and (halves := set().union(*(self.halves.get(v["b"], ()) for v in views))):
            self.halves.setdefault(out, set()).update(halves)
        found = [self.tainted[v["b"]] for v in views if v["b"] in self.tainted]
        if not found:
            return
        kinds = set().union(*(kinds for _, kinds in found))
        need(len({id(y) for y, kinds in found if kinds}) < 2, "two ticks' folds meet")
        x = next((y for y, kinds in found if kinds), found[-1][0])
        x.factors += public and any(v["b"] == x.coef for v in views)
        if not public:
            kinds = set()
        if any(v["b"] in x.thetas for v in views) and public:
            return
        whole = public and line.get("dims") == [len(x.A[x.lam])] and views == [{"b": x.lam, "s": [1]}]
        if out.startswith("phi."):
            need(kinds <= {"total"}, "lambda weighs something else")
            if kinds and not any(v["b"] in self.weighed_by for v in views):
                x.offsets += self.to_phi(x.tick, line, self.time)
        elif whole and self.buffers[out]["n"] == 1 and op == "sum" and not line["add"]:
            self.settled.add(out)
            if int(line["scale"]) % PRIME == PRIME // 2:  # the signs' half
                self.halves[out] = {x.lam}
            else:
                self.tainted[out] = x, {"total"}
        else:
            need("total" not in kinds, "lambda weighs something else")
            kinds |= self.tainted.get(out, (0, set()))[1]
            self.tainted[out] = x, kinds
            self.lasting.add(out)
            if out.startswith("theta.") and kinds:
                x.thetas.setdefault(out, None)

    # A claim each on the check sums and the copies

    def label_claims(self, line):
        if not (x := self.ticks[-2].fold if self.ticks[1:] else None):
            return
        n = line["J1"] * line["J2"] * line["R"]
        x.grams[self.time] = line["planes"]["b"], n * line["A"] * ("mix" in line)
        for claim in line["claims"]:
            if (wl := claim["wl"])["b"] in self.tainted and self.tainted[wl["b"]][0] is x:
                need(
                    same(self.value(wl["b"], self.time, x.A, {})[:, wl.get("o", 0) :][:, :32], x.on_lane[0]),
                    "a claim has other weights on lanes",
                )
                labels = self.labels.setdefault(z := claim["z"]["b"], np.full(self.buffers[z]["n"], -1))
                labels[claim["z"].get("o", 0) :][:n] = (len(x.claims) << 32) + np.arange(n)
                x.claims.append(self.time)
                x.entries[self.time] = n - 4 * line["J2"]  # The rest may be padding.

    def move_labels(self, line, out, public):
        """Labels follow row values, and their weights, entry by entry."""
        op, source = line["op"], None
        if op in ("sum", "copy") and len(views := inputs(line)) == 1 and line.get("scale", 1) == 1:
            source = views[0]
        for v in inputs(line) if op != "zero" and self.reads_open else ():
            if (x := self.tainted.get(v["b"], [None])[0]) and v["b"] in x.thetas and v["b"] != out:
                need(v is source, "a claim's weights weigh something else")
                if x.thetas[v["b"]] is None:
                    n = self.buffers[v["b"]]["n"]
                    x.thetas[v["b"]] = SimpleNamespace(time=self.time, met=np.full(n, -2), at=np.full(n, -2), heard=np.full(n, -1))
                    self.named_labels.append((x, v["b"]))
                    self.labels[v["b"]] = -(len(self.named_labels) << 32) - np.arange(self.buffers[v["b"]]["n"])
        if op == "zero" or op == "eq":
            return self.labels.pop(out, None)
        moves = (
            source and source["b"] in self.labels and not any(key in v for key in "lc" for v in (source, line["out"]))
        )
        if moves or out in self.labels:
            labels = self.labels.setdefault(out, np.full(self.buffers[out]["n"], -1))
            places = self.index(line["out"], line["dims"]) + np.zeros(line["dims"], int)
            if not line.get("add"):
                labels[places] = -1
            if moves:
                new = self.labels[source["b"]][self.index(source, line["dims"])] + 0 * places
                need((labels[places][new != -1] == -1).all(), "two claims' weights meet")
                labels[places] = np.where(new != -1, new, labels[places])

    def hear_weights(self, line):
        """The verifier has them as a public operand, or closes a masked one's term with them."""
        for s in line["summands"]:
            for v in (v for v in s["in"] if v["b"] in self.labels and not v.get("secret")):
                on = -self.labels[v["b"]][self.index(v, dims := [d["n"] for d in s["dims"]])]
                on, own = (a.ravel() for a in np.broadcast_arrays(on, places(line, s).reshape(dims)))
                for i in np.unique(on[on > 1] >> 32):
                    x, name = self.named_labels[i - 1]
                    x.thetas[name].heard[on[on >> 32 == i] % 2**32] = own[on >> 32 == i]

    def meet_weights(self, line):
        terms = {}
        for s in line["summands"]:
            dims, views = [d["n"] for d in s["dims"]], s["in"]
            found = [self.labels[v["b"]][self.index(v, dims)].ravel() for v in views if v["b"] in self.labels]
            if any((y < -1).any() for y in found):
                need(len(views) == len(found) == 2 and all(v["pow"] == 1 for v in views), "a claim meets other values")
                on, values = sorted(found, key=np.min)
                for i in np.unique(-on[on < -1] >> 32):
                    x, name = self.named_labels[i - 1]
                    own = -on >> 32 == i
                    need((x.thetas[name].met[-on[own] % 2**32] == -2).all(), "a claim is taken twice")
                    x.thetas[name].met[-on[own] % 2**32] = values[own]
                    x.thetas[name].at[-on[own] % 2**32] = places(line, s)[own]
            if views[0]["b"] in self.unopened and len(views) == 2 and views[1]["pow"] == 1:
                self.open_sheet(
                    views[0], prod(dims), views[1] | {"b": views[0]["b"], "secret": False} == views[0], dims
                )
            if made := self.folded_words.get(views[-1]["b"]):
                terms.setdefault(made["in"][1]["b"], []).append((made, views, dims))
            else:
                need(
                    not any(self.tainted[v["b"]][1] for v in views if v["b"] in self.tainted),
                    "lambda weighs something else",
                )
        for words, found in terms.items():
            self.meet_words(words, found)

    def open_sheet(self, view, n, alike=True, dims=None):
        first, spans = view.get("o", 0), self.under_masks[view["b"]]
        if (
            alike
            and (not dims or self.span(view, dims) == (first, first + n))
            and all(first <= a and b <= first + n for a, b, _ in spans)
        ):
            self.unopened.remove(view["b"])
            self.laid_open.update(name for *_, name in spans)

    def meet_words(self, words, terms):
        """The last tick's check sums and copy are plain words."""
        (x, _), found, known = self.tainted.pop(terms[0][0]["in"][0]["b"]), [], ({}, {})
        for made, (on_place, *on_card, secret), dims in terms:
            on_word, steps = made["in"][0], [*zip(made["in"][0]["s"], made["out"]["s"], made["dims"])]
            [width] = [n for a, b, n in steps if a and not b]
            first = on_word.get("o", 0) + sum(secret.get("o", 0) // b * a for a, b, _ in steps if a and b)
            both = []
            for leaves, memory in zip((x.A, x.B), known):
                get = lambda v: (a := self.value(v["b"], self.time, leaves, memory))[self.cells_of(a, v, dims)]
                own = self.value(on_word["b"], self.time, leaves, memory)[0, first : first + width]
                both.append(
                    (get(on_place), product(map(get, on_card), np.ones(1, int)).reshape(-1, 1), own.reshape(-1, 32))
                )
            found += [both] * (not all(map(same, *both)))
        need(len(found) == 1, "plain words lack their term on the fold, or have two")
        [((place, card, word), (place2, card2, word2))], name = found, self.packs.get(words)
        need(
            same(place, place2)
            and same(card * x.on_card[1], card2 * x.on_card[0])
            and same(word * x.by[: len(word), None] % SMALL * x.on_lane[1], word2 * x.on_lane[0])
            and word.all()
            and len(word) >= min(len(x.by), max(x.tick.R[t] for t, (y, _) in x.tick.copies.items() if y == name) if name != x.tick.Y else len(x.by))
            and all(a.any() for a in found[0][0]),
            "plain words have other weights than u",
        )
        x.paired.add(name)

    def riding(self, tick):
        return {table: copy for table, (copy, _) in tick.copies.items()}

    def close_claims(self, tick):
        """When the next tick's riders have been read."""
        x = tick.fold
        need(all(x.thetas.values()), f"{tick.tag}: a rider's claim isn't taken")
        known, read, rows = ({}, {}), defaultdict(set), defaultdict(set)
        paged = self.region_of or vars(self).get("regions")
        for name, theta in x.thetas.items():
            a, b = (self.value(name, theta.time, *y) for y in zip((x.A, x.B), known))
            live = (a != 0).argmax(0)[None]
            over, under = (np.take_along_axis(y * card % SMALL, live, 0)[0] for y, card in zip((b, a), x.on_card))
            by = over * inverse(under) % SMALL
            need(
                a.any(1).all() and same(a * by % SMALL * x.on_card[1], b * x.on_card[0]) and np.isin(by[a.any(0)], x.by).all(),
                f"{tick.tag}: a rider's claim has other weights than u",
            )
            met, by = theta.met[a.any(0)], by[a.any(0)]
            blank = met == -1
            need(
                (met != -2).all() and (paged or not blank.any()) and (theta.heard == theta.at)[a.any(0)][~blank].all(),
                f"{tick.tag}: a rider's claim is on other values",
            )
            for i in {*met[~blank] >> 32}:
                read[x.claims[i]].update((met[met >> 32 == i] % 2**32).tolist())
                rows[x.grams[x.claims[i]][0]].update(by[met >> 32 == i].tolist())
        riders = {tick.Y, *self.riding(tick).values()}
        need(
            all(
                time in read and (max(read[time]) + 1 == len(read[time]) > x.entries[time] or not paged)
                for time, (name, n) in x.grams.items()
                if name in riders and n
            ),
            f"{tick.tag}: a rider lacks its claim",
        )
        wanted = {tick.Y: len(x.by)} if tick.Y in rows else {}
        for table, copy in self.riding(tick).items():
            wanted[copy] = max(wanted.get(copy, 0), tick.R[table] - self.spent.get(("last rows", table), 0))  # which are 0
        need(
            all(rows[name] >= {*x.by[:n].tolist()} for name, n in wanted.items() if name in rows),
            f"{tick.tag}: a rider leaves out some rows",
        )
        x.paired |= {x.grams[time][0] for time in read}
        x.closed, self.labels = True, {}

    def check_riders(self, tick):
        x = tick.fold
        x.closed or self.close_claims(tick)
        need(
            {tick.Y, *(copy.partition("@")[0] for copy in self.riding(tick).values())} <= x.paired,
            f"{tick.tag}: a rider isn't held to the fold",
        )
        need(
            x.factors and any(x.lam in y for name, y in self.halves.items() if name.startswith("phi.")),
            f"{tick.tag}: the terms on u or the signs' half are lost",
        )
