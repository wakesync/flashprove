# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Samples of a tick's held check sums (spec/PROTOCOL.md, section 7, step 6). Their terms are computed on random numbers, modulo a small prime."""

from functools import reduce
from types import SimpleNamespace

import numpy as np

from plan.audit.common import PRIME, SMALL, named, need, small

RANDOM = np.random.default_rng()


def bits(n):
    return (n - 1).bit_length()


def product(factors, first=1):
    return reduce(lambda a, b: a * b % SMALL, factors, first)


def scale(line):
    return small(line["scale"])


def eq(point, n):
    """On the last axis."""
    out = np.ones((*point.shape[:-1], 1), int)
    for a in range(bits(n)):
        x = point[..., a, None]
        out = np.concatenate([out * (1 - x) % SMALL, out * x % SMALL], -1)
    return out[..., :n]


def at(view, dims):
    return view.get("o", 0) + sum(s * i for s, i in zip(view["s"], np.indices(dims, sparse=True)) if s)


def same(a, b):
    return bool(((a - b) % SMALL == 0).all())


class Samples:
    def fresh(self, name, n):
        own = self.buffers[name]
        return (
            [own["kind"], own["n"], own.get("each", False)] == ["field", n, False]
            and name not in self.weighed_by
            and [(y["op"], "prime" in y) for _, y in self.made(name)] == [("coins", False)]
        )

    def begin_samples(self, line, tick, k, uniform):
        """At "lanes". The points share the toss of the uniform corners."""
        n, sent, told, pads, toss = line["along"], tick.first, line["told"], line["pads"], self.toss_of[uniform]
        blocks, rho = max(tick.blocks) // 2, line["at"]["b"]
        g = [bits(16 - tick.hashed), 2, 1, bits(blocks)]
        z = [name for name, r in self.toss_of.items() if r is toss and name not in (uniform, rho)]
        need(
            n == k + 6
            and len(z) == 1
            and line["at"] == {"b": rho}
            and self.toss_of.get(rho) is toss
            and self.fresh(z[0], n * sum(g))
            and self.fresh(rho, n * k)
            and rho != uniform,
            "samples lack points of their own",
        )
        toss.error += 1.001 / PRIME + 1.001 * (sum(g) + k) ** n / PRIME**2
        need(
            sent.view.keys() == told.keys() == line["r"].keys() == line["coef"].keys() == {"b"}
            and self.buffers[sent.view["b"]]["n"] == sent.n == 4 * n
            and self.buffers[told["b"]]["n"] == k * n
            and not any(self.buffers[x["b"]].get("each") for x in (sent.view, told))
            and len(sent.pads) == 1
            and all(
                self.committed.get(sheet := self.holder.get(x["b"]), time) < time
                and ("opened", sheet) not in self.spent
                for x, time in ((pads, self.time), (sent.pads[0][1], sent.time))
            ),
            "the samples lack values, or masks in an open sheet",
        )
        self.secrets.for_rounds(pads, k * n)
        need(
            line["values"]["b"] not in self.from_masks
            and all(pad or self.from_masks.isdisjoint(named(y | {"out": 0})) for y, pad in sent.made),
            "the samples' values are made of masks",
        )
        self.numbered |= {
            name: RANDOM.integers(SMALL, size=self.buffers[name]["n"]) for name in (sent.view["b"], told["b"])
        }
        parts = np.split(self.number(z[0]).reshape(n, -1), np.cumsum(g)[:-1], 1)
        x = tick.samples = SimpleNamespace(
            line=line, tick=tick, rho=self.number(rho).reshape(n, k), coins=None, on_masks={}, kept=True, waiting=[],
            parts=[eq(*y) for y in zip(parts, (16 - tick.hashed, 3, 2, blocks))], joined=0, offsets=0, left=0, point=None,
        )  # fmt: skip
        self.watched[told["b"]] = x
        self.weighed_by |= {z[0]: (x, True), rho: (x, True)}
        for time, earlier in tick.since:
            time > toss.time and self.pass_on(earlier, time, True)
        tick.since = None

    def number(self, name, before=None):
        """A buffer's entries, as they were before that line."""
        n = self.buffers[name]["n"]
        if name in self.numbered or name in self.toss_of or name in self.left_by:
            need(
                all(time < self.left_by.get(name, 0) or x["op"] == "coins" for time, x in self.made(name)),
                "coins or messages change",
            )
            return self.numbered.setdefault(name, RANDOM.integers(SMALL, size=n))
        need(name in self.open and not self.buffers[name].get("each"), "the samples' weights aren't public")
        made = [x for x in self.made(name) if x[0] < before]
        if (key := (name, made[-1][0] if made else 0)) in self.known:
            return self.known[key]
        out = self.known[key] = RANDOM.integers(SMALL, size=n)
        for time, x in made:
            if x["op"] in ("zero", "const"):
                out[:] = [*map(small, x.get("data", [0]))]
            elif x["op"] == "eq":
                out[x["out"].get("o", 0) :][: x["n"]] = eq(self.number(x["r"]["b"], time)[x["r"].get("o", 0) :], x["n"])
            else:
                self.run_sum(x, out, time)
        return out

    def made(self, name):
        return [(self.made_at[id(x)], x) for x in self.makers.get(name, ())]

    def run_sum(self, x, out, time):
        need(x["op"] in ("sum", "copy"), "the samples' weights are made in an unknown way")
        views, dims = x["in"] if x["op"] == "sum" else [x["in"]], x["dims"]
        need(all({*v} <= {*"bos"} for v in (x["out"], *views)), "the samples' weights depend on the card")
        need(all(self.span(v, dims)[1] <= self.buffers[v["b"]]["n"] for v in views), "a view passes its buffer")
        known = {name: self.number(name, time) for name in {v["b"] for v in views}}
        term = product((known[v["b"]][at(v, dims)] for v in views), scale({"scale": 1} | x))
        summed = tuple(i for i, s in enumerate(x["out"]["s"]) if not s)
        term = np.broadcast_to(term, dims).sum(summed, keepdims=True) % SMALL
        places = at(x["out"], term.shape) + np.zeros(term.shape, int)
        out[places] *= bool(x.get("add"))
        np.add.at(out, places, term)
        out %= SMALL

    def check_unchanged(self, line):
        """The verifier writes no coin or message again that has a number here."""
        op, keys = line["op"], ["out", "told", "answers", "pos", "cols", "maskw"]
        keys += {"send": ["in"], "sumcheck": ["r", "coef"], "lanes": ["r", "coef"]}.get(op, "z" * ("tree" in line))
        need(
            "v" not in line.get("who", "")
            or self.numbered.keys().isdisjoint(named([line.get(key, 0) for key in keys])),
            "coins or messages change",
        )

    def watch_messages(self, line):
        """Once sent, the samples' values are only read, by sums."""
        if self.watched and "v" in line.get("who", ""):
            for name in self.watched.keys() & named(line | {"in": 0} if line["op"] in ("sum", "copy") else line):
                self.watched.pop(name).kept = False

    def follow_samples(self, line):
        """The points, and the coins that join a tick's samples, weigh these and nothing else."""
        op, tick = line["op"], self.ticks and self.ticks[-1]
        x = tick and vars(tick).get("samples")
        if op in ("sumcheck", "lanes"):
            self.left_by |= {line[key]["b"]: self.time for key in ("r", "coef")}
        if op == "sumcheck":
            self.meet_sums(line)
        if op in ("sum", "copy") and "p" in line["who"]:
            views = line["in"] if op == "sum" else [line["in"]]
            for v in (v for v in views if self.random.get(v["b"]) == "proof"):
                self.from_masks.add(v["b"])
                self.touched[v["b"]].append(self.span(v, line["dims"]))
            self.from_masks |= {line["out"]["b"]} if any(v["b"] in self.from_masks for v in views) else set()
        if op in ("buf", "lanes"):
            return op == "buf" or self.pass_on(line | {"at": 0, "values": 0}, self.time)
        if tick and tick.since is not None:
            tick.since.append((self.time, line))
        if x and x.coins is None:
            x.waiting.append((self.time, line))
            if not (op == "sum" and "v" in line["who"] and any(v["b"] == tick.first.view["b"] for v in line["in"])):
                return
            coins = [v["b"] for v in line["in"] if v["b"] in self.coins]
            need(
                len(coins) == 1
                and self.fresh(coins[0], x.line["along"])
                and self.toss_of[coins[0]].time > self.committed.get(tick.u, self.time),
                "the samples have no coins of their own behind root E",
            )
            self.weighed_by[coins[0]], x.coins = (x, True), self.number(coins[0])
            l, j, half, b = x.parts
            x.weights = np.zeros((2, 3, b.shape[1], 16), int)  # on (half, dealing, block, a block's sums)
            x.weights[..., tick.hashed :] = (
                product([half[:, :, None, None, None], j[:, None, :, None, None], b[:, None, None, :, None], l[:, None, None, None]],
                        x.coins[:, None, None, None, None]).sum(0) % SMALL
            )  # fmt: skip
            for time, earlier in x.waiting[:-1]:
                self.pass_on(earlier, time)
            x.waiting = None
        self.pass_on(line, self.time)

    def pass_on(self, line, time, again=False):
        op, public = line["op"], "v" in line.get("who", "")
        for share in self.shares.keys() & (named(line) if public and not again else ()):  # Terms may gather in shares of phi.
            if whole := [line.get(key) for key in ("in", "dims")] == [
                [{"b": share, "s": [1]}],
                [self.buffers[share]["n"]],
            ]:
                whole = line["out"] == {"b": self.shares.pop(share), "s": [0]} and line["scale"] == 1
            need(op == "sum" and line["add"] and (whole or line["out"]["b"] == share), "a share of phi is lost")
        if op not in ("sum", "copy", "eq"):
            return need(
                not public or op == "coins" or not any(self.weighed_by.get(x, (0, 0))[1] for x in named(line)),
                "the samples' coins weigh something else",
            )
        views, out = line["in"] if op == "sum" else [line["in" if op == "copy" else "r"]], line["out"]["b"]
        if public and op != "copy":
            self.summed_up.update(v["b"] for v in views if v["b"].startswith("weights."))
        if not (found := [self.weighed_by[v["b"]] for v in views if v["b"] in self.weighed_by]):
            if public and not again and out.startswith("weights.") and not self.buffers[out].get("each"):
                self.touched[out].append(self.span(line["out"], line.get("dims", ()), line.get("n", 1)))
            return need(not public or out not in self.weighed_by, "the samples' weights change")
        x = found[0][0]
        need(all(y is x for y, _ in found), "two ticks' samples meet")
        for view in (x.line["pads"], x.tick.first.pads[0][1]):  # A pool may begin with these masks.
            if (
                public
                and line.get("add")
                and out.startswith("weights.")
                and out not in self.weighed_by
                and self.buffers[out]["n"] == self.buffers[view["b"]]["n"]
                and line["out"].get("o") == view.get("o")
            ):
                self.on_masks.setdefault(view["b"], out)
        if public and out.startswith("phi."):
            if x.point is not None:
                x.left += self.to_phi(x.tick, line, time)
            elif {v["b"] for v in views} & {x.tick.first.view["b"], x.line["told"]["b"]}:
                x.joined += self.to_phi(x.tick, line, time)
            else:
                x.offsets += self.to_phi(x.tick, line, time)
        elif public and out in self.on_masks.values():
            need(line.get("add") and not self.spent["moved", out], "the samples' masks have other weights")
            self.run_sum(line, x.on_masks.setdefault(out, np.zeros(self.buffers[out]["n"], int)), time)
        else:
            self.weighed_by[out] = x, public or self.weighed_by.get(out, (0, 0))[1]
            self.lasting.add(out)

    def to_phi(self, tick, line, time):
        out, phi = line["out"]["b"], tick.samples.line["phi"]
        need(line.get("add"), "the samples' terms replace others")
        self.shares |= {out: phi["b"]} if phi != {"b": out} else {}
        self.run_sum(line, total := np.zeros(self.buffers[out]["n"], int), time)
        return total.sum()

    def check_held_sums(self, tick, name):
        """The prover's weights on all check sums, as the matrix numbers them."""
        x, on_sum = tick.samples, self.number(name, self.time).reshape(-1, 16)
        need(x.coins is not None, "the samples aren't joined")
        wanted = np.concatenate([x.weights[:, j, : n // 2].reshape(-1, 16) for j, n in enumerate(tick.blocks)])
        need(same(on_sum[:, tick.hashed :], wanted[:, tick.hashed :]), "the held check sums have other weights")
        x.on_hashed, x.on_held = on_sum[:, : tick.hashed].sum() % SMALL, wanted.sum() % SMALL

    def meet_sums(self, line):
        """The sum-check that leaves coef x (the weights on check sums, at its point)."""
        coef = line["coef"].get("o", 0)
        for s in line["summands"]:
            secrets = [v for v in s["in"] if v.get("secret")]
            if x := self.weighed_by.get(secrets[0]["b"], [0])[0]:
                shape, rounds = x.weights.shape, [a for d in s["dims"] for a in range(d["at"], d["at"] + bits(d["n"]))]
                steps = [48 * shape[2], 16 * shape[2], 16, 1]
                need(
                    x.point is None
                    and [v | {"b": 0} for v in s["in"]] == [{"b": 0, "s": steps, "secret": True, "pow": 1}] * 2
                    and [d.keys() - {"at"} == {"n"} and d["n"] for d in s["dims"]] == [*shape]
                    and len({*rounds}) == len(rounds)
                    and "prime" not in line,
                    "the weights on check sums meet other values",
                )
                own = self.number(secrets[0]["b"], self.time).reshape(shape)
                need(same(own[..., x.tick.hashed :], x.weights[..., x.tick.hashed :]), "the held check sums have other weights")
                r, value = self.number(line["r"]["b"])[line["r"].get("o", 0) :], x.weights
                for d in reversed(s["dims"]):
                    value = (value * eq(r[d["at"] :], d["n"]) % SMALL).sum(-1) % SMALL
                x.point = value * self.number(line["coef"]["b"])[coef] % SMALL
            coef += len(secrets)

    def check_samples(self, tick):
        """The weights on what was sent, on its masks, on the offsets and on the matrix."""
        x = tick.samples
        line, coins, (n, k) = x.line, x.coins, x.rho.shape
        need(not self.shares, "a share of phi is lost")
        need(x.point is not None, f"{tick.tag}: the samples aren't held to u")
        need(x.kept and tick.first.kept, f"{tick.tag}: the samples' values are sent or written again")
        on_first = (coins[:, None] * tick.on_corners % SMALL).ravel()
        on_told = (coins * (self.number(line["r"]["b"])[:k, None] - x.rho.T) % SMALL).ravel()
        need(
            same(sum((w * self.number(v["b"]) % SMALL).sum() for v, w in ((tick.first.view, on_first), (line["told"], on_told))), x.joined),
            f"{tick.tag}: the samples aren't joined as they were sent",
        )
        [(masking, pad)], wanted = tick.first.pads, {}
        for view, places, w, reads in (
            (pad, at(pad, masking["dims"]), on_first[at(masking["out"], masking["dims"])], 2),
            (line["pads"], line["pads"].get("o", 0) + np.arange(k * n), on_told, 1),
        ):
            need(
                sum(a <= places.max() and places.min() < b for a, b in self.touched[view["b"]]) == reads,
                f"{tick.tag}: the samples' masks go elsewhere too",
            )
            need(
                np.isin(places, self.picked(*self.spent["held at", view["b"]][1:])).all(),
                f"{tick.tag}: the samples' masks lie in another sheet",
            )
            need(name := self.on_masks.get(view["b"]), f"{tick.tag}: the samples' masks have no weights")
            wanted.setdefault(name, np.zeros(self.buffers[name]["n"], int))[places] = w
            need(
                self.cleared[name] == 1
                and name not in self.summed_up
                and all(b <= places.min() or places.max() < a for a, b in self.touched[name]),
                f"{tick.tag}: the weights of the samples' masks change",
            )
        need(
            wanted.keys() == x.on_masks.keys() and all((wanted[b] == x.on_masks[b]).all() for b in wanted),
            f"{tick.tag}: the samples' masks have other weights",
        )
        need(wanted.keys() <= self.laid_open, f"{tick.tag}: the sheet of the samples' masks isn't opened whole")
        d = -tick.offset * (tick.fold.A[tick.fold.lam].sum() % SMALL) % SMALL
        need(
            same(d * x.on_held, x.offsets) and same(d * x.on_hashed, tick.fold.offsets),
            f"{tick.tag}: the offsets have other weights",
        )
        need(same(x.point, -x.left), f"{tick.tag}: the samples' weights are taken at another point, or on other sums")
