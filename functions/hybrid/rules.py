# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The hybrid function's schedule (FUNCTION.md): ../exact with layers of several kinds.

    python3 -m functions.hybrid.rules PROGRAM SETUP [setting=value ...] [a size]

A layer has the kinds that the text offers there (spec/MIXED.md): mixers (M state space, * attention) and second halves (G gated, as in ../exact; E several experts). It has one tick.
"""

import sys

from functions.exact import rules as exact
from functions.exact.rules import SIZES, Exact, settings
from functions.exact.sites import idle_entry
from functions.hybrid import experts, format, scan
from functions.hybrid.sites import HybridSites
from functions.versions import rules
from plan.function import axes
from plan.program import round_up
from plan.tenants import Tenancy
from statement.choices import fixes

WIDE = exact.WIDE | {
    "idle": True,
    "tenants": True,
    "layers": 48,
    "width": 5120,
    "sources": 8,
    "neurons": 8192,
    "experts": 128,
    "pool": 512,
    "chosen": 22,
    "latent": 1024,
    "picked": 2688,
    "shared": 5376,
    "scan_heads": 128,
    "groups": 8,
    "ends": exact.WIDE["ends"],
}
TOY = exact.TOY | experts.TOY | scan.TOY | {"layers": 3, "heads": 8}  # so that scores have a house
ENGINE = {"weight_running": 5 << 28, "byte_price": 80_000}  # An expert of the first kind fills a row on its card.
READERS = exact.READERS | experts.READERS | scan.READERS
HASHED = " ".join([exact.HASHED, experts.HASHED, scan.HASHED])
ALL = "M*GE"
TAGS = {"*": "attention", "M": "scan", "G": "mlp", "E": "experts"}
TENANTS = {
    name: kind
    for kind, names in zip(
        "*MGE", ("scores q kv o", "scan_z scan_bc scan_x scan_g", "neurons routed_neurons", "shared picked")
    )
    for name in names.split()
}
READ = {
    "*": "q k v",
    "M": "scan_z scan_x scan_bc scan_x_bias scan_bc_bias",
    "G": "gate up routed_gate routed_up",
    "E": "shared_up picked_up",
}  # by tenants' sums


def shared(kinds, letter):
    """Whether a bit picks between this kind and another."""
    return {*("*M" if letter in "*M" else "GE")} <= {*kinds}


def with_kinds(config):
    """The last token starts each text, and the question has room for longer chat forms."""
    ends, guard = config.get("ends"), config.get("safeguard")
    kinds = config.get("kinds") or [ALL] * config["layers"]
    return (
        {"kinds": kinds, "turns": format.turns_of(config)}
        | config
        | {"layers": len(kinds)}
        | ({} if any(shared(x, y) for x in kinds for y in x) else {"tenants": False})
        | ({"ends": {"start": ends["lines"] - 1} | ends} if ends else {})
        | ({} if guard is None else {"safeguard": {"question": 28} | guard})
    )


class Hybrid(scan.Scan, experts.Experts, Exact):
    format, readers, sites_kind = format, READERS, HybridSites

    def __init__(self, config, **settings):
        config = with_kinds(config)
        super().__init__(
            {"hashed": HASHED} | config | {"everywhere": True},
            tenants=config.get("tenants", False),
            **settings,
        )
        assert all(own == "".join(x for x in ALL if x in own) for own in config["kinds"]) and not any(self.alone)
        self.kinds, self.F.bit_weights = config["kinds"], (*self.F.bit_weights, "/tenants", *experts.BITS, *scan.BITS)
        self.experts_axes()
        self.scan_axes()

    def describe(self):
        c = self.config
        self.shape += (
            [c[key] for key in (*experts.TOY, *scan.TOY)]
            + [" ".join(kind or "-" for kind in c["kinds"])]
            + ["tenants"] * bool(c.get("tenants"))
        )
        self.F.program.header["model"] = f"hybrid bf16, framed as {self.shape}" + rules(self.F, "exact", "hybrid")
        assert not fixes(self.F, "whole_widths"), "the mixed function doesn't take this fix"

    def layer(self, x, w, mlp):
        kind = self.kinds[int(self.prefix[5:-1])]
        self.F.wait(w)
        for key, weight in (w | mlp).items():
            self.due[self.wait(key)].append({key: weight})
        self.probe(n := self.norm("1", x, w, kind and self.readers["x"]))
        self.due[self.after(self.readers["x"])] += x.closing * bool(kind)
        mixers = {"*": self.attend, "M": self.scan}
        halves = {
            "G": lambda n, w: self.gated(n, w, {key: mlp[key] for key in super(Hybrid, self).shapes(0)["mlp"]}),
            "E": self.experts,
        }
        if mixers.keys() & kind:
            x = self.added("middle" if halves.keys() & kind else "x", x, n, w, mixers, kind)
        if halves.keys() & kind:
            x = self.added("x", x, self.norm("2", x, w, self.readers["middle"]), w | mlp, halves, kind)
        return x

    def table(self, name, kinds, *args, **more):
        sites = super().table(name, kinds, *args, **more)
        if self.config.get("tenants") and name in TENANTS and shared(self.kinds[int(self.prefix[5:-1])], TENANTS[name]):
            half, side = divmod("*MGE".index(TENANTS[name]), 2)
            sites[0].table.tenancy = Tenancy(2 * int(self.prefix[5:-1]) + half, side, idle_entry(kinds))
        return sites

    def loaded(self, name, shapes):
        if not (self.config.get("tenants") and name.startswith("words")):
            return super().loaded(name, shapes)
        self.F.idle = lambda t: idle_entry([site.kind for site in t.sites])  # for the audit
        self.F.vacant = {
            (f"layer{layer}/{part}/{key}".replace("//", "/"), "all/tenants", 2 * layer + i // 2, i % 2)
            for i, (kind, keys) in enumerate(READ.items())
            for layer in range(len(self.kinds))
            if shared(self.kinds[layer], kind)
            for part, own in (self.shapes(layer) | {"": ["awake"]}).items()
            for key in {*keys.split(), *["awake"] * (not i)} & {*own}
        }
        bit, one = axes(tenant=round_up(2 * len(self.kinds), self.config["cards"]), one=1)
        w = super().loaded(name, shapes | {"all/tenants": (bit, one)})
        if self.F.plan and not self.F.program.once:
            self.F.engine.give_bits(w["all/tenants"])
        return w

    def attend(self, n, w):
        o = self.attention(*self.qkv(n, w))
        return (o * w["o"]).sum(self.H, self.C), {"in": o, "weights": w["o"]}

    def added(self, name, x, n, w, steps, kind):
        S, reads = x, {}
        for letter in (letter for letter in steps if letter in kind):
            with self.F.tag(TAGS[letter]):
                update, more = steps[letter](n, w)
            S, reads = S + update, reads | more
        kind = (
            "normed_stream"
            if "scan_factor" in reads
            else "wide_stream" if "shared_cells" in reads else "long_stream" if "choice" in reads else "stream"
        )
        [site] = self.table(name, [kind], self.D)
        out = self.stored(site, S)
        args = {"site": kind, "parts": [role.removesuffix("weights") for role in reads if role.endswith("weights")]}
        self.F.call("hybrid_add", args, reads | {"stream": x}, site.roles() | {"out": out})
        return out

    def shapes(self, layer):
        kind, (rest, mlp) = self.kinds[layer], super().shapes(layer).values()
        keys = ["gain1", *["gain2"] * bool({*"GE"} & {*kind}), *"qkvo" * ("*" in kind), *["router"] * ("G" in kind)]
        rest, mlp = {key: rest[key] for key in keys} | (self.scan_shapes() if "M" in kind else {}), (
            mlp if "G" in kind else {}
        )
        more = self.experts_shapes() if "E" in kind else ({}, {})
        return {"rest": rest | more[0], "mlp": mlp | more[1]}

    def wait(self, key):
        return (experts.WAITS | scan.WAITS).get(key, super().wait(key))

    def words_of(self, layer, words):
        kind = self.kinds[layer]
        keys = [
            "numbers1",
            *["numbers2"] * bool({*"GE"} & {*kind}),
            *["turn_q", "turn_k", "sources", *words.keys() & {"awake"}] * ("*" in kind),
        ]
        return (
            {key: words[key] for key in keys}
            | (self.scan_words() if "M" in kind else {})
            | (self.experts_words() if "E" in kind else {})
        )

    def by_layer(self):
        kinds = [sum(1 << ALL.index(x) for x in own) for own in self.kinds]
        return {"kinds": kinds * ({*self.kinds} != {ALL})}

    def ends(self):
        ends = super().ends()
        words, sizes = self.F.lineup.split(" "), [str(self.config[key]) for key in (*experts.TOY, *scan.TOY)]
        self.F.lineup = " ".join(["hybrid", *words[1:8], *sizes, *words[8:]])
        return ends


def planner(config, size="25MB", kind=Hybrid):
    engine = ({} if config.get("toy") else ENGINE) | config.get("engine", {})
    return exact.planner(config | {"engine": engine}, size, kind, TOY)


if __name__ == "__main__":
    F = planner(WIDE | settings(sys.argv[3:]), *SIZES.keys() & sys.argv).run()
    F.finish(sys.argv[1], setup=sys.argv[2])
    print(F.report())
