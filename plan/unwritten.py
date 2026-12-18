# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Finds reads of entries that no earlier line of the prover wrote, card by card, in buffers of any kind and size.
spec/MACHINE.md gives each line's runs. A call's outputs count as wholly written, and weights on masks as unwritten until they are cleared.
Tenants of either side are left out in turn.

python3 -m plan.unwritten PROGRAM
"""

import json
import sys
from math import prod

import numpy as np

FAR = 1 << 62
NO_BUFFERS = "tag", "op", "who", "data", "args", "name", "cuts", "s", "dims", "forms", "coefs", "phi", "cols", "outs", "maskw"


def lg(n):
    return (n - 1).bit_length()


def names(x):
    if isinstance(x, dict):
        x = [y for key, y in x.items() if key not in NO_BUFFERS]
    return {name for y in x for name in names(y)} if isinstance(x, list) else {x}


def runs(v, dims):
    """The starts and ends of the runs that a view names, if they aren't too many."""
    steps = sorted((abs(t), n) for t, n in zip(v["s"], dims) if t and n > 1)
    starts, length = np.array([v.get("o", 0) + sum(t * (n - 1) for t, n in zip(v["s"], dims) if t < 0)]), 1
    while steps and steps[0][0] <= length:
        t, n = steps.pop(0)
        length += t * (n - 1)
    if prod(n for _, n in steps) <= 1 << 21:
        for t, n in steps:
            starts = np.add.outer(np.arange(n) * t, starts).ravel()
        starts.sort()
        return starts, starts + length


def merged(starts, ends):
    new = starts[1:] > ends[:-1]
    return starts[np.append(True, new)[: len(starts)]], ends[np.append(new, True)[: len(ends)]]


def without(holes, starts, ends):
    cuts = np.unique(np.concatenate([*holes, starts, ends]))
    inside = lambda a, b: np.append(a, FAR)[np.searchsorted(b, cuts[:-1], "right")] <= cuts[:-1]
    keep = inside(*holes) & ~inside(*merged(starts, ends))
    return merged(cuts[:-1][keep], cuts[1:][keep])


class Holes:
    def __init__(self, cards):
        self.cards, self.buffers, self.holes, self.found = cards, {}, {}, []

    def fault(self, kind, *more):
        self.found.append(" ".join(map(str, (f"{kind}:", self.line["op"], self.line["tag"], *more))))

    def view(self, v, dims, write=False):
        "l" in v and self.view(v["l"], dims)
        self.followed.add(v["b"])
        if (b := v["b"]) not in self.holes or 0 in dims:
            return
        if "l" in v or not (found := runs(v, dims)):
            return self.fault("a view that isn't followed meets a buffer with holes", v)
        if write and self.buffers[b]["each"] and v.get("c") and len(self.holes[b]) == 1:
            self.holes[b] *= self.cards
        holes = self.holes[b]
        for k in range(self.cards if v.get("c") else len(holes)):
            (starts, ends), (low, high) = (x + k * v.get("c", 0) for x in found), holes[k % len(holes)]
            if write:
                holes[k % len(holes)] = without((low, high), starts, ends)
            elif (np.append(low, FAR)[np.searchsorted(high, starts, "right")] < ends).any():
                return self.fault("a read of unwritten entries", v, dims, "card", k, "from", low[0])
        if not any(len(low) for low, _ in holes):
            del self.holes[b]

    def read(self, v, n=None, write=False):
        v = {"b": v} if isinstance(v, str) else v
        if v["b"] in self.holes:
            most = self.buffers[v["b"]]["n"] - v.get("o", 0) - (self.cards - 1) * v.get("c", 0)
            self.view(v | {"s": [1]}, [min(n or FAR, most)], write)

    def write(self, v, n=None):
        self.read(v, n, True)

    def parts(self, x):
        for p in x["parts"]:
            for q in p.get("blocks", [p | {"s": [p.get("stride"), 1], "dims": [p["rows"], p.get("len")]}]):
                self.view(q, q["dims"])
        rows = sum(p["rows"] for p in x["parts"])
        if "tail" in x and x["op"] != "foldrows":
            self.read(x["tail"], x["tails"] * x.get("rows", rows))
        return rows

    def step(self, x):
        """Operands whose runs aren't followed must be whole. Some are the verifier's alone."""
        self.line, self.followed = x, set()
        self.follow(x)
        if odd := self.holes.keys() & names(x) - self.followed:
            self.fault("a line names a buffer with holes", odd)

    def follow(self, x):
        op, n, cards = x["op"], x.get("n"), self.cards
        read = lambda x=x, /, **runs: [
            self.read(x[key.strip("_")], n) for key, n in runs.items() if key.strip("_") in x
        ]
        write = lambda x=x, /, **runs: [self.write(x[key], n) for key, n in runs.items() if key in x]
        table = lambda t: t["J1"] * t["A"] * t["J2"] * t["R"]
        match op:
            case "sum" | "copy" | "index" | "power":
                ins = x["in"] * bool(x.get("scale", 1)) if op in ("sum", "index") else [x.get("base", x["in"]), x["in"]]
                for v in ins + [x["out"]] * bool(x.get("add")):
                    self.view(v.get("view", v), x["dims"])
                self.view(x["out"], x["dims"], True)
            case "sumcheck":
                for summand in x["summands"]:
                    for v in summand["in"]:
                        self.view(v, [d["n"] for d in summand["dims"]])
                secret = sum(bool(v.get("secret")) for summand in x["summands"] for v in summand["in"])
                write(r=x["rounds"], coef=secret + ("prime" in x))
            case "lanes":
                for t in x["tables"]:
                    read(t, planes=table(t), k=2, omega=t["J1"] * t["J2"], v=1 if t.get("mix") else 32 * t["A"])
                    for claim in t.get("claims", ()):
                        read(claim, wa=t["A"], wl=32)
                k, along = 5 + lg(cards // x.get("sides", 1)), x.get("along", 0)
                read(values=along << k, at=along * k)
                write(out=x.get("sides", 1) * x["numbers"] // cards, r=k, coef=1, told=along * k)
            case "send":
                read(in_=n)
            case "tie" | "save":
                read(in_=2 * x.get("total", 0))
            case "batch":
                read(masks=x["count"], verdicts=x["count"])
            case "receipts":
                read(in_=3 * x["count"])
            case "commit":
                rows = self.parts(x)
                write(leaves=None, z=None), "keep" in x or write(answers=x.get("points", 2) * rows)
            case "open":
                "parts" in x and self.parts(x)
                write(pos=None)
            case "evaluate":
                write(answers=2 * self.parts(x))
            case "foldrows":
                self.parts(x), x["add"] and read(out=2 * n // cards), write(out=2 * n // cards)
            case "early":
                self.parts(x), read(out=1, rest=None)
            case "deal" | "lay":
                self.parts(x), write(out=None)
            case "given":
                write(z=2, answers=2 * x["rows"])
            case "bitcommit" | "bitopen" | "bitfold":
                for root in x.get("roots", [x]):
                    [*map(self.read, root["pieces"])]
                    op == "bitfold" and write(root, out=None, weights=None)
            case "bitend":
                read(out=None, weights=None)
            case "foldcommit" | "foldopen":
                for tree in x.get("trees", [x]):
                    read(tree, in_=tree["count"], tail=768 // cards)
            case "call":
                outs = [x["bufs"][role] for role in x.get("writes", ())]
                [*map(self.write, outs + [c["codes"] for c in x.get("coded", {}).values()])]
            case "layout":
                write(out=None, depth=None, parent=None, last=None)
            case "handover":
                write(x=None, cells=None)
            case "values" | "formula":
                read(planes=x["places"] * x["R"]), write(out=32 * x["places"] * x["slots"])
            case "gram":
                read(planes=table(x))
                chunks = x["J1"] * x["J2"]
                write(L=chunks * (160 * -(-x["R"] // 16) * 16 if "period" in x else x["R"] * 128))
                for claim in x["claims"]:
                    read(claim, wa=x["A"], wl=32), write(claim, z=chunks * x["R"])
            case "sums":
                for t in x["tables"]:
                    read(t, planes=t["places"] * t["R"]), write(t, G=t["R"] ** 2)
                write(out=None, held=None)
            case "bitproduct":
                for t in x["tables"]:
                    read(t, planes=None), write(t, L=None)
                write(out=None)
            case "powers":
                read(w=x["t"]), self.read(x.get("x") or x["pos"], x["t"])
                x["add"] and read(out=x["len"]), write(out=x["len"])
            case "divide":
                read(in_=x["count"] * n), write(out=x["count"] * x["width"], rest=x["count"])
            case "count":
                read(in_=n, values=x["m"], out=x["m"])
            case "bitsum" | "subsets" | "ring":
                read(out=864 if op == "ring" else 128 * 128, in_=x["rows"] * (128 if op == "bitsum" else x["len"]))
            case "digitfold":
                read(out=64, a=x["rows"], b=x["len"], in_=x["rows"] * x["len"]), write(sums=64 * x["len"])
            case "limbsums":
                weights, out = (x["rows"], 4 * x["len"])[:: 1 if x.get("down") else -1]
                read(in_=x["rows"] * x["len"], w=weights), write(out=out)
            case "digitsum":
                read(in_=32 * x["A"] * x["chunks"]), write(out=22 * x["chunks"])
            case "advice":
                [read(section, in_=None) for section in x["sections"]], write(out=None)
            case "gather":
                [(read(t, in_=1), write(t, sums=None)) for t in x["terms"]], write(out=127)
            case "lanefolds":
                read(planes=table(x)), write(out=32 * x["A"] * x.get("folds", 1))
            case "raise":
                read(in_=x["chunks"] * 160 * -(-x["R"] // 16) * 16), write(out=x["chunks"] * 192)
            case "transpose":
                read(zeta=1), write(out=x["places"][0] // cards, constant=1)
            case "hot":
                read(in_=n), self.view(x["out"] | {"s": [x["stride"], 1]}, [1 << x["bits"], n], True)
            case "trees":
                self.trees(x)
            case "restsums":
                read(rest=None, w=1), write(out=16 * self.buffers[x["rest"]["b"]]["n"] * (x["by"] == "entry"))
            case "eq":
                read(r=lg(n)), write(out=n)
            case "spread" | "products":
                read(in_=n * x.get("run", cards)), write(out=n)
            case "binary" | "unpack" | "spell" | "lift" | "recast" | "pick":
                read(in_=n), write(out=n * dict(binary=x.get("width"), unpack=128, recast=4).get(op, 1))
            case "tobits" | "limbs" | "scatter":
                read(in_=n), write(out=x["len"] if op == "scatter" else None)
            case "weigh" | "bitweights" | "words" | "unroll" | "exponents":
                write(out=n and n * (2 if op == "exponents" else 1))
            case _:
                [*map(self.write, out if isinstance(out := x.get("out", []), list) else [out])], write(constant=1)

    def trees(self, x):
        (first, *more), rows, width, pages = x["out"], x["rows"], x["width"], x["pages"]
        self.read(x["in"], x["size"] * pages), self.read(x["wires"], x["lines"] * width)
        if x.get("top"):
            return self.write(first, pages * width)
        self.view(first | {"s": [rows * width, 1]}, [pages, x["lines"] * width], True)
        self.read(first, pages * rows * width)
        for v in more:
            rows = rows // 2 + (rows // 2 % 2 and rows // 2 > 1)
            self.write(v, pages * rows * width)


def faults(path):
    found, met = but_for(path, ":0")
    return found or met and but_for(path, ":1")[0]


def but_for(path, side):
    """Also whether there are tenants."""
    lines, met, lives = map(json.loads, open(path)), "", lambda x: not x.get("tenant", "").endswith(side)
    holes = Holes(next(lines)["cards"])
    for x in lines:
        if x["op"] == "buf":
            holes.buffers[x["name"]] = x
            if x.get("n"):
                holes.holes[x["name"]] = [(np.array([0]), np.array([x["n"]]))]
        elif "p" in x["who"] and lives(x):
            holes.step(x | dict(houses=0, tables=[*filter(lives, x["tables"])]) if x["op"] in ("sums", "lanes") else x)
        met = x.get("tenant", met)
    return "\n".join(holes.found[:3]), met


if __name__ == "__main__":
    print(found := faults(sys.argv[1]))
    sys.exit(bool(found))
