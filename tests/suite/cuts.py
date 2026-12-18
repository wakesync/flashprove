# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Single large lines of a full-size program, at their own sizes a card: the GPU prover must write the CPU prover's bytes.

    python3 tests/suite/cuts.py cpu|cards PROGRAM DIR      cpu makes only the CPU's part, which DIR keeps

Of each kind and shape it takes the largest line that HOURS of a core (7, for all) and MEMORY (100 GB) allow, and of long lines also single summands, tables and parts, or their last rows.
Inputs are the largest, the least and mixed values. A line runs on one card (two for two sides), and on all if cards meet in it. Forms of coded tables are cut to one plane.
The cards run as usual, and one line at a time with four cards to a GPU. Lines that read secret streams need the test keys, so they stand in toy programs.
"""

import json
import os
import random
import sys
import threading
import time
from bisect import bisect_left
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import count
from math import prod
from pathlib import Path

import numpy as np

import gpus
from toys import CPU, anew, digest, kept, run
from cpu.diff import read

side, source, top = sys.argv[1:] if len(sys.argv) == 4 else sys.exit(__doc__)
HOURS, GB = (float(os.environ.get(*x)) for x in dict(HOURS=7, MEMORY=100).items())
P, BLOCK, LARGE, CARD = 2**128 - 9 * 2**32 + 1, 2**20, 2**18, 56e9
BLOCKS = dict(largest=[0], least=[1], mixed=range(16), noise=range(8, 16), few=range(2, 16))  # of a file of values
EDGES = dict(  # bytes of an entry, the bound of noise, and the largest, the least and other values
    field=(16, P, P - 1, 0, 1, P // 2),
    residue=(16, 2**125, 2**125 - 1, 0, 1),
    short=(16, 2**90, 2**90 - 1, P - 2**90 + 1, 0),
    g127=(16, 2**127 - 1, 2**127 - 2, 0, 1),
    bf16=(2, 0x7F80, 0x7F7F, 0xFF7F, 0xAB80, 0x407F, 0x3F80, 0x8001, 0x80, 1, 0),
    int=(1, 256, 127, 128, 0, 255),
    bit=(1, 2, 1, 0),
    bits=(2, 2**16, 2**16 - 2, 0),  # A row of drawn bits has a 0.
    byte=(1, 256, 255, 0),
)
OUT = dict(commit="tree z answers", open="pos", bitcommit="tree", bitfold="tree maskw out weights", bitopen="weights", layout="out depth parent last")
OUT |= dict(given="z answers", gram="L z", handover="cells") | dict.fromkeys(("sumcheck", "lanes", "bitend"), "r coef maskw out told weights")
OUT |= dict.fromkeys(("sums", "digitfold", "bitproduct", "transpose", "early", "divide", "gather"), "out G held sums L constant rest")
OTHER = "op who tag name args writes data key keep stack part phi cols late clear".split()
SHOWN = "add sparse signed down folds period inner run sides points woven drop block steep last degree slopes pow secret across share bits factors hashed".split()
PIECES = dict(sumcheck="summands", lanes="tables", sums="tables", bitproduct="tables", foldrows="parts")
MEETING = "open bitopen spread transpose planes forward scatter".split()
words = lambda j: j["J1"] * j["A"] * j["J2"] * j["R"]
above = lambda n: 1 << (n - 1).bit_length()
rows = lambda j: sum(x["rows"] * (x["len"] + j.get("tails", 0)) for x in j["parts"])
slots = lambda j: lines[writers[j["matrix"]][0]]["slots"]
had = lambda s, v: prod(2 ** d["bits"] if "bits" in d else above(d["n"]) for d, x in zip(s["dims"], v["s"]) if x)
WORK = dict(  # a card's entries, and the CPU's ns and bytes for each
    sum=lambda j: (prod(j["dims"]), 40 + 30 * len(j["in"]), 16 * any(x["b"] == j["out"]["b"] for x in j["in"])),
    copy=lambda j: (prod(j["dims"]), 30, 16 * (j["in"]["b"] == j["out"]["b"])),
    index=lambda j: (prod(j["dims"]), 30, 16),
    sumcheck=lambda j: (sum(had(s, v) for s in j["summands"] for v in s["in"]), 200 + 6000 * any("slopes" in s for s in j["summands"]), 24),
    lanes=lambda j: (sum(above(32 * words(x) // x["R"]) for x in j["tables"]), 1200, 64),
    sums=lambda j: (slots(j) * j["rows"], 900, 2),
    gram=lambda j: (words(j), 150 * len(j["claims"]) + 250 * ("psi" in j), 0),
    bitproduct=lambda j: (sum(map(words, j["tables"])), 1000, 0),
    lanefolds=lambda j: (words(j) * j.get("folds", 1), 100, 0),
    values=lambda j: (32 * j["places"] * j["slots"], 10 + 3 * j["width"], 0),
    formula=lambda j: (32 * j["places"] * j["slots"], 10 + 5 * j["width"], 0),
    ring=lambda j: (j["rows"] * j["len"], 300, 0),
    subsets=lambda j: (j["rows"] * j["len"], 150, 0),
    digitfold=lambda j: (j["rows"] * j["len"], 200, 0),
    limbsums=lambda j: (j["rows"] * j["len"], 50, 0),
    products=lambda j: (j["n"] * j["run"], 80, 16),
    limbs=lambda j: (bufs[j["out"]]["n"], 60, 16),
    powers=lambda j: (j["len"] * j["t"], 25, 0),
    foldrows=lambda j: (rows(j), 250, 20),
    lay=lambda j: (rows(j), 100, 40),
    bitsum=lambda j: (128 * j["rows"], 600, 16),
    digitsum=lambda j: (32 * j["chunks"] * j["A"], 100, 0),
    advice=lambda j: (bufs[j["out"]]["n"], 100, 0),
    windows=lambda j: (128 * bufs[j["out"]]["n"], 20, 0),
    random=lambda j: (bufs[j["out"]]["n"], 200, 0),
    parities=lambda j: (j["places"] * j["R"], 100, 0),
    weigh=lambda j: (8 * j["n"] * j["len"], 5, 0),
    binary=lambda j: (j["n"] * j["width"], 20, 0),
    hot=lambda j: (j["n"] << j["bits"], 30, 0),
    open=lambda j: (j["n"] * j["rows"] // (header["cards"] if j.get("woven") else 1), 600, 50),
    bitopen=lambda j: (64 * j["n"] // header["cards"], 150, 20),
    **dict.fromkeys(("transpose", "planes", "forward"), lambda j: (slots(j), 1000 * j.get("count", 1), 40)),
    **dict.fromkeys(("eq", "spell", "pick", "unroll", "scatter"), lambda j: (j["n"], 100, 32)),
    **dict.fromkeys(("bitweights", "tobits", "spread"), lambda j: (128 * j["n"], 20, 0)),
    **{"raise": lambda j: (1920 * j["chunks"] * j["R"], 50, 0)},
)


def named(x, key=None):
    """The buffers in a line, each with the key under which it stands."""
    if type(x) is dict:
        return [y for k, v in x.items() if k not in OTHER and k != "islands" for y in named(v, key if k == "b" else k)]
    return [y for v in x for y in named(v, key)] if type(x) is list else [(key, x)] * (x in bufs)


def renamed(x, name):
    if type(x) is dict:
        return {k: v if k in OTHER else renamed(v, name) for k, v in x.items() if k not in OTHER[-4:]}
    return [renamed(v, name) for v in x] if type(x) is list else name(x) if x in bufs else x


def kind(x):
    if type(x) is dict:
        strides = [min(y, 2) if y > 0 else -bool(y) for y in x.get("s", [])]
        rest = {k: v if k in SHOWN and type(v) is not dict else kind(v) for k, v in x.items() if k not in (*OTHER, "o", "dims", "cuts", "terms", "islands")}
        return str((strides, sorted(rest.items())))
    if type(x) is list:
        return sorted({*map(str, map(kind, x))})
    return x in bufs and [*map(bufs[x].get, ("kind", "digits", "bf16", "each")), coded.get(x, {}).get("part"), x in lazy]


def size(b):
    return b.get("n", 0) * (2 if "bf16" in b else b.get("digits") or dict(raw=1, planes=4, list=4).get(b["kind"], 16))


def ends(j):
    """A long sum or single summand, on ever fewer of its last rows."""
    x = j["summands"][0] if len(j.get("summands", "")) == 1 else j
    if j["op"] in ("sum", "sumcheck") and "dims" in x and WORK[j["op"]](j)[0] > 64 * LARGE:
        i, n = next((i, n) for i, d in enumerate(x["dims"]) if (n := d if x is j else d["n"]) > 1)
        moved = lambda v: v | {"o": v.get("o", 0) + 3 * n // 4 * v["s"][i]} | {k: moved(v[k]) for k in v.keys() & {"l"}}
        y = x | {"in": [*map(moved, x["in"])], "dims": [*x["dims"]]}
        y["dims"][i] = n - 3 * n // 4 if x is j else dict(n=n - 3 * n // 4, at=x["dims"][i]["at"])
        yield (y := y | {"out": moved(x["out"])} if x is j else j | {"summands": [y]})
        yield from ends(y)


def forms(j):
    """The line and its pieces, on few cards and on all."""
    op, cards, few = j["op"], header["cards"], j.get("sides", 1 + ("upper" in j))
    varies = lambda v: bufs[v["b"]].get("each") or v.get("c") or "l" in v and varies(v["l"])
    for x in j.get("tables", ()):
        x |= {"forms": [[int(k == i % len(y)) for k in range(len(y))] for i, y in enumerate(x["forms"])]} if "forms" in x else {}
    some = [j] + [j | {PIECES[op]: [y | {k: 0 for k in y.keys() & {"first"}}]} | {k: y["R"] for k in j.keys() & {"rows"}} for y in j.get(PIECES.get(op), [])]
    for x in some + [y for x in some for y in ends(x)]:
        if op in (*MEETING, "sumcheck", "lanes", "foldrows") or x.keys() & {"woven", "share"} or "dims" in x and not varies(x["out"]) and any(varies(y.get("view", y)) for y in [*[x["in"], [x["in"]]][op == "copy"]]):
            yield x, cards
        if op == "sumcheck":
            end = lambda d: d["at"] + d.get("bits", (d["n"] - 1).bit_length())
            k = max(x["rounds"] + 1 - cards.bit_length(), *(end(d) for s in x["summands"] for d in s["dims"]), 6)
            degree = lambda s: sum(v["pow"] * (2 if v["secret"] else any(y and end(d) == k for d, y in zip(s["dims"], v["s"]))) for v in s["in"]) + all(end(d) < k for d in s["dims"])
            x = x | {"rounds": k} | {key: max(x[key], *map(degree, x["summands"])) for key in x.keys() & {"last"}}
        if op == "foldrows" and x.get("across"):
            yield x | {"n": x["n"] // cards}, 1
        elif op not in (*MEETING, "foldrows") and few < cards:
            yield x, few


def fits(j):
    used = [x for _, x in named(j)]
    return not ("keep" in j or j.get("lazy") or any("units" in bufs[x] or "steps" not in coded.get(x, "steps") for x in used))


class Cut:
    def __init__(self, at, j, cards):
        self.at, self.j, self.cards, (n, ns, more) = at, j, cards, WORK[j["op"]](j)
        used = {y for _, x in named(j) for y in [x, *(z for _, z in named(lazy.get(x) or coded.get(x)))]}
        self.card = sum(size(bufs[x]) for x in used)
        held = [size(bufs[x]) * (cards if bufs[x].get("each") else 1) for x in used]
        self.entries, self.bytes = n, sum(held) + max(*held, more * n * cards)
        self.seconds = (n * ns * cards * (1.5 if "prime" in j else 1) + 16 * sum(held) + sum(prod(WORK["values"](lazy[x])[:2]) for x in used & lazy.keys())) / 1e9
        self.keyed = j["op"] in ("random", "lanes", "open") or any(bufs[x]["kind"] in ("matrix", "ext") for x in used)
        self.group = cards, self.keyed, j["op"] in ("sumcheck", "lanes", "open", "bitopen")  # These send.


class Program:
    """The CPU proves each part by itself, with the others' lines struck out. Only the last part sends."""

    def __init__(self, folder, parts):
        self.folder, self.parts, (self.cards, self.toy, _) = folder, parts, parts[0][0][0].group
        self.lines, self.padding, self.files, self.ends, self.done = [], {}, {}, [], set()
        for number, (cut, self.mode) in enumerate(sum(parts, [])):
            self.name = lambda x: "prime" if x in primes else f"{x.replace(' ', '_')}~{number}"
            self.top = cut.j
            self.put(j := cut.j, cut.at)
            if "share" in j:  # A card makes only its own run.
                first, whole = j["share"] * (j["share"] is not True), self.name(j["out"]["b"])
                self.lines.append(dict(op="buf", name=f"run~{number}", kind="field", n=(n := (j["len"] - first) // self.cards), each=True))
                self.op("copy", dims=[n], out=dict(b=f"run~{number}", s=[1]), **{"in": dict(b=whole, o=j["out"].get("o", 0) + first, c=n, s=[1])})
                self.done.remove(whole)
            self.ends.append(len(self.lines))
        head = dict(format=4, name="cuts", cards=self.cards, toy=self.toy, config=dict(padding=self.padding))
        self.lines = [(json.dumps(x) + "\n", x.get("op", "buf") in ("buf", "work", "prime")) for x in (head, *self.lines)]

    def op(self, op, **keys):
        self.lines.append(dict(op=op, who="p", tag="") | keys)

    def call(self, name, out, more={}, **args):
        self.op("call", name=name, args=args, bufs={"out": out}, writes=["out"], **more)

    def put(self, j, at):
        for key, x in sorted(named(j), key=lambda x: x[1] not in primes):
            self.give(key, x, j, at)
        "first" not in j or self.op("work", bits=0)
        self.lines.append(renamed(j, self.name))

    def give(self, key, x, j, at):
        """Declares a buffer, and fills it."""
        if (name := self.name(x)) in self.done:
            return
        b, op, late = bufs[x], j["op"], "prime" in j
        b = b | {"n": b["n"] * header["cards"] // self.cards} if (op, key) == ("lanes", "out") else b
        b = b | {"n": -(-b["n"] // 4096) * 4096} if b["kind"] == "field" and size(b) > BLOCK and b["n"] % 32 else b
        self.done.add(name), self.lines.append(b | {"name": name})
        earlier = [(lines[i], i) for i in writers[x][: bisect_left(writers[x], at)]]
        ops = {y["op"] for y, _ in earlier}
        if b["kind"] == "list" and not ops <= {"const", "index", "copy", "unroll", "zero", "coinbits"}:
            bound = dict(powers=j.get("n"), scatter=j.get("len"), pick=2**32, hot=2**32).get(op) or earlier[0][0].get("args", {"size": 1}).get("size", 2)
            self.call("noise", name, seed=len(self.lines), bound=bound)
        elif b["kind"] in ("list", "tree", "matrix") or x in lazy or ops in ({"const"}, {"prime"}, {"zero"}) or ops == {"bytes"} and j is not self.top:
            b["kind"] != "list" or ops == {"const"} or self.op("zero", out=name)
            for y, i in earlier:
                self.put(y | {"roots": [z for z in y["roots"] if z["tree"] == x]} if "roots" in y else y, i)
        elif b["kind"] == "ext":
            self.op("random", out=name, label=len(self.lines), key="proof")
        elif "whole" in b:
            self.call("noise", name, seed=len(self.lines), width=8)
        elif late and b["kind"] == "field" and self.mode == "largest":
            self.op("sum", dims=[b["n"]], out=dict(b=name, s=[1]), scale=-1, add=False, prime="prime", **{"in": []})
        elif x in coded or key == "codes":
            c = coded.get(x) or dict(j, part="codes")
            self.files[file := f"{c['part']}.{'.'.join(map(str, c['steps']))}"] = c
            self.give("codes", c["codes"], c | {"op": ""}, 0)
            self.fetch(b, name, file, self.mode, 32 << (key == "codes"), renamed(c, self.name))
        elif size(b):
            sort = "bf16" if "bf16" in b else "bit" if (key, b["kind"]) == ("mix", "int") else b["kind"] if b["kind"] in EDGES else "byte"
            if sort == "field":
                sort = "short" if op == "bitsum" else "residue" if late or op in ("spell", "digitsum", "advice", "limbs") else sort
            plain = (self.mode == "least" or self.mode == "mixed" and size(b) <= BLOCK) and sort in ("field", "residue", "g127") or b["kind"] == "bits" and op in ("bitproduct", "bitfold")
            self.files[sort] = None
            self.fetch(b, name, sort, "noise" if plain else self.mode, EDGES[sort][0])
            if (op, key) == ("raise", "in") and (spare := -j["R"] % 16):  # These rows are 0.
                self.lines.append(b | dict(name="zero" + name, n=1)), self.op("zero", out="zero" + name)
                self.op("copy", dims=[160 * j["chunks"], spare], out=j["in"] | dict(b=name, o=j["in"].get("o", 0) + j["R"], s=[j["R"] + spare, 1]), **{"in": dict(b="zero" + name, s=[0, 0])})

    def fetch(self, b, name, file, mode, unit, code=None):
        """Lays blocks of the file side by side. The cards get only the codes of a coded buffer, whose file has its blocks for each digit."""
        digits, draw = 1 if "bf16" in b else b.get("digits", 1), random.Random(code["codes"] if code else name)
        units = size(b) // digits // unit
        n = next(x for x in count(-(-units * (64 if code else unit) // BLOCK)) if units % x == 0)
        line, blocks = units // n * unit, draw.choices(BLOCKS["few" if (mode, n) == ("mixed", 1) else mode], k=n * (self.cards if b.get("each") else 1) * (1 if code else digits))
        at = 0 if code else draw.randrange(0, BLOCK - line + 1, 16)
        blocks = [16 * d + x for d in range(digits if code else 1) for x in blocks]
        self.padding[name] = dict(file=file, own=[1, line], room=[1, line], at=at, gap=BLOCK - line, blocks=blocks)
        for call in "fetch", "await":
            self.call(call, name, {"coded": {"out": code}} if code and b["kind"] == "int" else {}, file=name)

    def prove(self, prover, at, text, *words, **more):
        (at / "program").write_text(text)
        words = (y for x in words for y in ([f"--{x}", at / x] if x[0] != "-" else x.split()))
        run(prover, at / "program", at / "proof", "--weights", top / "values", *["--test-keys"] * self.toy, *words, **more)

    def cpu(self, k, running={}, turn=threading.Lock()):
        a, b = (sum(map(len, self.parts[:x])) for x in (k, k + 1))
        text = "".join(x if stays or [0, *self.ends][a] < i <= self.ends[b - 1] else '{"op": "", "who": "v"}\n' for i, (x, stays) in enumerate(self.lines))

        def make(at):
            def need():
                """The memory for the lines that the trace lacks so far."""
                done = int(([b"0", *(at / "trace").read_bytes().split(b"\n")][-2] + b" ").split()[0]) if need in running else 0
                return max([0, *(x.bytes for (x, _), end in zip(self.parts[k], self.ends[a:b]) if end >= done)])

            (at / "trace").touch(0o600)
            large = need() > GB * 1e8  # Such parts have their own share, or they would come last.
            while need not in running:
                with turn:
                    room = GB * (7e8 if large else 3e8) - sum(x() for x, y in running.items() if y == large)
                    running.update({need: large} if need() <= room and len(running) <= len(os.sched_getaffinity(0)) // 2 else {})
                time.sleep(1)
            try:
                self.prove(CPU, at, text, "trace", "last-sums", env=os.environ | {"OMP_NUM_THREADS": str(6 + self.cards), "OMP_WAIT_POLICY": "passive"})
            finally:
                with turn:
                    del running[need]

        kept(self.folder / str(k), make, text, *map(files.get, self.files), *sorted(CPU.parent.rglob("*.cpp")), *sorted(CPU.parent.rglob("*.h")))

    def compare(self, record):
        held, at = -(-self.cards // 4) if record == "trace" else self.cards, anew(self.folder / record)
        try:
            self.prove(gpus.__file__, at, "".join(x for x, _ in self.lines), record, f"--gpus {held} --binary-runs 3")
        except SystemExit as why:
            return [str(why)]
        cpu = {x: y for k, _ in enumerate(self.parts) for x, y in read(self.folder / str(k) / record).items()}
        own, (proof, other) = read(at / record), ((x / "proof").read_bytes() for x in (self.folder / str(len(self.parts) - 1), at))
        both = [x for x in cpu if x in own and (x[2] in self.done or x[2][:4] in "=run~")]
        found = [x for x in both if cpu[x] != own[x]][:5] + ["proof"] * (proof != other)
        found += {str(x + 1) for x in self.ends} - {x[0] for x in both} if record == "trace" else ["few sums"] * (len(both) < len(self.ends))
        return [f"{self.folder / record}: {found}"] * bool(found)


def values(file, c):
    draw = np.random.default_rng(1)
    if not c:
        width, bound, *edges = EDGES[file]
        n, edges = BLOCK // width, np.frombuffer(b"".join(x.to_bytes(width, "little") for x in edges), f"V{width}")
        noise = draw.integers([2**64, bound >> 64] if width > 2 else [bound], size=(8 * n, 1 + width // 16), dtype=f"u{min(width, 8)}")
        if file == "bf16":  # Half are of usual sizes.
            noise[: 4 * n] = noise[: 4 * n] % 1024 | 0x3C00
            noise[draw.random(8 * n) < 0.5] |= 0x8000
        return edges[np.r_[[0] * n, [1] * n, draw.integers(len(edges), size=6 * n)]].tobytes() + noise.tobytes()
    many, n = len(c["steps"]) > 8, BLOCK // 2
    number, mark, height = draw.integers(24 if many else 9, size=(16, n)), draw.integers(2, size=(16, n)), draw.random((16, n))
    number[0], number[1], height[:8], height[0], height[1] = np.argmax(c["steps"]), len(c["steps"]), height[:8].round(), 1, 0
    step = np.r_[c["steps"], [0] * 32][number]
    least = -128 * (many & (step == 0))
    factor = least + ((np.minimum(895, (2**23 - 1) // np.maximum(step, 1)) - least) * height).astype(int)
    if c["part"] == "codes":
        nibbles = lambda x: (x.reshape(-1, 8, 4) << 4 * np.arange(4)).sum(2)
        both = nibbles(number % 16) | nibbles((factor + 128 >> 8) + 4 * mark + number // 16 * 8) << 16
        return np.c_[factor.astype("u1").reshape(-1, 32), both.astype("<u4").view("u1")].tobytes()
    x = dict(step=step, factor=factor, product=step * factor, mark=mark)[c["part"]] + 0x80808080
    return b"".join(np.c_[y, y].astype("u1").tobytes() for y in (x >> 8 * d ^ 128 for d in range(4)))


header, *lines = map(json.loads, open(source))
side == "cpu" or "AHEAD" in os.environ or len(gpus.present()) >= header["cards"] or sys.exit(f"not run without {header['cards']} GPUs")
bufs = {x["name"]: x for x in lines if x["op"] == "buf"}
lines = [x for x in lines if "p" in x.get("who", "")]
writers, kinds, left, top = defaultdict(list), defaultdict(lambda: defaultdict(dict)), Counter(), Path(top).resolve()
coded = {j["bufs"][role]: x for j in lines for role, x in j.get("coded", {}).items()}
lazy, primes = {j["out"]["b"]: j for j in lines if j.get("lazy")}, {j["out"] for j in lines if j["op"] == "prime"}
for i, j in enumerate(lines):
    for x in {x for key, x in named(j) if key in j.get("writes", OUT.get(j["op"], "out").split())}:
        writers[x].append(i)
    if j["op"] not in WORK:
        left[j["op"]] += 1
    elif WORK[j["op"]](j)[0] >= LARGE:
        for x, cards in forms(j):
            if (cut := Cut(i, x, cards)).entries >= LARGE:
                shape = kind(x)
                kinds[" ".join([j["op"], *(y for y in ("prime", "slopes", "factor", "g127") if f"'{y}" in shape)]), cards][fits(x), shape].setdefault(cut.seconds, cut)


def chosen(some, cards, level):
    """The largest cut of each kind that takes at most so many seconds, in each mode. The largest of all may take longer."""
    some = [[*cuts.values()] for (open, _), cuts in some.items() if open]
    for cuts, most in *((x, level / 8) for x in some), (sum(some, []), level):
        for mode, part in [("mixed", 1), ("largest", 1), ("least", 8)][: 3 if cards < header["cards"] else 1]:
            if cheap := [x for x in cuts if x.seconds <= most / part and x.bytes < GB * 4e8 and x.card < CARD]:
                yield max(cheap, key=lambda x: x.entries), mode


seconds, steps = lambda cuts: sum(x.seconds for x, _ in cuts), [4000 * 0.8**i for i in range(50)] + [0]
offers = {key: [dict.fromkeys(chosen(x, key[1], level)) for level in steps] for key, x in kinds.items()}
share = lambda s: [y for key, x in offers.items() for y in next(z for z in x if seconds(z) <= s * len(kinds[key]) ** 0.4 / (1 + key[1] // 4))]
picked = next(x for x in (share(9000 * 0.95**i) for i in count()) if seconds(x) <= 3600 * HOURS)  # More kinds get more of the time, and many cards less.
parts, groups, card = [], [], lambda cuts: sum(x.card for x, _ in cuts)
for cut in sorted(picked, key=lambda x: (x[0].group, x[0].bytes), reverse=True):
    cards, _, sends = group = cut[0].group
    if not parts or parts[-1][0][0].group != group or card([*parts[-1], cut]) > CARD / 2 or seconds(parts[-1]) > 60 * HOURS * (2 * cards**2 if sends else 1):
        parts.append([])
    parts[-1].append(cut)
for part in parts:
    room = [x for x in groups if (*x[0][0][0].group[:2], False) == part[0][0].group and card(sum(x, part)) <= CARD]
    min(room, key=lambda x: card(sum(x, []))).insert(0, part) if room else groups.append([part])
programs = [Program(top / str(i), x) for i, x in enumerate(groups)]
files = {key: c for x in programs for key, c in x.files.items()}
kept(top / "values", lambda at: [(at / key).write_bytes(values(key, c)) for key, c in files.items()], [*files], Path(__file__))
files = {key: digest(top / "values" / key) for key in files}
with ThreadPoolExecutor(len(parts)) as pool:
    [*pool.map(Program.cpu, *zip(*sorted(((x, k) for x in programs for k, _ in enumerate(x.parts)), key=lambda x: -seconds(x[0].parts[x[1]]))))]
with ThreadPoolExecutor(9) as pool:
    if side == "cards" and gpus.present() and (found := sum(pool.map(Program.compare, programs * 2, sorted(["trace", "last-sums"] * len(programs))), [])):
        sys.exit("\n".join(["FAILS, or the bytes differ:", *found]))
taken = {x for x, mode in picked if mode == "mixed"}
print("kinds compared, at their largest line + at a smaller one | left out, as over the budget + as they need keys or a function's codes | most entries a card")
for (op, cards), some in sorted(kinds.items()):
    sizes = [(max(x.entries * (x in taken) for x in cuts.values()), max(x.entries for x in cuts.values()), open) for (open, _), cuts in some.items()]
    n = Counter(0 if own == most else 1 if own else 3 - open for own, most, open in sizes)
    print(f"{op} on {cards}: {n[0]} + {n[1]} | {n[2]} + {n[3]} | {max(sizes)[0]:.2g} of {max(x[1] for x in sizes):.2g}")
print("open has its commit, and bitopen its bitcommit and bitfold. Not by themselves:", *left)
print(f"{len(picked)} lines in {len(groups)} programs{', on the CPU alone' * (side == 'cpu')}: ok")
