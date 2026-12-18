# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Changes to programs, by which the test is tested. Nothing is proved with them."""

import json
from itertools import combinations
from math import prod

from flow import names

PLANTS = []


def plant(needs):
    """It is tried on programs with such a line."""
    return lambda change: PLANTS.append((needs, change))


def line(op, out, *ins, n=1, **more):
    out, *ins = map(view, (out, *ins))
    return dict(op=op, who="p", tag="plant", dims=[n], out=out) | {"in": ins[0] if op == "copy" else ins} | more


def view(words):
    """A buffer, with start, step and the step from card to card."""
    b, o, step, c = (words, 0, 1, 0) if isinstance(words, str) else words + (0, 1, 0)[len(words) - 1 :]
    return dict(b=b, o=o, s=[step], c=c)


def buffer(n, kind="field", each=False):
    return dict(op="buf", name="plant", kind=kind, n=n, each=each)


def zero(b):
    return dict(op="zero", who="p", tag="plant", out=b)


def moved(n, source, target, kind="field", each=False):
    return [buffer(n, kind, each), line("copy", "plant", source, n=n), line("copy", target, "plant", n=n)]


def spot(v, more=0):
    return v["b"], v.get("o", 0) + more


class Program:
    """A plant returns a line, what comes ahead of it, and what takes its place if it changes."""

    def __init__(self, path):
        self.text = path.read_text().splitlines()
        self.lines = [*map(json.loads, self.text)]
        self.buffers = {x["name"]: x for x in self.all("buf")}
        self.streams = {x["out"]: x for x in self.all("random") if x["key"] == "proof"}

    def all(self, op, *keys):
        return [x for x in self.lines if x.get("op") == op and all(map(x.get, keys))]

    def place(self, x):
        return next(i for i, y in enumerate(self.lines) if x is y)

    def drawn(self, b):
        """The line behind the one that fills b from its stream."""
        return self.lines[self.place(self.streams[b]) + 1]

    def masked(self):
        return [x for x in self.all("sumcheck", "masks") if "prime" not in x]

    def tails(self):
        size = lambda x: self.buffers[x["tail"]["b"]]["n"]
        return next((a, b, size(a)) for a, b in combinations(self.all("commit"), 2) if size(a) == size(b))

    def late(self):
        bits = {x["in"][0]["b"] for x in self.all("sum", "prime") if x["dims"][1:] == [352]}
        return next(x["planes"]["b"] for x in self.all("values") if x["out"]["b"] in bits)

    def clears(self):
        """For each buffer whose first line clears it: that line, at most how many entries are set behind it, and the next line that names it otherwise."""
        named = {b: [] for b in self.buffers}
        for x in self.lines[1:]:
            for b in {*names(x, named)} if "p" in x.get("who", "") else ():
                named[b].append(x)
        for b, (first, *more) in ((b, lines) for b, lines in named.items() if lines and lines[0]["op"] == "zero"):
            written = 0
            for x in more:
                if x["op"] in ("sum", "copy") and x["out"]["b"] == b and not x.get("add"):
                    written += self.count(x["out"], prod(x["dims"]))
                elif x["op"] == "sumcheck" and x.get("maskw", {}).get("b") == b:
                    written += 18 * (x["rounds"] + 2) + 8 * len(x["summands"])
                else:
                    yield first, written, x
                    break

    def count(self, v, n):
        return n * (self.lines[0]["cards"] if v.get("c") and not self.buffers[v["b"]]["each"] else 1)

    def write(self, path, x, ahead, *new):
        at = self.place(x)
        lines = *self.text[:at], *map(json.dumps, filter(None, (*ahead, *(new or [x])))), *self.text[at + 1 :]
        path.write_text("\n".join(lines) + "\n")


@plant("commit")
def harmless_none(p):
    """Nothing changes."""
    return p.lines[1], []


@plant("batch")
def harmless_label(p):
    """A pool comes from another label."""
    return (x := [*p.streams.values()][3]), [], x | {"label": 987654321}


@plant("batch")
def harmless_detour(p):
    """Masks go to another buffer and back."""
    return (x := p.masked()[1]), moved(2, spot(x["masks"]), spot(x["masks"]))


@plant("batch")
def harmless_clear(p):
    """A buffer that the next line fills isn't cleared."""
    fills = lambda x, b: x["op"] == "copy" and x["out"] == dict(b=b, s=[1]) and x["dims"] == [p.buffers[b]["n"]]
    return next(x for x, y in zip(p.lines[1:], p.lines[2:]) if x["op"] == "zero" and fills(y, x["out"])), [], None


@plant("batch")
def shared_label(p):
    """Two tails have one label."""
    a, b = (p.streams[x["tail"]["b"]] for x in p.tails()[:2])
    return b, [], b | {"label": a["label"]}


@plant("batch")
def shared_tail(p):
    """A tail is copied over a later one."""
    a, b, n = p.tails()
    return b, [line("copy", b["tail"]["b"], a["tail"]["b"], n=n)]


@plant("batch")
def shared_by_cards(p):
    """All cards take the first one's tail."""
    n = p.buffers[b := (x := p.all("commit")[2])["tail"]["b"]]["n"]
    return x, [buffer(n * p.lines[0]["cards"]), line("copy", ("plant", 0, 1, n), b, n=n), line("copy", b, "plant", n=n)]


@plant("batch")
def shared_masks(p):
    """A sum-check's masks are copied over another one's, ahead of their commitment."""
    a, b = next((a, b) for a, b in combinations((spot(x["masks"]) for x in p.masked()), 2) if a[0] == b[0])
    return p.drawn(a[0]), moved(6, a, b)


@plant("advice")
def shared_late(p):
    """Two late masks have the same bits."""
    return p.drawn(b := p.late()), moved(11, b, (b, 11), "planes", True)


@plant("batch")
def shared_by_bits(p):
    """The masks of the clients' bits are those of their scores."""
    ahead = p.lines[: p.place(p.all("batch", "masks", "verdicts")[0])]
    a, b = (x["out"] for x in ahead if x.get("op") == "random")
    return p.drawn(b), [line("copy", b, a, n=min(p.buffers[a]["n"], p.buffers[b]["n"]))]


@plant("foldcommit")
def shared_folded(p):
    """Two folded trees have one tail."""
    (a, b, *_), n = p.all("foldcommit"), 768 // p.lines[0]["cards"]
    return a, moved(n, spot(a["tail"]), spot(b["tail"]), p.buffers[a["tail"]["b"]]["kind"], True)


@plant("batch")
def dropped_pool(p):
    """A pool of masks is 0."""
    return p.drawn(b := p.masked()[1]["masks"]["b"]), [zero(b)]


@plant("batch")
def dropped_pad(p):
    """One slope's pad is 0."""
    return p.drawn((v := p.all("lanes", "pads")[0]["pads"])["b"]), [line("sum", spot(v, 3), scale=0, add=False)]


@plant("batch")
def dropped_end(p):
    """A tail's last entry is 0."""
    return (x := p.all("commit")[1]), [line("sum", spot(x["tail"], x["tails"] - 1), scale=0, add=False)]


@plant("batch")
def dropped_rows(p):
    """The uniform rows of a last commitment are 0."""
    x = next(x for x in p.all("commit") if x["parts"][1:] and x["parts"][1]["b"] in p.streams)
    return x, [zero(x["parts"][1]["b"])]


@plant("batch")
def dropped_binary(p):
    """The masks in E are 0."""
    return p.drawn(b := p.all("bitfold")[0]["masks"]["b"]), [zero(b)]


@plant("batch")
def dropped_by_sum(p):
    """A mask is taken off itself."""
    v = spot(p.masked()[1]["masks"])
    return p.drawn(v[0]), [buffer(1), line("copy", "plant", v), line("sum", v, "plant", scale=-1, add=True)]


@plant("batch")
def moved_masks(p):
    """Two masks change places between their commitment and their use."""
    return (x := p.masked()[1]), moved(2, (*spot(x["masks"], 1), -1), spot(x["masks"]))


@plant("batch")
def moved_sample(p):
    """First samples take their neighbours' masks."""
    sent = next(x for x in p.all("send") if x["tag"].endswith("lanes"))["in"]["b"]
    x = next(x for x in p.all("sum") if x["out"]["b"] == sent and x["in"][0]["b"] in p.streams)
    return x, [], x | {"in": [x["in"][0] | {"o": spot(x["in"][0], 1)[1]}, *x["in"][1:]]}


@plant("batch")
def moved_label(p):
    """A kept tail is opened from another label."""
    tail = p.all("open", "keep", "tail")[0]["tail"]["b"]
    x = next(x for x in p.all("random") if x["out"] == tail)
    return x, [], x | {"label": 987654321}


@plant("batch")
def dropped_kept(p):
    """A kept tail is opened as 0."""
    return (x := p.all("open", "keep", "tail")[0]), [zero(x["tail"]["b"])]


@plant("batch")
def mixed_pads(p):
    """A pad is added to its neighbour."""
    v = p.all("lanes", "pads")[0]["pads"]
    return p.drawn(v["b"]), [
        buffer(1),
        line("copy", "plant", spot(v, 1)),
        line("sum", spot(v), "plant", scale=1, add=True),
    ]


@plant("batch")
def misused_tail(p):
    """A commitment's unused room holds an entry of its own tail."""
    x = [x for x in p.all("commit", "woven") if x["parts"][0]["b"].startswith("values")][1]
    return x, [line("copy", spot(x["parts"][0], x["parts"][0]["len"] - 1), x["tail"]["b"])]


@plant("advice")
def narrow_late(p):
    """A late mask loses ten of its eleven words."""
    return p.drawn(b := p.late()), [buffer(10, "planes", True), zero("plant"), line("copy", (b, 1), "plant", n=10)]


def shown(p, x, v):
    """A score is added to an entry."""
    after, score = p.lines[p.place(scores := p.all("receipts")[0]) :], spot(scores["in"])
    x = next(filter(x, after))
    return x, [line("sum", spot(v(x)), score, scale=1, add=True)]


@plant("handover")
def shown_bare(p):
    """A sum-check without masks reads a score."""
    field = lambda x: next(v for v in x["summands"][0]["in"] if p.buffers[v["b"]]["kind"] == "field")
    return shown(p, lambda x: x["op"] == "sumcheck" and "masks" not in x, field)


@plant("advice")
def shown_advice(p):
    """The advice test reads a score."""
    return shown(p, lambda x: x["op"] == "send" and "advice" in x["tag"], lambda x: x["in"])


@plant("tie")
def moved_pad(p):
    """Tied answers take other columns of a kept tail than its pad."""
    tail = p.all("evaluate")[0]["tail"]["b"]
    x = next(x for x in p.all("copy") if x["out"]["b"] == tail)
    return x, [], x | {key: x[key] | {"o": x[key]["o"] - 1} for key in ("in", "out")}


@plant("tie")
def dropped_kept_pad(p):
    """Tied answers have no pad."""
    return (x := p.all("evaluate")[0]), [zero(x["tail"]["b"])]


@plant("tie")
def moved_kept_pads(p):
    """Two kept rows' pads change places in their commitment."""
    kept, tied = {x["out"] for x in p.all("random")} - p.streams.keys(), {x["tail"]["b"] for x in p.all("evaluate")}
    x = next(x for x in p.all("copy") if x["in"]["b"] in kept and x["out"]["b"] not in tied and x["dims"][1:])
    (rows, _), (step, _) = x["dims"], x["out"]["s"]
    return x, [], x | {"out": x["out"] | dict(o=spot(x["out"], step * (rows - 1))[1], s=[-step, 1])}


def read(p, x, b):
    """At least so many entries of the buffer are read."""
    if x["op"] == "commit":
        return max((y["rows"] * y["len"] for y in x["parts"] if y["b"] == b), default=0)
    if x["op"] == "copy" and x["in"]["b"] == b and x["in"]["s"] == [1] and "l" not in x["in"]:
        return p.count(x["in"], x["dims"][0])
    return bool(x.get("add") and x["out"]["b"] == b)


def planted(path, folder):
    """Writes the changed programs, and yields what they do and their paths."""
    p, clears = Program(path), {}
    for needs, change in PLANTS:
        if p.all(needs):
            p.write(out := folder / f"{change.__name__}.{path.name}", *change(p))
            yield change.__doc__, out
    kind = lambda b: b.rpartition(".")[0].rpartition("/")[2]
    for first, written, then in p.clears():
        if read(p, then, b := first["out"]) > written:
            clears.setdefault(f"The buffer {kind(b)} isn't cleared ahead of a line {then['op']}.", first)
    committed = {y["b"] for x in p.all("commit") for y in x["parts"]}
    for x in p.all("sum"):
        if x["out"]["b"] in committed and not (x["scale"] or x["add"]):
            clears.setdefault(f"Unused room in the committed buffer {kind(x['out']['b'])} isn't cleared.", x)
    for n, (what, x) in enumerate(clears.items()):
        p.write(out := folder / f"dropped_clear{n}.{path.name}", x, [], None)
        yield what, out
