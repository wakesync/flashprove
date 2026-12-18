# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Numbers a program's strings, adds its feeds and writes PROGRAM.thin (spec/MACHINE.md, section 17)."""

import json
import os
import re
import sys
from collections import defaultdict
from functools import partial
from hashlib import blake2b
from itertools import count as numbers, islice
from pathlib import Path

import numpy as np

from plan import indexer
from plan.binary import END_BLOCKS
from plan.closed import closed_forms, names
from plan.extra import extra
from plan.program import STRINGS, ceil_div, log2
from plan.routines import Routines
from plan.size import messages

HEAD = 288
ROUNDS = "sumcheck", "lanes"
TOSSES = dict(work=1, bitcommit=1, bitfold=3, bitopen=1, bitend=1 + END_BLOCKS)
TOSSES |= dict(foldcommit=1)
OF_CHAIN = "exponents", "foldopen", "foldweigh"  # They read strings too.
SCHEDULE = (
    *TOSSES,
    *ROUNDS,
    "foldopen",
    "batch",
    "once",
    "tie",
    "layout",
    "turns",
    "send",
    "commit",
    "given",
    "open",
    "handover",
)
ANCHORS = *SCHEDULE, "foldweigh", "check", "reveal", "lateturns", "latetape"
PLAIN = "const", "zero", "sum", "copy", "index", "eq", "powers", "spread", "at", "words"
HEARD = *ROUNDS, "commit", "send", "tie"  # Their outputs are inputs already, or arithmetic on these.
PROVERS = dict(
    batch="salt",
    commit="tail drop block skip",
    open="tail block across pad",
    handover="outs phi cells addresses words folder",
    sumcheck="masks",
    sum="sparse",
    powers="share",
    tie="skip pad",
    bitcommit="label pieces cuts block",
    bitopen="label pieces cuts islands",
    bitfold="masks",
    bitend="masks out weights",
)
SPOTS = dict(
    eq=lambda x: {"r": log2(x["n"])},
    powers=lambda x: dict.fromkeys("wx", x["t"]),
    reveal=lambda x: {"k": 2},
    clear=lambda x: {"r": x["rounds"], "y": x["bits"]},
)
WORDS = "op", "who", "tag", "keep", "stack", "stacks", "data"


def text(x):
    return json.dumps(x, separators=(",", ":"))


def digest(data):
    return blake2b(data + (b"\0\x89" if len(data) % 2 else b"\x09")).hexdigest()[:64]


def lists(view):
    return [view["l"]["b"], *lists(view["l"])] if "l" in view else []


def views(x):
    return (
        [x["out"], *([x["in"]] if x["op"] == "copy" else [v.get("view", v) for v in x["in"]])]
        if x["op"] in ("sum", "copy", "index")
        else []
    )


class Heard:
    """The verifier's lines."""

    def __init__(self, lines, buffers, cards):
        self.lines, self.buffers, self.cards = lines, buffers, cards
        self.end = next((i for i, x in enumerate(lines) if x["op"] == "handover"), 0)  # Without one, all is closing.
        self.writers, made, loose = defaultdict(list), set(), set()  # what the tape can't make, and such lists
        for i, x in enumerate(lines):
            for b in x["~w"]:
                self.writers[b].append(i)
            plain = (
                x["op"] in PLAIN
                and loose.isdisjoint(b for v in views(x) for b in (v["b"], *lists(v)))
                and "prime" not in x
                and self.kind(x) not in ("ext", "g127")
            )
            x["~source"] = i < self.end and bool(
                x.get("clear")
                and not made.isdisjoint(x["~r"] + x["~w"])
                or self.over_G(x)
                or "~now" in x
                or not (plain or x["op"] in HEARD or self.is_coins(x))
            )
            made.update(x["~w"] * x["~source"])
            loose.update(b for b in x["~w"] if x["~source"] and buffers[b]["kind"] == "list")
        self.bases, self.feeds, needed = [], set(), set(lines[self.end]["~r"])
        for i in reversed(range(self.end)):
            x = lines[i]
            if x["op"] == "commit" and x["z"]["b"] in needed:
                self.feeds.add((i, x["~w"].index(x["z"]["b"])))
            if x["~source"]:
                self.feeds |= {(i, k) for k, b in enumerate(x["~w"]) if b in needed}
                needed -= set(x["~w"])
            elif x.setdefault("~taped", not needed.isdisjoint(x["~w"])):
                needed |= set(x["~r"])

    def kind(self, x):
        return self.buffers[x["~w"][0]]["kind"]

    def over_G(self, x):
        return x["op"] == "sumcheck" and self.buffers[x["phi"]["b"]]["kind"] == "g127"

    def is_heard(self, x):
        """Whether turns stand for it. A sum-check over G stays whole."""
        return x["op"] in ROUNDS and not self.over_G(x)

    def is_coins(self, x):
        return x["op"] == "coins" and self.kind(x) == "field" and "prime" not in x

    def size(self, b):
        return self.buffers[b]["n"] * (self.cards if self.buffers[b].get("each") else 1)

    def feed(self, i, k):
        x, b = self.lines[i], self.lines[i]["~w"][k]
        assert self.buffers[b]["kind"] == "field" or x["op"] == "open", f"the tape reads {b} of {x['op']} at {x['tag']}"
        return {
            "op": "feed",
            "who": "v",
            "tag": x["tag"],
            "in": {"b": b},
            "n": self.buffers[b]["n"],
            "~r": [b],
            "~w": [],
        } | ({"root": x["n"]} if self.buffers[b]["kind"] == "list" else {})

    # The order of the thin program. Arithmetic comes just before the line that needs it.

    def arrange(self):
        self.readers = defaultdict(list)
        self.walk(())
        for i, b in ((i, b) for i in sorted(self.done) for b in self.lines[i]["~r"]):
            self.readers[b].append(i)
        self.walk(self.done)

    def walk(self, wanted):
        self.order, self.done, self.taken, self.seen = [], set(), {}, defaultdict(int)
        for i, x in enumerate(self.lines):
            x["~feeds"] = [self.feed(i, k) for k in range(len(x["~w"])) if (i, k) in self.feeds]
            tossed = "first" in x and (i > self.end or not self.is_coins(x))
            if x["op"] in ANCHORS or "~now" in x or x["who"] == "c" or tossed and i in wanted or x["~feeds"]:
                self.place(i)
            self.order += [(i, feed) for feed in x["~feeds"]]

    def place(self, i):
        x, done = self.lines[i], self.done
        done.add(i)
        assert x["op"] != "words", f"the words at {x['tag']} are needed in the clear"
        heard = i <= self.end and (self.is_heard(x) or x["op"] == "handover")
        for b in () if heard else [*x["~r"], *x["~w"]]:
            for j in self.unseen(self.writers[b], i, "w", b):
                y = self.lines[j]
                if j < self.end and (self.is_coins(y) or self.is_heard(y) and b == y["r"]["b"]):
                    if b not in self.taken:
                        self.taken[b] = j
                        self.order.append(
                            (j, {"op": "take", "who": "v", "tag": y["tag"], "out": b, "~r": [], "~w": [b]})
                        )
                elif y["op"] in SCHEDULE:
                    assert not self.is_heard(y) or j > self.end, f"{x['op']} at {x['tag']} needs {b} in the clear"
                elif j not in done:
                    self.place(j)
        for j in (j for b in x["~w"] for j in self.unseen(self.readers[b], i, "r", b) if j not in done):
            self.place(j)
        self.order.append((i, x))

    def unseen(self, lines, i, *key):
        """Those before line i that no earlier call gave."""
        while (at := self.seen[key]) < len(lines) and lines[at] < i:
            self.seen[key] += 1
            yield lines[at]

    # Strings and inputs

    def turns(self, x):
        """For each toss, the elements before it and the strings that the line itself reads."""
        if x["op"] == "lateturns":
            return [(sent, 1) for count, sent, _ in x["turns"] for _ in range(count)]
        if x["op"] in ROUNDS:
            sizes, rounds = messages(x, self.buffers, self.cards), self.buffers[x["r"]["b"]]["n"]
            if self.over_G(x):
                return [(0, 1)] * len(sizes)
            fills = x.get("fills") or [x.get("fill", n) for n in sizes]
            return [
                (fill, (n if k > rounds - is_bare(x) else 1) * (j == 0))
                for k, (n, fill) in enumerate(zip(sizes, fills, strict=True))
                for j in reversed(range(ceil_div(n, fill)))
            ]
        if x["op"] == "commit":
            return [(0, self.size(x["z"]["b"]))]
        return (
            [(x["fill"], 0)] * x["n"]
            if x["op"] == "turns"
            else [(0, x.get("points", 3) * (x["op"] != "work"))] * TOSSES.get(x["op"], 0)
        )

    def tosses(self, provers):
        """For each toss: the strings of its own line, the coins that the thin program reads, the others, and further lines that read strings."""
        found = []
        for i, x in enumerate(self.lines):
            found += [(n, [], [], []) for _, n in self.turns(x)]
            for y in [x] * (x["op"] in (*STRINGS, *OF_CHAIN) and "first" in x) + provers[id(x)]:
                found[-1 - (y["op"] == "bitopen")][
                    3 if not self.is_coins(y) else 1 if i > self.end or y["out"] in self.taken else 2
                ].append(y)
            self.before = len(found) if i == self.end else getattr(self, "before", 0)
        return found


def is_bare(x):
    """Such a sum-check has no first message and toss."""
    return x["op"] == "sumcheck" and "maskw" not in x


def number_strings(heard, provers):
    pools = []
    for toss, (at, common, others, _) in enumerate(heard.tosses(provers)):
        for x in *common, *others:
            x["first"], at = at, at + heard.size(x["out"])
        pools += [[toss, at]] * (at > 1 and toss < heard.before)
    return pools


def reach(b, x, buffers, cards):
    """The entries of a shared buffer that a line reads."""
    spots = SPOTS.get(x["op"], lambda x: {})(x)
    operands = [(v, [d["n"] for d in s["dims"]]) for s in x.get("summands", ()) for v in s["in"]] + [
        (v, x["dims"]) for v in views(x)
    ]
    found = [v.get("o", 0) + np.arange(n) for key, n in spots.items() if (v := x.get(key, {})).get("b") == b]
    for v, dims in (pair for pair in operands if pair[0]["b"] == b):
        steps = [s * np.arange(n) for s, n in zip([v.get("c", 0), *v["s"]], [cards, *dims]) if s]
        found.append(
            np.arange(buffers[b]["n"]) if "l" in v else v.get("o", 0) + sum(np.ix_(*steps), np.zeros((), int)).ravel()
        )
    return {i for part in found or [np.arange(buffers[b]["n"])] for i in part.tolist() if i < buffers[b]["n"]}


def thin_lines(heard, pools):
    """Its lines, with short names, and the number of inputs."""
    buffers, count, toss, where, out, names, read = heard.buffers, HEAD, 0, {}, [], {}, defaultdict(set)
    for _, x in heard.order:
        for b in (b for b in x["~r"] if b in heard.taken):
            read[b] |= set(range(heard.size(b))) if buffers[b].get("each") else reach(b, x, buffers, heard.cards)
    for i, x in enumerate(heard.lines[: heard.end]):
        for sent, strings in heard.turns(x):
            base, count, toss = count + sent + 1, count + sent + 1 + pools.get(toss, 1), toss + 1
            where.setdefault(i, []).extend([base] * bool(strings))
            heard.bases.append(base)
        if heard.is_coins(x):
            where[i] = range(base + x["first"] - 1, base + x["first"] + heard.size(x["out"]))
        count += (
            heard.size(x["answers"]["b"])
            if x["op"] == "commit"
            else x["n"] * heard.size(x["in"]["b"]) // buffers[x["in"]["b"]]["n"] if x["op"] == "send" else 0
        )
        count += heard.size(x["in"]["b"]) if x["op"] == "tie" else 0
        for feed in x["~feeds"]:
            feed["~at"], count = count, count + heard.size(feed["in"]["b"])

    def named(v, key=None, n=None):
        if isinstance(v, dict):
            return {k: named(w, k) for k, w in v.items() if k[0] != "~"}
        if isinstance(v, list):
            return v if key in WORDS else [named(w) for w in v]
        if key in WORDS or v not in buffers:
            return v
        if v not in names:
            names[v] = str(next(serials))
            out.append(
                {key: y for key, y in buffers[v].items() if key != "lazy"} | {"name": names[v]} | ({"n": n} if n else {})
            )
        return names[v]

    serials = numbers()
    for i, x in heard.order:
        op, x = x["op"], {
            key: y for key, y in x.items() if key not in (*PROVERS.get(x["op"], "").split(), "clear", "tag")
        }
        x |= {"who": x["who"].strip("p")} | ({"salt": 1} if "salt" in x else {})
        if op == "take":
            entries, x["runs"] = sorted(read[x["out"]]), []
            for at, number in ((at, where[i][at + 1 - is_bare(heard.lines[i])]) for at in entries):
                last = x["runs"] and x["runs"][-1]
                if last and last[0] + last[2] == at and (last[2] == 1 or last[1] + last[2] * last[3] == number):
                    last[2:] = last[2] + 1, (number - last[1]) // last[2]
                else:
                    x["runs"].append([at, number, 1, 0])
            named(x["out"], n=not buffers[x["out"]].get("each") and entries[-1] + 1)
        elif op == "turns" or i < heard.end and heard.is_heard(x | {"op": op}):
            out += [
                {"op": "turns", "who": "v", "n": 1, "fill": fill, "work": x["work"]}
                for fill, _ in heard.turns(x)
            ]
            continue
        elif op in ("commit", "open") and "parts" in x:
            x["parts"] = [
                {"rows": sum(part["rows"] for part in x["parts"]), "len": max(part["len"] for part in x["parts"])}
            ] * (op == "commit")
        elif op == "batch":
            x |= {key: True for key in ("masks", "verdicts") if key in x}
        elif op == "bitfold":
            x["roots"] = [
                {
                    key: y
                    for key, y in root.items()
                    if key
                    not in ("label", "pieces", "cuts", "islands", "out", *("terms", "weights") * x.get("nested", 0))
                }
                for root in x["roots"]
            ]
        out.append(named(x))
    return out, count


def unlisted(lines):
    """Without the lines whose results nothing reads."""
    needed, kept = set(), []
    for x in reversed(lines):
        if not (x["op"] in (*PLAIN, "take", "matrix", "transpose") and needed.isdisjoint(names(x["out"])[:1])):
            needed.update(names({**x, "data": 0}))
            kept.append(x)
    return kept[::-1]


def public(path):
    """The class's program, if this is a model's (spec/HIDING.md, section 6)."""
    return f"{path}.class" if os.path.exists(f"{path}.class") else path


def follow(path):
    """A model's program takes the numbers of strings and the header, but for config, from its class's."""
    header, *lines = map(json.loads, open(public(path)))
    named = lambda x: (x["op"], str(x.get("out") or x.get("tree") or x.get("trees")))
    firsts = {named(x): x["first"] for x in lines if x["op"] in STRINGS and "first" in x}
    with open(path) as file:
        header, rows = header | {"config": json.loads(next(file))["config"]}, [*file]
    with open(path, "w") as file:
        file.write(text(header) + "\n")
        for row in rows:
            if '"~r"' in row:
                x = {key: y for key, y in json.loads(row).items() if key[0] != "~" and key != "clear"}
                row = text(x | ({"first": firsts[named(x)]} if x["op"] in STRINGS and named(x) in firsts else {})) + "\n"
            file.write(row)
    for ending in "thin", *["bound"] * ("thin" in header):
        Path(f"{path}.{ending}").unlink(missing_ok=True)
        Path(f"{path}.{ending}").symlink_to(f"{Path(path).name}.class.{ending}")
    return True


def adopt(path, other):
    """The class's files are those beside another model's program."""

    def lines(name):
        for x in (x for x in map(json.loads, islice(open(f"{name}.class"), 1, None)) if x["op"] != "feed"):
            yield {
                key: y
                for key, y in x.items()
                if key[0] != "~" and key not in ("clear", "first" * (x["op"] != "words"))
            }

    for x, y in zip(lines(path), lines(other), strict=True):
        assert x == y, f"the classes differ: {text(x)[:300]}, {text(y)[:300]}"
    for ending in "", ".thin", ".bound":
        (link := Path(f"{path}.class{ending}")).unlink(missing_ok=True)
        os.path.exists(source := f"{other}.class{ending}") and link.symlink_to(os.path.relpath(source, link.parent))
    follow(path)


def write(path, numbering=None):
    """Does nothing unless the program has a tape or the setting thin. Returns the places of feeds and tosses among the inputs, and their number."""
    with open(path) as file:
        header = json.loads(next(file))
        if not header.keys() & {"tape", "thin"}:
            return False
        if public(path) != path:
            places = write(public(path), numbering)
            return follow(path) and places
        rows = [row if '"~r"' not in row and not row.startswith('{"op":"buf"') else json.loads(row) for row in file]
    sys.setrecursionlimit(10**6)
    buffers, first, provers, last = {}, [], defaultdict(list), None
    for x in (x for x in rows if isinstance(x, dict)):
        if x["op"] == "buf":
            buffers[x["name"]] = x
        elif x["who"] == "p":  # coins that only the prover reads
            provers[id(last)].append(x)
        else:
            first.append(last := x)
    cards = header["cards"]
    if (routines := Routines(first, buffers, cards)).kinds:
        first, header["late"] = routines.thin(), digest(routines.compiled(path, header))
    (heard := Heard(first, buffers, cards)).arrange()
    header["pools"] = (
        numbering([(x,) for x in heard.tosses(provers)], heard.before) if numbering else number_strings(heard, provers)
    )
    made, inputs = thin_lines(heard, dict(header["pools"]))
    assert (
        "tape" not in header
        or inputs <= cards * (header["tape"]["blocks"][3] - header["tape"].get("words", 0)) << header["tape"]["unit"]
    ), f"the tape has no room for {inputs} inputs"

    thin = []
    for x in made:
        if x["op"] == "turns" and thin[-1] | {"n": 1} == x:
            thin[-1]["n"] += 1
        else:
            thin.append(x)
    thin.sort(key=lambda x: x.get("who") == "c")

    body = []
    for x in rows:
        if isinstance(x, dict):
            skipped = x["op"] not in (*SCHEDULE, "buf") and (x.get("~source") or x.get("~taped") is False)
            lines = [x | {"clear": skipped}, *x.get("~feeds", ())]
            x = "".join(
                text({key: y for key, y in line.items() if key[0] != "~" and (key != "clear" or y is True)}) + "\n"
                for line in lines
            )
        body.append(x)
    header.get("tape", {}).update(
        inputs=inputs, source="" if "thin" in header else digest("".join(body).encode())
    )  # A setup's lines show the model.
    with open(f"{path}.thin", "w") as closed, open(path, "w") as file:
        lines = quicker(closed_forms(unlisted(thin) if "thin" in header else thin, cards, header["toy"]))
        closed.writelines(text(x) + "\n" for x in (header | {"name": header["name"].split("/")[-1], "config": {}}, *lines))
        file.writelines([text(header) + "\n", *body])
    seal(path)
    return (
        [(x["~at"], x["in"]["b"]) for _, x in heard.order if x["op"] == "feed"],
        heard.bases,
        inputs,
    )


def quicker(lines):
    return extra("plan.chain.quick").quicker(lines) if any(x.get("kind") == "g127" for x in lines) else lines


def rewrite(path, whole):
    """A stop leaves the old file or the new one."""
    open(path, "a").close()  # own.py looks at links.
    Path(f"{path}.part").write_text(whole)
    os.replace(f"{path}.part", os.path.realpath(path))
    return whole


def own_follows(path):
    if os.path.exists(f"{path}.own"):
        extra("plan.long.own").follow(path, digest)


def bare(path):
    """A program without its plan. A batch that names the kernel's texts goes to clients so, and their verifier then hashes it."""
    header, lines = Path(path).read_bytes().split(b"\n", 1)
    return text({key: x for key, x in json.loads(header).items() if key != "plan"}).encode() + b"\n" + lines


def for_clients(path):
    with open(path) as file:
        return bare(path) if {"plan", "texts"} <= json.loads(next(file)).keys() else Path(path).read_bytes()


def tape_name(tape, pools):
    return digest(text([tape, pools]).encode())


def keyed(moves, header):
    """What the kernel's digest "bound" covers beside the schedule."""
    if os.path.exists(moves):
        Path(f"{moves}.keyed").write_text(f"{header.get('states', '')}\n{header.get(FRAME, '')}\n")


def texts(path, header):
    if os.path.exists(moves := f"{path}".removesuffix(".class") + ".moves"):
        words = header.get("model", ""), header["plan"], header.get("safeguard")
        print(*words, sep="\n", file=open(f"{moves}.texts", "w"))


def unwritten(path, new=dict):
    """The name of a thin program in plan/written.txt: its digest without "texts" and without what the list gives."""
    first, lines = Path(path).read_text().split("\n", 1)
    header = (header := json.loads(first)) | new(header)
    header |= {FRAME: header["described"]} if "described" in header else {}
    return digest((text({key: x for key, x in header.items() if key not in ("texts", *STAMP)}) + "\n" + lines).encode())


def seal(path, tapes=(), setups=(), plain=False):
    """Names the tapes in the headers and in the index's frame, and the thin program in the others."""
    if public(path) != path:
        return seal(public(path), tapes, setups) or follow(path) and own_follows(path)

    def change(name, new):
        with open(name) as file:
            header, body = json.loads(next(file)), file.read()
        return rewrite(name, text({key: x for key, x in header.items() if key not in STAMP} | new(header)) + "\n" + body)

    def framed(header):
        if FRAME not in header:
            return {}
        frame = f"taped as {tape_name(tape, pools)}; {index}" + re.sub(NAMES, "", header.get("described", header[FRAME]))
        frame = indexer.laid(frame, header["toy"], tape) if tapes else frame
        return {FRAME: f"{written[1]}; {index[:-2]}", "described": frame} if written else {FRAME: frame}

    with open(path) as file:
        first, is_batch = json.loads(next(file)), any(line.startswith('{"op":"batch"') for line in file)
    tape, pools, taped = (
        first.get("tape"),
        first.get("pools"),
        {key: first[key] for key in ("tape", "uncertified") if key in first},
    )
    (tape or {})["files"] = [digest(open(f"{folder}/addresses", "rb").read()) for folder in tapes]
    moves, index, written, more = f"{path}".removesuffix(".class") + ".moves", "", (), {}
    if tapes and not is_batch:
        from plan.moves import kernel

        index = f"indexed as {found}; " if (found := kernel.digest("index", *kernel.one_time(path, moves, tape, tapes[0].parent))) else ""
    if whole := is_batch and bool(tapes) == bool(tape):
        from plan.moves import kernel

        named = partial(
            kernel.digest, role="batch", moves=moves, tapes={d: f"{x}/addresses" for d, x in enumerate(tapes)}
        )
        index = f"indexed as {found}; " if tape and (found := named("index")) else ""
    written = WRITTEN.get(unwritten(f"{path}.thin", lambda x: taped | {"described": y for y in framed(x).values()}), ()) * (not plain)
    mark = dict(zip(STAMP, written[:1]))
    if tapes and not is_batch:
        keyed(moves, framed(first))
    if whole:
        keyed(moves, first | framed(first))
        more = {"texts": bound} if (bound := named("bound")) else {}
    own = digest(change(f"{path}.thin", lambda header: taped | more | mark | framed(header)).encode())
    if written and written[0] in LABELLED and own not in LABELLED:  # The label has another file.
        return seal(path, tapes, setups, True)
    plan = mark.get("written", own) + more.get("texts", "")
    header = json.loads(change(path, lambda header: taped | {"plan": plan} | mark | framed(header)).partition("\n")[0])
    own_follows(path)
    if "thin" in header:  # until first_visit.pair
        Path(f"{path}.bound").write_text(plan + "\n")
    texts(path, header)
    if os.path.exists(f"{moves}.bound"):
        print(plan.encode().hex(), file=open(f"{moves}.bound", "w"))
    for name, folder in (pair for pair in zip(setups, tapes) if pair[0]):
        change(name, lambda header: framed(header) | {"holds": header["holds"] | {"tape": tape, "pools": pools}})
        os.makedirs(f"{folder}s", exist_ok=True)  # The index's check reads the tape by its digest.
        for file, other in zip(tape["files"], tapes):
            os.path.exists(link := f"{folder}s/{file}") or os.symlink(
                os.path.relpath(f"{other}/addresses", f"{folder}s"), link
            )


def compile_all(path, folders, others=()):
    """Writes the tape into its folder, and seals the program and the others. Does nothing unless it has a tape."""
    with open(path) as file:
        if "tape" not in json.loads(next(file)):
            return False
    from plan.taped import all_compiled

    assert all([*all_compiled(path, [Path(folder, "tape") for folder in folders])][1]), "the tape has no room"
    seal(path, [Path(folder, "tape") for folder in folders], others)
    return True


FRAME, NAMES, STAMP = "index", r"^taped as \w+; (indexed as \w+; )?", ("written", "described")
WRITTEN = {x: y for x, *y in re.findall(r"(?m)^(\w{64}) (\w+) ([\w-]+) ", Path(__file__).with_name("written.txt").read_text())}
LABELLED = Path(__file__).parents[1].joinpath("client/src/road/labelled.txt").read_text().split()

if __name__ == "__main__":  # PROGRAM, then the folder of weights and the setup
    compile_all(
        sys.argv[1], *([name for name in sys.argv[2:] if Path(name).is_dir() == kind] for kind in (True, False))
    )
