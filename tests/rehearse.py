# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Checks a proof of a toy against the plan's prover, message for message. The first words are those of tests/kernel.py.

    python3 tests/rehearse.py KL CARDS FUNCTION [KEY=JSON ...] [--once weights|safeguard|format|thin [--link | --taped]] [--apart twin] [--without NAMES] [--part K/N] [--wrong NAME:N] [--stray N] [--whole] [-v]

It writes a schedule in which the function's tables, the weights and the random streams are public, the plan's leaves are definitions,
and each message, answer and opened column must equal the plan's. The kernel says no to this schedule, but runs it on the proof.
The prover has second entries only at drawn places, so the others are 0.
It also checks that each entry of a random leaf is an entry of a stream that no other takes, that salts, signs and the stacks' tails are
their streams', that receipts and openings follow from these, that nonces are the least, and that the plan's own schedule accepts the proof.
Large Gram matrices (tried at a random vector), test polynomials and a circuit's cells (which must solve it) are the prover's. The far function's scores and labels are its model's.

--once takes a one-time proof: a stack's tie, the second stack's, or the weights' format, also under a tape (thin). Advice,
counts and the numbers of a carried fold are the prover's.
--link takes the stack's link, and --taped the second stack's proof under a tape.
--apart takes a twin in place of the batch.
--without leaves out comparisons that read leaves whose names match.
--whole also hashes the code words over the prime field to their roots and compares them at all positions, and asks for the same
tables, advice and counts under another key of the proof.
--part takes the K-th of N runs of comparisons.
With member:NAME as the function, a model of tests/joined.py proves by its own programs, and the plans are the class's. It takes the batch,
--once thin, --once safeguard --taped and both links. --stray tests this: the member's program draws its masks number N > 0 from another stream.
With record:NAME[/ROOM] the programs and plans are those of a kit that tests/recorded.py has made, on the same terms.
--wrong tests the test: it adds 1 to the last entry of the plan's leaf number N of this name (_ for a space), and runs the comparisons that read it.
On 12 cores a batch takes 10 to 90 minutes, 10 to 90 GB and up to 17 GB of disk. -v is slower, takes about half, and names the first differences.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, reduce
from hashlib import blake2b
from itertools import accumulate, batched, chain, repeat, takewhile
from math import prod
from operator import mul
from pathlib import Path

import numpy as np

import kernel
from functions.ends import once as second
from plan import first_visit, link, twin
from plan.extra import extra
from plan.indexed import SIGNS
from plan.master import master_lines
from plan.moves import plans, replay, rules
from plan.moves.algebra import Work
from plan.moves.classed import HonestClassed
from plan.moves.extension import BASIS_AT_POINTS, ELEMENT, WORD, X, indices, reads, view
from plan.moves.fields import Long, dyadic, ints, two
from plan.moves.honest import placed, steps
from plan.moves.kernel import tools
from plan.moves.replay import IN_FOURS
from plan.moves.syntax import (
    FIELD,
    ONE,
    Claim,
    Leaf,
    List,
    Term,
    Var,
    View,
    aff,
    bit,
    by_field,
    constants,
    define,
    equal,
    in_field,
    product,
    props,
    tie,
    variables,
    volume,
)
from plan.moves.ticks import Ticks
from plan.program import PRIME
from plan.rooms import alive, parts_of
from plan.tape import FANS

parser = argparse.ArgumentParser()
parser.add_argument("kl")
parser.add_argument("cards", type=int)
parser.add_argument("function")
parser.add_argument("settings", nargs="*")
parser.add_argument("--once", choices=("weights", "safeguard", "format", "thin"))
parser.add_argument("--link", action="store_true")
parser.add_argument("--taped", action="store_true")
parser.add_argument("--apart", choices=["twin"])
parser.add_argument("--without")
parser.add_argument("--part", type=lambda text: [*map(int, text.split("/"))])
parser.add_argument("--stray", type=int)
parser.add_argument("--whole", action="store_true")
parser.add_argument("-v", action="store_true")
parser.add_argument("--wrong", type=lambda text: text.split(":"), default=[])
o = parser.parse_args()
third = extra("plan.moves.chain.third")
cards, kept, write = o.cards, [], plans.Plans.write
plans.Plans.write = lambda self, *more: kept.append(self) or write(self, *more)
counts, member = {}, o.function.startswith(("member:", "record:")) and o.function[7:]


def H(x, *tag):
    return blake2b(x + bytes([*[0] * (len(x) % 2), *(n + 128 * (len(x) % 2) for n in tag)] if tag else [])).digest()[:32]


@cache
def note_counts():
    """The text of a schedule rests on when this module is loaded."""
    from plan.moves.honest_once import HonestOnce

    HonestOnce.equal_products = lambda self, sets, *more, products=HonestOnce.equal_products: counts.update(
        {x.c: own.counts for own, x in sets.items()}
    ) or products(self, sets, *more)


replay.replay = lambda *words, old=replay.replay: note_counts() or old(*words)
member or note_counts()
marked = HonestClassed.equal_marked
HonestClassed.equal_marked = lambda self, found, arrays, members, *more: counts.update(
    {m.s.c: own.counts for m, own in zip(found, members)}
) or marked(self, found, arrays, members, *more)
grams, readings = {}, Ticks.on_readings
Ticks.on_readings = lambda self, tick, **more: grams.update(
    {G: (more["on_G"].secret[0], i, tick.state) for i, G in enumerate(tick.state.G.values())}
) or readings(self, tick, **more)
formed, theirs = o.once in ("format", "thin"), {}
if member:
    import joined

    shared = not os.environ.get("FAR") or member[-2:] != "/b" if o.function[0] == "m" else re.search("shared|judge", member)
    programs = Path("out", "-".join(["rehearsal", *["packed"] * bool(shared), *re.findall(r"\w+", " ".join(sys.argv[2:]))]))
    shutil.rmtree(programs, ignore_errors=True)
    programs.mkdir()
    name = (
        "ranges"
        if formed
        else "guard" if o.taped else "guard-" * (o.once == "safeguard") + "link" if o.link else "proof"
    )
    assert (name == "proof") == (not o.once) and not o.apart and o.once != "format"
    if o.function[0] == "m":
        theirs, folders = joined.lay(o.kl, member, name, programs), {programs: ["--model", "functions/menu/model.py"]}
    else:
        folders = {programs: ["--model", __import__("recorded").lay(o.kl, member, name, programs)]}
    if o.stray:
        rows = (file := programs / joined.NAMES[name]).read_text().splitlines(True)
        at = [n for n, row in enumerate(rows) if '"op":"random"' in row and '"key":"proof"' in row][o.stray]
        rows[at] = rows[at].replace('"label":', '"label":99')
        file.unlink()
        file.with_name("stray").write_text("".join(rows))
        file.symlink_to("stray")
else:
    programs, folders = kernel.planned("rehearsal", o.kl, cards, o.function, o.settings + [f"--{o.once}"] * formed)
o.once = "weights" if formed else o.once
[(out, options)] = folders.items()
for keep in out / "out/keep/master", out / "out/keep", out / "again":
    keep.mkdir(parents=True, exist_ok=True)
    (keep / "key").write_bytes(bytes(32) + b"keyed streams".ljust(72, b"\0"))
noted = f"{'weights' if formed else o.once or 'batch'}.proof" * (o.whole or not o.wrong)
os.environ |= {"WHOLE": "1"} if o.whole else {}
os.environ["NOTED"] = noted * (not (o.link or o.taped) or bool(member and o.taped))
subprocess.run(
    [sys.executable, "tests/prove.py", out, out / "out", "tests/noted.py", *options, "--dump", "last"],
    check=True,
    env=os.environ | {"MOVES": "once" * bool(o.once or o.apart)},
)
os.environ["NOTED"] = noted
proved, program = o.once or "batch", out / ("once" if formed else f"{o.once}.once" if o.once else "program")
if o.once:
    subprocess.run(
        [
            "cpu/prove",
            out / f"out/master.{'guard.' * (member and o.once == 'safeguard')}setup",
            out / "out/master.proof",
            "--test-keys",
            "--keep",
            keep,
            "--weights",
            out,
            "--replay",
            out / "replay/setup",
            *options,
            "--dump",
            "last",
        ],
        check=True,
    )
    if member and not o.link:
        pass
    elif o.link or o.taped:  # It takes the place of the first proof.
        program = out / f"{o.once}.link" if member else keep / "other"
        member or o.taped or link.plan(out / "setup", o.once, f"{program}.moves", plans=True, thin=True)
        o.link or first_visit.fitted(
            program, out / "tapes", lambda env: second.plan(out / "setup", "plans", thin=env["THIN"]).write(program)
        )
        o.link or first_visit.sealed(program, out / "tapes", keep / "own", "cpu/prove")
        subprocess.run(
            [
                "tests/noted.py",
                program,
                out / f"out/{proved}.proof",
                *["--index", keep / "own"] * (not o.link),
                *["--index", out / f"out/{proved}.index"] * bool(member and o.link),
                "--test-keys",
                "--keep",
                out / "out/keep",
                "--weights",
                out,
                "--dump",
                "last",
            ],
            check=True,
        )
    elif o.once == "safeguard" and "index" in json.loads(next(open(out / "setup"))):
        second.plan(out / "setup", "plans").write(keep / "once")
    elif not formed:
        link.plan(out / "setup", o.once, f"{keep}/once.moves", plans=True)
setups = dict.fromkeys(("weights", "safeguard", "index"), (out / "setup", "setup"))
setups |= {
    stack: (file, file.name)
    for stack, file in (("safeguard", out / "guard.setup"), ("index", out / "index.setup"))
    if file.exists()
}
if o.once and (file := Path(f"{program}.index.setup")).exists():  # Lean checks its rows by the seal.
    (home := out / "own.index").mkdir()
    words = file, out / "out/own.index.proof", "--index", home, "--weights", out, "--dump", "last"
    subprocess.run(["cpu/prove", *words], check=True)
    assert (home / "index.seal").read_bytes() == Path(f"{program}.seal").read_bytes()
    setups["index"] = file, "own.index"
if o.apart:  # One stack lies in a folder of its own.
    name, stack, home, keep = "root", "safeguard", out / "kit/0", out / "apart"
    shutil.copytree(out / "again", keep / "master"), shutil.copy(out / "again/key", keep), home.mkdir(parents=True)
    for file in out.glob("program.*"):
        (out / "kit" / file.name.replace("program", "proof.jsonl")).symlink_to(file.resolve())
    for file in home / "setup.jsonl", out / "kit/setup.jsonl", home / "tape":
        file.symlink_to((out / file.stem).resolve())
    twin.laid = lambda *_: "0"
    n = len(kept)
    twin.write(out / "kit", "0")
    kept[n + 1 :], program, setups[stack], both = (
        [],
        home / f"{o.apart}.jsonl",
        (home / f"{name}.setup.jsonl", "apart"),
        [out / "out/keep", keep],
    )
    (keep / "request").write_text('{"seed": "%064d", "temperature": 0, "prompt": [1], "reply": [2]}\n' % 0)
    for file, proof, *more in (
        (f"{name}.master", "unused", keep / "master"),
        (f"{name}.setup", "apart", keep),
        (name, stack, keep),
        (
            o.apart,
            "batch",
            both[0],
            "--second",
            both[1],
            "--requests",
            keep / "request",
            "--receipts",
            out / "out/receipts",
            "--openings",
            out / "out/openings",
        ),
    ):
        subprocess.run(
            [
                "tests/noted.py",
                home / f"{file}.jsonl",
                out / f"out/{proof}.proof",
                "--test-keys",
                "--weights",
                out,
                "--dump",
                "last",
                "--keep",
                *more,
            ],
            check=True,
        )
    shutil.copy(keep / f"public/{stack}.names", out / "out/keep/public")
if member and o.link:  # It hashes the tag of the index that its stack's first program reads.
    seal, bound = (out / f"out/{proved}.index/index.seal").read_bytes(), Path(f"{program}.moves.bound")
    tag = H(json.loads(next(open(program)))["index"].encode() + H(seal, 9), 7) + seal[32:64]
    bound.write_text(bound.read_text().strip() + tag.hex() + "\n")
whole, data = kept[-1], {}
plan = whole.plans[0]
s, b = whole.s, plan.b
wrong = o.wrong and [*[leaf for leaf in plan.hows if leaf.name == o.wrong[0].replace("_", " ")][int(o.wrong[1]) :], None][0]
wrong is None and sys.exit(f"The plan's leaves are {dict(Counter(leaf.name for leaf in plan.hows))}")


own_labels = {x: y for x, y in theirs.items() if isinstance(x, int)}
header, taped = (header := json.loads(next(open(program)))), "tape" in header and s.branches[0].t
addresses = out / (f"tapes/{header['tape']['files'][0]}" if o.once and taped else "tape/addresses")
digits = {
    leaf: ("digit", 7 if o.taped else 3 * formed, *how)
    for n, level in enumerate(taped.levels if taped else ())
    for leaf, how in zip(level, taped.tape.digits(2**n))
}


def dumped(proof, name, kind, digits=1):
    file = out / "out" / f"{proof}{'.proof' * ('.other' not in proof)}.last.{name.replace('/', '_')}"
    raw = np.fromfile(file if file.exists() else f"{file}_1", np.uint8).reshape(
        cards, -1
    )  # The second name is that of a buffer made again.
    if kind == "field":
        words = raw.ravel().view(np.uint64).astype(object)
        return (words[::2] + (words[1::2] << 64)).reshape(cards if words.size % (2 * cards) == 0 else 1, -1)
    if digits == 15:  # limbs, as bf16 numbers
        words = raw.view(np.uint16).astype(object)
        return (
            (1 - 2 * (words >> 15))
            * (words % 128 + 128 * (words % 2**15 > 127))
            * 2 ** (np.maximum(words >> 7 & 255, 1) - 1)
        )
    return (
        raw.view(np.uint32)
        if kind == "planes"
        else sum(
            raw.view(np.int8).reshape(cards, digits, -1)[:, d].astype(np.int64 if digits < 8 else object) << 8 * d
            for d in range(digits)
        )
    )


def held(array, kind):
    """What the prover has in place of the plan's array."""
    return dumped(proved, theirs.get(array.buffer.name, array.buffer.name), kind)


def unkeyed(leaf, read):
    """What rests on no stream and no coin."""
    global proved
    if o.whole:
        proved, own = f"{proved}.proof.other", proved
        other, proved = read(), own
        assert np.array_equal(other, read()), f"{leaf} depends on the proof's key"
        unkeyed.found.append(leaf)
    return read()


unkeyed.found = []


def secret(key, label, card, j):
    return blake2b(
        b"".join(int(x).to_bytes(8, "little") for x in (j, label, card)) + bytes([45]), key=keys[key]
    ).digest()


def stream(label, card, n, planned=True, key="proof"):
    for j in range(-(-n // 4)):
        block = secret(key, own_labels.get(label, label) if planned else label, card, j)
        yield from [int.from_bytes(block[i : i + 16], "little") for i in range(0, 64, 16)][: n - 4 * j]


def drawn(lines, name):
    """A buffer of requests' masks, by card. A request in several places has the sum of their masks."""
    [size] = [x["n"] for x in lines if x.get("name") == name] or [2**16]
    line = [{}, *(x for x in lines if x.get("out") == name or x.get("op") == "sum" and x["out"]["b"] == name)][-1]
    if line.get("op") in ("const", "layout"):
        return [line["data"]] * cards if "data" in line else dumped(proved, name, "planes")
    if line.get("op") != "sum":
        return [[*stream(line["label"], 0, size, False)] if "label" in line else [0] * size] * cards
    [part], by, each = line["in"], line["out"].get("l"), {x["name"] for x in lines if x.get("each")}
    out = [[0] * size for _ in range(cards)] if name in each else [[0] * size] * cards
    parts, listed = drawn(lines, part["b"]), by and drawn(lines, by["b"])
    for card, *at in np.ndindex(cards if "c" in part or part["b"] in each else 1, *line["dims"]):
        place = lambda x: x.get("o", 0) + x.get("c", 0) * card + np.dot(at, x["s"])
        out[card][place(line["out"]) + (line["out"]["ls"] * listed[card][place(by)] if by else 0)] += parts[card][place(part)]
    return out


def sealed(x, lines, proof):
    """The root of the requests, receipts and openings, byte for byte."""
    read = lambda name, key: [bytes.fromhex(json.loads(r)[key]) for file in out.glob(name) for r in open(file)]
    receipts, openings, n = read("out/receipts", "receipt"), read("out/openings", "opening"), x["count"]
    masks, verdicts = (
        [(y % PRIME).to_bytes(16, "little") for y in drawn(lines[: lines.index(x)], x.get(key, {}).get("b", ""))[0]]
        for key in ("masks", "verdicts")
    )
    blocks = [[secret("proof", x["salt"], 0, 3 * i + j) for j in range(3)] for i in range(n)]
    names, reads = [H(c[:32] + bytes(32), 26) for *_, c in blocks], [y[2][32:] + v for y, v in zip(blocks, verdicts)]
    verdicts = [H(y, 24) if "verdicts" in x else bytes(32) for y in reads]
    owns = [(a[:40] + mask, b[:40] + bytes(20)) for (a, b, _), mask in zip(blocks, masks)]
    asked = [*map(json.loads, open(file))] if (file := keep / "request" if o.apart else out / "requests").exists() else []
    words = lambda *x: np.array(x, "<u4").tobytes()
    texts = {
        r.get("number", i): words(9 + len(r["prompt"]))
        + bytes.fromhex(r["seed"])
        + words(r["temperature"], *r["prompt"], len(r["reply"]), *r["reply"])
        for i, r in enumerate(asked)
    }
    requests = [H(a + H(b, 23) + texts.get(i, bytes(8)), 6) for i, (a, b) in enumerate(owns)]
    level, paths, up = [H(b"".join(y), 22) for y in zip(requests, names, verdicts)], [b""] * n, 0
    while level[1:]:
        paths = [y + b"".join(level[i >> up ^ 1 :][:1]) for i, y in enumerate(paths)]
        level, up = [H(b"".join(y)) if y[1:] else y[0] for y in batched(level, 2)], up + 1
    served = {int.from_bytes(y[1:5], "little"): y for y in receipts}
    assert proof[2:66] == level[0] + bytes(32), "another root of requests"
    assert all(
        y == b"\0" + words(i) + names[i] + verdicts[i] + b"".join(owns[i]) + paths[i] for i, y in served.items()
    ), "a receipt is another"
    assert openings == [
        words(i) + b"".join(y) for i, y in enumerate(zip(requests, names, reads, paths)) if "verdicts" in x
    ], "an opening is another"
    assert not any(y[at:][:16] in proof for three in blocks for y in three for at in (0, 32)), "a request's salt shows"
    print(len(served), "receipts and", len(openings), "openings are the streams'")


def salts():
    """The salts of opened leaves and of receipts, and the stacks' tails, come from streams of their own."""
    lines, shown = [*map(json.loads, open(program))], b"".join(x.read_bytes() for x in out.glob(f"out/{proved}.proof"))
    found = [
        secret(
            (
                ("master" if "/" in x["stack"] else "weights") + "2" * ("safeguard" in x["stack"])
                if "stack" in x
                else "proof"
            ),
            x["salt"],
            0,
            i,
        )[:32]
        for x in lines
        if x.get("op") == "open" and "salt" in x and "more" not in x
        for i in set(np.fromfile(out / f"out/{proved}.proof.last.{x['pos']}", np.uint32))
    ]
    assert all(shown.count(x) == 1 for x in found), "a leaf has another salt"
    for x in (x for x in lines if x.get("op") == "batch"):
        sealed(x, lines, shown)
    labels = [
        x.get("salt", x.get("label"))
        for x in lines
        if x.get("key") == "proof" or x.get("op") in ("commit", "batch") and "salt" in x
    ]
    setup = [
        x | {"in": name}
        for stack, (file, name) in [*setups.items()][:2]
        for x in map(json.loads, open(file))
        if ("2" in x.get("key", "") or x.get("stack") == "safeguard") == (stack == "safeguard")
    ]
    labels += [
        *{x["salt"] for x in setup if "salt" in x},
        *{(x["tag"], x["key"]): x["label"] for x in setup if x.get("op") == "random"}.values(),
    ]
    assert len({0, *labels}) > len(labels), "two streams share a label"
    for x, name in (
        (x, name)
        for x in setup
        if x.get("op") == "random" and x["key"] != "master2"
        for name in [x["in"], "master"][: 1 + bool(o.once and setups[o.once][1] == x["in"])]
    ):
        tails = dumped(name, x["out"], "field")
        assert all(
            [*tails[card]]
            == [
                *stream(
                    x["label"],
                    card,
                    tails.shape[1],
                    False,
                    x["key"].replace("weights", "master") if name == "master" else x["key"],
                )
            ]
            for card in range(cards)
        ), "other tails"
    for x in (x for x in setup if o.once and x.get("op") == "commit" and x["stack"] == o.once and "salt" in x):
        assert shown.count(secret("master" + "2" * (o.once == "safeguard"), x["salt"], 0, x["n"])[:32]) == 1, "the seal has another salt"
    print(len(found), "salts and the stacks' tails are the streams'")


def public(leaf, values):
    runs = [(len(x), " ".join(map(str, map(int, x)))) for x in batched(values, 2**16)]
    data[new := Leaf(leaf.name, leaf.shape, True)] = "dense", prod(leaf.shape), *(text for _, text in runs)
    assert sum(n for n, _ in runs) == prod(leaf.shape), leaf
    return new


def in_rooms(t):
    """A table's words, with zeros past the live sizes."""
    if not hasattr(t, "region"):
        return dumped(proved, t.planes.buffer.name, "planes")
    (planes, _, R), parts = t.region.laid(t), [[x[1:] for x in parts_of(n)] for n in t.shape]
    inside, words = planes.buffer is t.region.planes.buffer, np.zeros(
        (cards, *(room for x in parts for room, _ in x), t.R), np.uint32
    )
    j1, a, j2 = ([n for _, n in x] for x in parts)
    if n := prod(j1 + a + j2) * bool(alive(t.shape[1])):
        x = dumped(proved, planes.buffer.name, "planes")[:, alive(planes.offset) :][:, : n * R].reshape(
            cards, prod(j1), *((prod(j2), prod(a)) if inside else (prod(a), prod(j2))), R
        )
        words[(slice(None), *map(slice, j1 + a + j2))] = (x.swapaxes(2, 3) if inside else x)[..., : t.R].reshape(
            cards, *j1, *a, *j2, t.R
        )
    return words


def table(T, kind, *how):
    """Holds its bits by way of words, with the places last: most sums run along these."""
    if kind == "witness":
        t = tables[T]
        read = lambda: in_rooms(theirs[t] if theirs else t)
        words = (read() if T in seconds.values() else unkeyed(T, read)).reshape(-1, T.shape[1], t.places, t.R).transpose(3, 1, 0, 2)
        words = (
            public(Leaf("words", T.shape[2::-1]), words.ravel().tolist())
            if words.any()
            else define("words", indices(T.shape[2::-1]))
        )
    else:
        (*vs, lane), _, terms = how
        words = array("words", vs[::-1], *(in_words(t, lane) or (POWERS(lane) * t).sum(lane) for t in map(own, terms)))
    return packed(T.name, words)


def packed(name, words):
    vs = indices((*words.shape[::-1], 32))
    leaf = define(name, vs, *[(bits := word_bits(words))(*vs[::-1])] * (words in data or bool(words.move[3])))
    words_of[leaf], bits_of[leaf] = words, bits
    return leaf


def in_words(t, lane):
    """The term's sum over the lanes under powers of 2, if only one factor has lanes, and its words are at hand."""
    match [f for f in t.fs if lane in f.vars]:
        case [f] if (
            f.leaf in words_of and f.args[-1].alone == lane and not any(lane in a.weights() for a in f.args[:-1])
        ):
            return t._replace(fs=tuple(words_of[f.leaf](*f.args[-2::-1]).fs[0] if g is f else g for g in t.fs))


def weights_rows(V, stack, setup=None):
    rows, (file, name) = [], setups[stack]
    declared, setup = {x["name"]: x for x in map(json.loads, open(file)) if x.get("op") == "buf"}, setup or name
    lines = map(json.loads, open(file)) if stack == "index" else master_lines(file)
    for line in (x for x in lines if x.get("op") == "commit" and x["stack"] == stack):
        tails = (
            iter(
                dumped(setup, line["tail"]["b"], "field")
                .reshape(cards, -1, line["tails"])
                .swapaxes(0, 1)
                .reshape(-1, line["tails"])
            )
            if line["tails"]
            else repeat(np.zeros(0, int))
        )
        for part in line["parts"]:
            body = dumped(name, part["b"], declared[part["b"]]["kind"], declared[part["b"]].get("digits"))
            for row, card in np.ndindex(part["rows"], cards):
                rows.append(
                    (
                        next(tails),
                        body[card, part.get("o", 0) + part.get("c", 0) * card + part["stride"] * row :][: part["len"]],
                    )
                )
    [T] = {len(tail) for tail, _ in rows}
    runs = range(0, V.shape[0] - T, 1024)
    columns = (
        lambda n, first, end: np.array([np.pad(x := row[n][first:end], (0, end - first - len(x))) for row in rows])
        .T.ravel()
        .tolist()
    )
    return public(
        V,
        chain(
            columns(0, 0, min(T, V.shape[0])),
            chain.from_iterable(map(columns, repeat(1), runs, [*runs[1:], runs.stop])),
        ),
    )


keys = {"proof": bytes([1] * 32), "master": bytes([2] * 32), "weights": bytes([3] * 32)}
keys |= {f"{name}2": key for name, key in keys.items()}
salts()
stacks = {x.V: [name] for x, name in ((b.given, "weights"), (b.guard, "safeguard"), (b.third, "index")) if x}
if o.once:  # The proof runs on the master, and a leaf of tails takes the first columns.
    copy = setups[o.once][1]
    stacks = {x: [o.once, setup] for x, setup in zip([b.given.V, *b.provers_own], ("master", "master", copy, copy))}
    stacks |= {b.third.V: ["index"]} if b.third else {}
tables = {T: t for t, T in b.references.items()}
matrices = {
    x for move in whole.moves if move[0] == "draw" for x, _, how in move[3] if how[0] in ("lanes", "matrix")
} | {x for x in s.index.leaves if x.name == "K"}
in_columns = {x.words.of: x.in_columns for x in b.roots.values()}
natural = {
    b.natural(t, X): b.reference(t.handle)
    for t in getattr(b.F, "tables", ())
    for X in (b.reference(t.handle), b.near(t.handle))
}
seconds = {
    b.reference(b.seconds(copy).handle): b.reference(copy.beside.handle) for copy in getattr(b.F, "exact_copies", ())
}
advice = {b.advice(w.part): b.once.words[w.part].array for w in b.all_advice}
labels = {H: x.b[n] for x in getattr(b, "named_pairs", list)() for n, H in x.H.items()}
carried = [x for r in getattr(b.F, "regions", ()) for x in (r.carried.numbers if r.carried else ())]
numbers = {b.committed_number(x): x for x in carried}
areas = {
    area: x
    for x in carried
    for area in [b.areas[b.array(x, dict.fromkeys(x.axes, 0) | {"card": 0}).leaves[0]][x.offset]]
}
done, checks, fillers, words_of, bits_of, changed = set(), [], stream(0, 0, 10**6), {}, {}, []
totals = {T: s.opened[T] for *_, s in grams.values() for T in s.T.values() if T in s.opened}

LIMBS = max(
    [
        10,
        *(x.shape[-1] // 64 + 1 for x in plan.hows if x.name == "bits of totals"),
        *(x.shape[-1] // 8 for x in plan.hows if x.name == "bytes"),
    ]
)
POWERS = constants(*(2**n for n in range(64)))
MIX = public(Leaf("mix", (512,)), (int.from_bytes(os.urandom(15)) for _ in range(512)))
ANYWHERE = Var("anywhere", 2**40)
five_terms = by_field(lambda: define("one", [ANYWHERE], ONE, *(tie(ANYWHERE, ANYWHERE.top - n) for n in range(4))))


def array(name, vs, *terms):
    """A definition that is worked out once. The kernel's program unfolds a large one at each use, unless it stands beside a sum of five terms."""
    large = volume(vs) > 2**22 or any(sum(hasattr(f.leaf, "own_parts") for f in t.fs) > 1 for t in terms)
    if (
        large
        and name.startswith(("factors", "products", "operand", "folded", "on the line", "nodes"))
        and 1 < volume(vs[:-1]) <= (2048 if name == "nodes" else 512)
    ):
        return in_parts(name, vs, terms, len(vs) - 1)
    leaf = define(name, vs, *terms)
    if (
        vs
        and vs[-1].size == 32
        and not FIELD[-1]
        and terms
        and len(vs) > 3
        and name != "few sums"
        and all(words := [in_words(t, vs[-1]) for t in terms])
    ):
        if re.match("near (?!matrix)|blank|all bits", str(name)):  # The plan shows that these are bits.
            return packed(name, array("words", vs[-2::-1], *words))
        if volume(vs) <= 2**22 and any(sum(f.kind != "tie" for f in t.fs) > 1 for t in terms):
            leaf = define(name, vs, five_terms()(tuple(vs)) * leaf(*vs))
        words_of[leaf] = define("words", vs[-2::-1], *words)
        return leaf
    return (
        leaf
        if volume(vs) <= 4096 or name in ("planes", "cube", "K of planes", "wholes")
        else define(name, vs, five_terms()(tuple(vs)) * leaf(*vs))
    )


def in_parts(name, vs, terms, n):
    """It unfolds all of more than 2^22 entries, so each value of the first n variables gets a definition of its own."""
    own_parts = {
        at: array(name, vs[n:], *(of_parts(t.at(dict(zip(vs, at)))) for t in terms))
        for at in np.ndindex(*(v.size for v in vs[:n]))
    }
    leaf = define(name, vs, *(product(map(tie, vs, at)) * x(*vs[n:]) for at, x in own_parts.items()))
    leaf.own_parts = n, own_parts
    return leaf


def of_parts(t):
    fs = []
    for f in t.fs:
        n, its = getattr(f.leaf, "own_parts", (0, None))
        fs.append(
            rules.factor((f.kind, its[tuple(a.c for a in f.args[:n])]), f.args[n:])
            if its and not any(a.ms for a in f.args[:n])
            else f
        )
    return t._replace(fs=tuple(fs))


@by_field
def folded(f, vs, past):
    """The factor f on vs, with each variable's low bits summed under the coins past[i]."""
    if not (i := next((i + 1 for i, ks in enumerate(past) if ks), 0)):
        return array("operand", vs, own(Term(fs=(f,))))
    *ks, k = past[i - 1]
    before = folded(f, vs, (*past[: i - 1], tuple(ks), *past[i:]))
    new = [Var(f"at {n}", -(-size // 2) if n == i - 1 else size) for n, size in enumerate(before.shape)]
    return array(
        "folded", new, (bit(k, 0, c := Var("low", 2)) * before(*new[: i - 1], (new[i - 1], c), *new[i:])).sum(c)
    )


@cache
def halves(leaf, i):
    """In the last round the low bits have their coins already."""
    new, low = [Var(f"at {n}", 2 if n == i else size) for n, size in enumerate(leaf.shape)], Var(
        "low", 1 << (leaf.shape[i] - 1).bit_length() - 1
    )
    return define("halves", new, leaf(*new[:i], (new[i], low), *new[i + 1 :]).sum(low))


@by_field
def on_line(leaf, i, line):
    new, c = [Var(f"at {n}", -(-size // 2) if n == i else size) for n, size in enumerate(leaf.shape)], Var("low", 2)
    return array("on the line", new, (line(c) * leaf(*new[:i], (new[i], c), *new[i + 1 :])).sum(c))


def at(t, k, rest, x):
    """The term with x for the coin k, summed over the later coins. In G, x is a polynomial in T."""
    line = elements(1 ^ x, x) if (third_field := third and FIELD[-1] is third.G) else constants(1 - x, x)
    coins, fs, scale, bound = (
        {v: [f.head[1] for f in t.fs if f.kind == "bit" and v in f.vars] for v in t.bound},
        [],
        t.coef,
        {},
    )
    for n, f in enumerate(f for f in t.fs if f.kind != "bit"):
        if f.kind == "pow" and (f.head[1] == k or f.head[1] in rest):
            if f.head[1] == k and third_field:
                fs += elements(x)(0).fs * f.head[2]
            elif f.head[1] == k:
                scale *= x ** f.head[2]
            continue
        vs = tuple(f.vars)
        leaf, args = folded(f, vs, tuple(tuple(c for c in coins[v] if c[0] < k[0]) for v in vs)), []
        for i, (v, size) in enumerate(zip(vs, leaf.shape)):
            later, now = tuple(c for c in coins[v] if c in rest), k in coins[v]
            if now and not later and size > 2:
                leaf, size = halves(leaf, i), 2
            high = (
                Var(f"from {k[0] - later[0][0]}" if later else "end", -(-size // 2) if now else size) if coins[v] else v
            )
            if now and prod(leaf.shape) > 2**14:
                leaf, now = on_line(leaf, i, line), False
            args.append((high, c := Var(f"bit {n} {i}", 2)) if now else high)
            bound |= dict.fromkeys(args[-1] if now else [high])
            fs += line(c).fs if now else ()
        fs += leaf(*args).fs
    return Term(scale, tuple(bound), tuple(fs))


def coefficients(k, rest, terms, D, PRIME=PRIME):
    values = [define("value", [], *(at(t, k, rest, x) for t in terms)) for x in range(D + 1)]
    e, out = Var("e", D + 1), []
    for x, value in enumerate(values):
        poly = [Fraction(1)]
        for y in (y for y in range(D + 1) if y != x):
            poly = [(a - y * c) / (x - y) for a, c in zip([0, *poly], [*poly, 0])]
        out += [
            c.numerator * pow(c.denominator, -1, PRIME) % PRIME * tie(e, n) * value() for n, c in enumerate(poly) if c
        ]
    return define("coefficients", [e], *out)


@cache
def elements(*xs):
    return third.element(public(Leaf("elements", (len(xs), 2)), (w for x in xs for w in (x % 2**64, x >> 64))))


@cache
def times(a, b):
    return reduce(lambda y, bit: y << 1 ^ (y >> 126) * (2**127 + 2**63 + 1) ^ a * int(bit), bin(b)[2:], 0)


@cache
def inverse(a):
    return reduce(lambda y, bit: times(times(y, y), a if bit == "1" else 1), bin(third.ORDER - 1)[2:], 1)


def in_G(leaf, kind, *words):
    """A leaf that is made in G."""
    if kind == "exp":
        if logs := [
            [f for f in t.fs if getattr(f.leaf, "kind", 0) == 3] for t in words[1] if any(x.kind == 3 for x in t.leaves)
        ]:  # Each picks one factor or none.
            with in_field(third.G):
                picks = [
                    (own(t._replace(fs=tuple(g for g in t.fs if g is not f))), third.element(value(f.leaf.of))(*f.args))
                    for t, [f] in zip(words[1], logs, strict=True)
                ]
                factors = [
                    define("factor", t.free, pick._replace(fs=pick.fs + x.fs), *[ONE, pick] * bool(pick.fs))(*t.free)
                    for t, (pick, x) in zip(words[1], picks)
                ]
                return define(leaf.name, words[0], product(factors)).of
        with in_field(third.Z):
            body = list(map(own, words[1]))
        return third.exp(leaf.name, words[0], *body).of
    if kind == "pairs":
        (first, *rest), h = b.tape[leaf].terms, Var("half", 2)
        pool = lambda f: rules.factor((f.kind, pairs(f.leaf)), (*f.args, h.aff)) if hasattr(f.leaf, "label") else f
        return array(
            leaf.name, [first.fs[0].args[0].alone, h], *(-t._replace(fs=tuple(map(pool, plain(t).fs))) for t in rest)
        )
    with in_field(third.G):
        if kind == "sumG":
            return define(leaf.name, words[0], *map(own, words[1])).of
        if kind == "thirdStack":
            entries = [[third.element(words[1])(at) * u, *rest] for at, [u], rest in words[2]]
            return define(
                leaf.name,
                [e := Var("entry", len(entries))],
                *(tie(e, n) * own(t) for n, terms in enumerate(entries) for t in terms),
            ).of
        _, k, rest, terms, D = words
        e, out = Var("e", D + 1), []
        for x in range(D + 1):
            poly = [1]
            for y in (y for y in range(D + 1) if y != x):
                poly = [times(a ^ times(y, c), inverse(x ^ y)) for a, c in zip([0, *poly], [*poly, 0])]
            out.append(elements(*poly)(e) * define("value", [], *(at(t, k, rest, x) for t in terms))())
        return define("coefficients", [e], *out).of


def plain(t):
    """An element that is 0 or 1 as its low word."""
    return t._replace(
        fs=tuple(
            f.leaf.of(*f.args, *[0] * (len(f.leaf.of.shape) - len(f.args))).fs[0] if isinstance(f.leaf, View) else f
            for f in t.fs
        )
    )


@cache
def pairs(x):
    return public(
        Leaf(x.name, (*x.shape, 2)),
        (w for y in stream(x.label, 0, x.shape[1]) for w in (y % 2**64, y >> 64 & 2**63 - 1)),
    )


@cache
def listed_labels(level):
    """The model's gates, classes and labels, in the order of this level's variables."""
    found, run = np.load(out / "labels.npy"), b.F.regions[0].run
    if level == "stacked":
        x = found[:, :, :, run.band_of, run.block_of] * np.reshape(run.exists, (-1, 1, 1))
        return x.swapaxes(-1, -2).reshape(len(x), -1)
    x = (
        found.reshape(len(found), cards, run.seats, run.layers, *found.shape[3:])
        .transpose(0, 3, 2, 1, 4, 6, 5, 7)
        .reshape(len(found), run.layers, -1, run.tokens, run.tokens)
    )
    return (x if level == "flat" else x[:, [*map(str, run.regions)].index(level)].swapaxes(1, 2)).reshape(len(x), -1)


def as_list(leaf, vs, ys, targets, *known):
    """A one-hot that is too long to write out. Each known leaf is the sum of its weights under it."""
    data[picks := Leaf("picks", (len(targets), volume(ys) + 1), True)] = "pick", targets.tolist()
    new = define(leaf.name, [*vs, *ys], picks(tuple(vs), tuple(ys)))
    new.picks = picks, len(vs)
    checks.extend((leaf, equal(value(x)(*vs), (new(*vs, *ys) * weight).sum(*ys))) for x, weight in known)
    return new


def pairs_by_label(leaf):
    [t], S = leaf.claim.terms[1:], b.stacked(b.F.regions[0].run)
    H, vs = t.leaves[-1], indices(leaf.shape)
    gate, later, *own = listed_labels("stacked")
    vs, (*c, y) = vs[:5], vs[5:]
    numbers = lambda v: public(Leaf("numbers", (v.size,)), range(v.size))(v)
    targets = np.where(gate, later * y.size * len(c) + own[int(H.label.name.rpartition("b")[2])], volume([*c, y]))
    return as_list(leaf, vs, [*c, y], targets, (S.gate, ONE), (H.label, numbers(y)), *((S.cls, numbers(v)) for v in c))


def one_hot(leaf, label):
    """By the label's bits, six at a time."""
    *vs, y = indices(leaf.shape)
    if y.size > 4096:
        level, n = re.fullmatch(r"(.*)[ /]b(\d+)", label.name).groups()
        return as_list(
            leaf,
            vs,
            [y],
            listed_labels(level)[2 + int(n)],
            (label, public(Leaf("numbers", (y.size,)), range(y.size))(y)),
        )
    its, halves = word_bits(value(label)), []
    for first in 0, 6:
        ks = [Var(f"bit {first + n}", 2) for n in range(6)]
        each = [
            define("is", [*vs, k], tie(k, 0), -tie(k, 0) * its(first + n, *vs), tie(k, 1) * its(first + n, *vs))(*vs, k)
            for n, k in enumerate(ks)
        ]
        halves.append(
            array("half", [*vs, c := Var(f"half {first}", 64)], (tie(c, tuple(ks[::-1])) * product(each)).sum(*ks))(
                *vs, c
            )
        )
    return array(
        leaf.name,
        [*vs, y],
        (tie(y, (halves[1].free[-1], halves[0].free[-1])) * product(halves)).sum(
            halves[0].free[-1], halves[1].free[-1]
        ),
    )


@by_field
def residues(leaf):
    *_, params, body = leaf.move[1][:5]
    done.add((x := array(leaf.name, params, *map(own, body))).of)
    return x


def reduced(f):
    """Modulo a prime, a long number is quicker to get from its definition."""
    if isinstance(f.leaf, Long) and (f.leaf.of.move or "none")[0] == "ghost" and f.leaf.of is not wrong:
        return dyadic(Fraction(2) ** (f.leaf.of.move[1][5] - f.leaf.g)).inside(residues(f.leaf.of)(*f.args[:-2]))
    return Term(fs=(f,))


def unfolded(f):
    """The list behind a long one-hot, which the kernel's program finds only where it stands bare."""
    if not (found := getattr(of := getattr(f.leaf, "of", f.leaf), "picks", None)):
        return f
    picks, n = found
    flat = tuple(
        reduce(lambda a, x: a * x[0] + x[1], zip(of.shape[part], f.args[part], strict=True), aff(0))
        for part in (slice(n), slice(n, None))
    )
    return rules.factor((f.kind, picks if of is f.leaf else seen_as(picks, f.leaf.kind, picks.shape)), flat)


def own(t):
    """On public leaves."""
    if [x.name for x in t.leaves[:1]] == [
        "wholes"
    ]:  # It is sparse, so its parts are summed one at a time, the columns first.
        (W, rows, columns), (params, parts), total = t.fs, value(t.leaves[0]).move[2:], []
        for part in parts:
            (row, col), x = (f.args[1] for f in part.fs[:2]), Term(fs=part.fs[2:])
            inner = (x * value(columns.leaf)(columns.args[0], col)).sum(*(v for _, v in col.ms))
            total.append(
                (array("by columns", inner.free, inner)(*inner.free) * value(rows.leaf)(rows.args[0], row)).sum(
                    *(v for v in part.bound if v in inner.free)
                )
            )
        return t.coef * define("parts", t.free, *total)(*t.free)
    t = Term(t.coef, t.bound).inside(product(map(reduced, t.fs))) if FIELD[-1] else t
    fs = (
        (
            value(f.leaf)(*f.args[:-2]).fs[0]
            if isinstance(f.leaf, Long)
            else unfolded(rules.factor((f.kind, value(f.leaf)), f.args)) if f.leaf else f
        )
        for f in t.fs
    )
    return t._replace(
        fs=tuple(
            (
                view(bits_of[f.leaf.of])(*f.args[::-1]).fs[0]
                if isinstance(f.leaf, View) and f.leaf.of in bits_of and not (f.leaf.kind or FIELD[-1])
                else f
            )
            for f in fs
        )
    )


def by_claim(claim):
    first, *rest = claim.terms
    return array(first.leaves[0].name, [a.alone for a in first.fs[0].args], *(own(-t) for t in rest))


@cache
def on_words(leaf):
    leaf = getattr(leaf, "of", leaf)
    return leaf in stacks or leaf.move is not None and leaf not in sent and any(map(on_words, leaf.reads))


seen_as = cache(View)


@cache
def value(leaf):
    """A public leaf with the value that the plan's prover holds."""
    if isinstance(leaf, View):
        with in_field(None):
            of = value(leaf.of)
        return (
            leaf
            if of is leaf.of
            else Long(of, leaf.g) if isinstance(leaf, Long) else seen_as(of, leaf.kind, leaf.shape)
        )
    if leaf in matrices:  # A single entry is slow to get.
        return array("matrix", vs := indices(leaf.shape), leaf(*vs))
    if (
        leaf in sent
        or leaf in done
        or leaf in whole.public
        and not on_words(leaf)
        or (leaf.shown or leaf.veiled)
        and not leaf.move
    ):
        return leaf
    if leaf is wrong:
        x = words_of[right] if (right := made(leaf)) in bits_of else right
        changed.append(x := array("wrong", vs := indices(x.shape), x(*vs), product(tie(v, v.top) for v in vs)))
        return packed("wrong", x) if right in bits_of else x
    return made(leaf)


def word_bits(a):
    return b.ghost(bits := Leaf("bits", (64, *a.shape), True), ("is", bits, "bits", a, a.tops), [a])


def binary(name, a, k, *vs):
    low = word_bits(a)(i := Var("bit of a word", 64), *vs)
    high = word_bits(define("high word", vs, *(pow(2, -64, PRIME) * t for t in (a(*vs), -(POWERS(i) * low).sum(i)))))
    return array(name, [k, *vs], (tie(k, i) * low).sum(i), *[(tie(k, 64 + i) * high(i, *vs)).sum(i)] * (k.size > 64))


@cache
def in_cube():
    """Whether eq(X, c) eq(X, d) has the monomial e."""
    return public(
        Leaf("in the cube", (27, 8, 8)),
        (
            all((x == y == 0, x != y, True)[e // 3**n % 3] for n in range(3) for x, y in [(c >> n & 1, d >> n & 1)])
            for e, c, d in np.ndindex(27, 8, 8)
        ),
    )


def as_number(t):
    """A term that only moves words or bits. Where these don't meet, they add up as numbers."""
    ties = [f for f in t.fs if f.kind == "tie"]
    match [f for f in t.fs if f.kind != "tie"]:
        case [f] if t.coef == 1 and f.kind == "leaf" and f.leaf is view(f.leaf.of, WORD):
            return t._replace(fs=(*ties, *value(f.leaf.of)(*f.args).fs))
        case [x, f] if (
            t.coef == 1
            and x.head == ("power", X)
            and f.kind == "leaf"
            and f.leaf is view(f.leaf.of)
            and value(f.leaf.of) in bits_of
            and x.args[0].weights().get(lane := f.args[-1].alone) == 1
        ):
            return in_words(
                Term(
                    1,
                    tuple(v for v in t.bound if v != lane),
                    (*ties, *POWERS(*x.args).at({lane: 0}).fs, *value(f.leaf.of)(*f.args).fs),
                ),
                lane,
            )


def in_E(kind, *words):
    """A leaf that is made in the binary field."""
    if kind == "sum":
        return b.E.define("sum", words[0], *(own(t) for t in words[1] if t.coef)).of
    if kind == "bits":
        return word_bits(value(words[0]))
    if kind == "low" and all(terms := [*map(as_number, words[1])]):
        return array("low", words[0], *terms)
    if kind == "low":
        return define("low", words[0], in_E("sum", *words)(*words[0], 0))
    if kind == "extStack":
        return in_E(
            "sum",
            [e := Var("entry", len(words[1]))],
            [tie(e, n) * t for n, terms in enumerate(words[1]) for t in terms],
        )
    if kind == "extCube":
        (_, ks, rest, terms, _), (e, c, d), sums = words, variables(e=27, this=8, that=8), []
        for t in terms:
            fs = [f for f in own(t).fs if f.head[1] not in (*ks, *rest)]
            v, other = {x: None for f in t.fs if f.kind == "bit" for x in f.vars}
            high, low = variables(high=1 << len(rest), low=v.size >> len(rest) + 3)
            halves = [
                Term(fs=tuple(f for f in fs if (other in f.vars) == (x is other))).at({x: (high, y, low)}).sum(low)
                for x, y in ((v, c), (other, d))
            ]
            both = t.coef * view(in_cube())(e, c, d) * product(b.E.define("half", x.free, x)(*x.free) for x in halves)
            sums.append(both.sum(*both.free[1:]))
        return b.E.define("coefficients", [e], *sums).of
    assert kind == "ghost", kind
    return in_E(*words)


def modulus(q):
    line = next(line for line, round in b.lines.values() if line.op == "prime" and round == q.round)
    return int.from_bytes((out / "out" / f"{proved}.proof.last.{line.writes[0].name}").read_bytes()[-16:], "little")


def of_integers(leaf, kind, *words):
    """A leaf that is made in the rationals or modulo a drawn prime."""
    vs = indices(leaf.shape)
    if kind == "longs":
        (source, numbers), pieces = leaf.drawn_as, []
        every = [
            x >> 32 * i & 2**32 - 1
            for card in range(cards)
            for x in stream(source.label, card, source.shape[1] // 4)
            for i in range(4)
        ]
        return public(
            leaf, (low + (high << 32) for n in numbers for low, high in batched([*every[11 * n : 11 * n + 11], 0], 2))
        )
    if kind == "carries":
        shifts = public(
            Leaf("shifts", (*leaf.shape, *words[0].shape)),
            ((j <= c) * pow(256, j - c - 1, PRIME) for c in range(*leaf.shape) for j in range(*words[0].shape)),
        )
        return define("carries", vs, (shifts(*vs, j := Var("j", *words[0].shape)) * value(words[0])(j)).sum(j))
    if kind == "quotient":  # Its limbs are those of a product, since nothing is left over.
        return of_integers(
            leaf,
            "digits",
            [],
            [pow(modulus(words[0]), -1, 2 ** (64 * words[2])) * t for t in words[1]],
            0,
            64,
            words[2],
            True,
        )
    if (
        kind == "digits"
    ):  # Long numbers are whole polynomials in one another, so their low limbs give all digits that are committed.
        count = min(words[4], LIMBS) if words[3] == 64 else words[4]
        assert words[3] * count <= 64 * LIMBS
        return b.ghost(
            new := Leaf(leaf.name, (*leaf.shape[:-1], count), True),
            ("is", new, kind, words[0], terms := List(map(own, words[1])), *words[2:4], count, words[5]),
            reads(terms),
        )
    with in_field(q := words[0]):
        if kind == "lateCoefs":
            return coefficients(*words[2:], modulus(q)).of
        if kind == "lateMasks":
            return define(
                "masks", vs, (ints(value(*plan.hows[leaf].reads))(*vs, h := Var("h", 6)) * two(64 * h)).sum(h)
            ).of
        if kind == "residue":
            return array(leaf.name, words[1], *map(own, words[2])).of
        entries = words[2] if kind == "lateStack" else [[ints(words[2])(at) * u, *rest] for at, [u], rest in words[-1]]
        return define(leaf.name, vs, *(tie(*vs, n) * own(t) for n, terms in enumerate(entries) for t in terms)).of


def gathered(leaf):
    """The product of its one-hots is a list of targets, from the planes that the prover opens."""
    (*sources, part, cell, entry), ((first, v), *runs), [planes] = leaf.claim.free, leaf.runs, leaf.plane(0).leaves
    n = next(
        n
        for x in (b, s.branches[0])
        for c in [x.F.engine.index.commitment]
        for n in range(len(c.long_rows.tensors))
        if x.weight(c, n) is planes
    )
    t = b.F.engine.index.commitment.long_rows.tensors[n]
    rows = held(t, "int")[:, t.offset + steps(t)].reshape(planes.shape)[:, :, : volume(sources[1:])].astype(int)
    assert all(
        ((rows[:, at : at + x.size].sum(1) == 1) | ~rows[:, first : first + v.size].any(1)).all()
        and rows[:, at : at + x.size].min() == 0
        for at, x in runs
    )
    units = [*accumulate((x.size for x in leaf.digits), mul, initial=1)][:-1] + [cell.size]
    data[picks := Leaf("picks", (volume(sources), part.size * cell.size), True)] = (
        "pick",
        sum((n * rows[:, at : at + x.size].argmax(1) for n, (at, x) in zip(units, runs)), 0 * rows[:, 0])
        .ravel()
        .tolist(),
    )
    return define(
        leaf.name,
        leaf.claim.free,
        (picks(tuple(sources), (part, cell)) * tie(entry, v) * own(leaf.plane(first + v))).sum(v),
    )


def unpadded(leaf):
    """A chain's first sums, table by table."""
    (card, chunk, G, K2, row), [(C, y)], terms = leaf.claim.free, [t.leaves for t in leaf.claim.terms[1:]], []
    C = in_parts("taps", vs := indices(C.shape), [value(C)(*vs)], 1)
    for t in (-t for t in y.claim.terms[1:]):
        *places, a, lane = vs = [x.alone for x in t.fs[-1].args]
        part = in_parts("part", [G, *places, K2], [(value(t.fs[-1].leaf)(*vs) * C(G, K2, a, lane)).sum(a, lane)], 1)
        terms.append((Term(fs=tuple(f for f in t.fs[:-1] if a not in f.vars)) * part(G, *places, K2)).sum(*places))
    return array(leaf.name, leaf.claim.free, *terms)


def true_sums(leaf):
    """A few at a time."""
    (o, *rows), (*rest, t) = leaf.claim.free, [-t for t in leaf.claim.terms[1:]]
    (*signs, U, K), [P], n = t.fs, t.bound, min(8, 2**19 // (t.bound[0].size + 1))
    K = array(
        "K",
        [o, P],
        own(Term(t.coef, fs=tuple(signs)))
        * (by_claim(K.leaf.claim) if K.leaf.move and K.leaf not in matrices else value(K.leaf))(*K.args),
    )
    parts = [
        (
            first + u,
            u,
            array("few sums", [u, *rows], (own(Term(fs=(U,))) * array("K", [u, P], K(first + u, P))(u, P)).sum(P)),
        )
        for first in range(0, o.size, n)
        for u in [Var("few", min(n, o.size - first))]
    ]
    return array(leaf.name, [o, *rows], *map(own, rest), *((tie(o, at) * x(u, *rows)).sum(u) for at, u, x in parts))


def by_pages(leaf):
    """Row values of pages, claim by claim."""
    (card, claim, page, row), t = leaf.claim.free, own(-leaf.claim.terms[1])
    (on_card, kind, V, wide), (k, _, a, lane) = (Term(fs=(f,)) for f in t.fs), (x.alone for x in t.fs[2].args)
    weights = [
        array("weights on pages", [page, lane, a], (kind * V).at({claim: n}).sum(k))(page, lane, a)
        for n in range(claim.size)
    ]
    parts = [array("z", [card, page, row], (on_card * x * wide).sum(*(v for v in t.bound if v != k))) for x in weights]
    return array("z", leaf.claim.free, *(tie(claim, n) * x(card, page, row) for n, x in enumerate(parts)))


def picked(x, targets):
    data[picks := Leaf("picks", (len(targets), *x.shape), True)] = "pick", targets.tolist()
    return array("picked", [(vs := indices(picks.shape))[0]], (picks(*vs) * x(vs[1])).sum(vs[1]))


@cache
def earlier():
    return public(Leaf("earlier", (128, 128)), (j < i for i, j in np.ndindex(128, 128)))


def sums_before(x):
    run, i, j = variables(run=x.shape[0] // 128 + 1, this=128, that=128)
    runs = [sums_before(array("runs", [run], x((run, j)).sum(j)))(run)] if run.top else []
    y = array("before", [run, i], (earlier()(i, j) * x((run, j))).sum(j), *runs)
    return array("before", [n := Var("flat", run.size * 128)], (tie(n, (run, i)) * y(run, i)).sum(run, i))


def pushed(leaf):
    """Weights added up by address, as differences of sums along the sorted addresses."""
    *fs, H = (t := -leaf.claim.terms[1]).fs
    a = np.fromfile(addresses, np.uint32) % leaf.shape[0]
    weights = array(
        "weights",
        [n := Var("flat", a.size)],
        Term(1, t.bound, (*tie(n, H.leaf.shape[1] * H.args[0] + H.args[1]).fs, *own(Term(fs=tuple(fs))).fs)),
    )
    ends = picked(
        sums_before(picked(weights, np.argsort(a))), np.searchsorted(np.sort(a), np.arange(leaf.shape[0] + 1))
    )
    return array(leaf.name, [v := Var("address", leaf.shape[0])], ends(1 + v), -ends(v))


def solution(leaf, claims):
    """The prover's cells. The gates are tried here, and the inputs by the kernel's program."""
    tape, name = (header["tape"], [x["cells"] for x in map(json.loads, open(program)) if x.get("op") == "handover"][0])
    W, a = dumped(proved, name, "field"), np.fromfile(addresses, np.uint32).reshape(cards, 2, -1)
    products, cell, gate = W.ravel()[a[:, 0] % W.size] * W.ravel()[a[:, 1] % W.size], 0, 0
    for fan, n in zip(FANS, (n << tape["unit"] for n in tape["blocks"])):
        assert (
            W[:, cell : cell + n] == products[:, gate : gate + fan * n].reshape(cards, n, fan).sum(2) % PRIME
        ).all(), "the cells don't solve the tape"
        cell, gate = cell + n, gate + fan * n
    new = public(leaf, W.ravel())
    checks.extend((leaf, Claim(map(own, rules.renamed(claim, {leaf: new}).terms))) for claim in claims[len(FANS) :])
    return new


@cache
def mixed(wide):
    p, c, row, lane = indices(wide.shape)
    return array("mixed rows", [lane, c, p], (MIX(row) * value(wide)(p, c, row, lane)).sum(row))


def gram(leaf, laid, i, state):
    """The prover's, tried at a random vector."""
    G, (G_term, *terms) = (held(laid, "field").reshape(-1, *leaf.shape)[i], state.opened.get(leaf, leaf.claim).terms)
    assert (G == G.T).all() and len(G) <= 512
    (row, col), new = [a.alone for a in G_term.fs[0].args], public(leaf, G.ravel())

    def mix(f):
        if len(f.args) == 4:
            return mixed(f.leaf)(f.args[3], f.args[1], f.args[0])
        return product([own(Term(fs=(f,))), *map(MIX, on := [v for v in (row, col) if v in f.vars])]).sum(*on)

    checks.append(
        (
            leaf,
            Claim(
                [
                    (G_term.coef * MIX(row) * MIX(col) * new(row, col)).sum(row, col),
                    *(Term(t.coef, t.bound).inside(product(map(mix, t.fs))) for t in terms),
                ]
            ),
        )
    )
    return new


def from_rests(leaf, vs, found):
    """A total program's scores, from s - 128 c_0 and each c_l - 16 c_(l + 1)."""
    n = found.shape[-1] - 1
    if leaf.name[-1] == "s":
        c = reduce(lambda above, x: x + 16 * above, np.moveaxis(found[..., :0:-1], -1, 0).astype(object))
        return public(leaf, (found[..., 0] + 128 * c).ravel() % PRIME)
    raised, below = public(Leaf("rests", leaf.shape), (found[..., 1:] + 2**20).ravel()), Var("below", n)
    powers = public(Leaf("powers", (n, n)), ((l >= r) * pow(16, l - r, PRIME) for r, l in np.ndindex(n, n)))
    terms = raised(*vs[:-1], below) * powers(vs[-1], below), -(2**20) * powers(vs[-1], below)
    return in_parts(leaf.name, vs, [t.sum(below) for t in terms], 3)


def made(leaf):
    how = plan.hows.get(leaf)
    kind, *words = how.words if how else ("body",)
    vs = [Var(f"own {n}", size) for n, size in enumerate(leaf.shape)]
    if (
        leaf in in_columns
    ):  # Its definition goes by way of 128 bits a word, and the kernel has shown this one to be equal.
        [left], right = in_columns[leaf].terms[0].fs, in_columns[leaf].terms[1]
        return in_E("sum", vs[:-1], placed(vs[:-1], left.args, -right))
    if leaf in grams and prod(leaf.reads[0].shape) > 2**20:
        return gram(leaf, *grams[leaf])
    if leaf in totals:
        return by_claim(totals[leaf])
    if words[:1] == ["such"]:
        return solution(leaf, words[3])
    if leaf in digits:  # The opened columns hold the rows to the file.
        data[hot := Leaf(leaf.name, (volume(vs[:2]), vs[2].size), True)] = digits[leaf]
        return define(leaf.name, vs, hot(vs[:2], vs[2]))
    if leaf.name == "true polynomial":  # It takes long, and the prover's own check tests it at a point.
        return public(leaf, held(leaf.array, "field").ravel())
    if leaf in counts:  # The verifier tests these.
        return public(leaf, unkeyed(leaf, lambda: held(counts[leaf], "field")).ravel())
    if leaf in advice:
        return public(leaf, unkeyed(leaf, lambda: held(advice[leaf], "int")[:, : volume(vs[1:])]).ravel())
    if x := numbers.get(leaf) or areas.get(
        leaf
    ):  # The prover cuts a fold's sum by places of bytes, and the plan by value.
        words = held(x, "field")[:, x.offset : x.offset + x.size]
        return public(leaf, (words if leaf in numbers else words.T).ravel())
    if leaf.name == "raised words" and (x := [x for x in numbers if x.made.terms[1].leaves == leaf.move[3][0].leaves]):
        return define(leaf.name, vs, value(*x)(0, *vs), leaf.move[3][-1])
    if leaf.name == "pairs by label" and leaf.shape[-1] > 4096:
        return pairs_by_label(leaf)
    if score := re.fullmatch(
        r"layer(\d+)/pairs/([cs])", leaf.name
    ):  # These take long, and the prover's own check ties them to the tables.
        found = np.load(out / "labels.npy.scores.npy")[int(score[1])].transpose(3, 2, 1, 4, 0)
        if found.shape[-1] > 2:
            return from_rests(leaf, vs, found)
        return public(leaf, found[..., "cs".index(score[2])].astype(object).ravel() % PRIME)
    if leaf is getattr(b, "sign_bits", None):
        x = b.F.engine.index
        blocks = b"".join(secret("master2", SIGNS, 0, j) for j in range(-(-x.period // 512)))
        bits = np.unpackbits(np.frombuffer(blocks, np.uint8), bitorder="little")[: x.period]
        return public(leaf, bits.reshape(-1, cards, x.run).swapaxes(0, 1).ravel().tolist())
    if leaf.name == "pushed":
        return pushed(leaf)
    if leaf.name == "true sums" and "all bits" in map(str, leaf.reads):
        return true_sums(leaf)
    if leaf.name == "z" and "kind" in map(str, leaf.reads) and prod(leaf.reads[-1].shape) > 2**22:
        return by_pages(leaf)
    if leaf.name == "L2":
        return unpadded(leaf)
    if hasattr(leaf, "plane"):
        return gathered(leaf)
    if leaf in stacks:
        return weights_rows(leaf, *stacks[leaf])
    fact = (
        words
        if kind == "ghost"
        else (
            leaf.move[1][2:]
            if (not how or kind == "witness") and leaf.move and leaf.move[0] == "ghost" and leaf.move[1][0] == "is"
            else (kind, *words)
        )
    )
    if fact[0] in (
        "longs",
        "carries",
        "quotient",
        "digits",
        "lateCoefs",
        "lateMasks",
        "residue",
        "lateStack",
        "fairStack",
    ):
        new = of_integers(leaf, *fact)
        checks.extend(
            [(Leaf("second attempts", leaf.shape), equal(new(*vs), of_integers(leaf, *leaf.real)(*vs)))]
            if fact[0] == "fairStack"
            else []
        )
        return new
    if fact[0] in ("sumG", "exp", "pairs", "thirdStack", "thirdCoefs"):
        return in_G(leaf, *fact)
    if fact[0] == "hot" or leaf in labels:
        return one_hot(leaf, labels.get(leaf) or fact[1])
    if kind == "foldAt":
        row, h, i = variables(row=words[0].shape[0] - (skip := words[1] >> 32) // 2, half=2, point=leaf.shape[0])
        return b.E.define(
            "answers",
            [i],
            (
                view(value(words[0]), WORD)(skip // 2 + row, h) * view(words[2], ELEMENT).power(skip + aff((row, h)), i)
            ).sum(row, h),
        ).of
    if fact[0] == "below":
        x = value(fact[2])
        return binary(
            leaf.name,
            array("moved", vs[1:], x(*vs[1:]), (2**126 - modulus(fact[1])) * binary("bits", x, *vs)(125, *vs[1:])),
            *vs,
        )
    if kind in ("ghost", "low", "extStack", "extCube") or not how and leaf.move and leaf.move[0] == "ghost":
        return in_E(*how.words if how else leaf.move[1][2:])
    if hasattr(leaf, "label") and leaf.narrow:
        return public(
            leaf,
            (
                w
                for card in range(leaf.shape[0])
                for x in stream(leaf.label, card, leaf.shape[1] // 2)
                for w in (x % 2**64, x >> 64)
            ),
        )
    if hasattr(leaf, "label"):
        return public(leaf, (x for card in range(leaf.shape[0]) for x in stream(leaf.label, card, leaf.shape[1])))
    if kind == "binary":
        return binary(leaf.name, value(words[0]), *vs)
    if leaf in seconds:
        _, theirs, _, [t] = plan.hows[T := seconds[leaf]].words
        done.add(drawn := table(T, "witness"))
        back = Term(1, (*t.bound, *theirs), (*product(map(tie, vs, t.fs[-1].args)).fs, *t.fs[:-1], *drawn(*theirs).fs))
        return table(leaf, "body", vs, [], Work([back]).run())
    if kind == "witness" and leaf in natural and leaf not in tables:
        done.add(laid := table(natural[leaf], kind))
        return laid if leaf.shape == laid.shape else by_claim(rules.renamed(leaf.claim, {leaf.reads[0]: laid}))
    if leaf in tables and how:
        return table(leaf, kind, *words)
    if kind == "witness":
        return value(words[0]) if words[0] is not leaf else by_claim(leaf.claim)
    if kind in plans.RANDOM:
        return (
            by_claim(b.tape[leaf]) if b.tape[leaf] else public(leaf, (next(fillers) for _ in range(prod(leaf.shape))))
        )
    if kind == "coefs":
        return coefficients(*words)
    if kind == "body":
        return array(leaf.name, words[0], *map(own, words[2])) if how else by_claim(defined.get(leaf, leaf.claim))
    if kind == "stack":
        return define(leaf.name, vs, *(tie(vs[0], n) * own(t) for n, terms in enumerate(words[0]) for t in terms))
    assert kind in ("join", "rows"), kind
    if kind == "join":
        corners = [(x, first) for (x, _), first in zip(words[1], accumulate((v.size for _, v in words[1]), initial=0))]
    else:
        firsts = accumulate((n for n, *_ in words[1]), initial=0)
        corners = [
            x
            for (_, T, tail, load), first in zip(words[1], firsts)
            for x in [(tail, 0, first)] * bool(T) + [(load, T, first)]
        ]
    return array(
        leaf.name,
        vs,
        *(
            placed(vs, [c + w for c, w in zip([*corner, 0], ws)], value(x)(*ws))[0]
            for x, *corner in corners
            for ws in [indices(x.shape)]
        ),
    )


named = s.index.named
talk = [move for move in whole.moves if move[0] in ("draw", "send", "commit", "query") or move[1] is named.get(4, s)]
sent = {move[1] for move in talk if move[0] in ("send", "query", "define")} | {
    x for move in talk if move[0] == "draw" for x, *_ in move[3]
}
defined = {move[1]: equal(move[1](*move[2]), *move[3]) for move in whole.moves if move[0] == "define"}
for kind, leaf, *more in talk:
    vs = kind != "draw" and [Var(f"sent {n}", size) for n, size in enumerate(leaf.shape)]
    if kind == "send" and plan.hows[leaf].words[0] != "eval":
        checks.append((leaf, equal(leaf(*vs), made(leaf)(*vs))))
    elif kind == "send":
        _, z, rows, *_ = plan.hows[leaf].words
        checks.append(
            (
                leaf,
                equal(leaf(*vs), (value(rows)(col := Var("col", rows.shape[0]), vs[1]) * z.power(col, vs[0])).sum(col)),
            )
        )
    elif kind == "query" and hasattr(more[0], "in_twos"):
        (f, M), words = more[:2], value(plan.hows[more[0]].words[1])
        pos, row, h = variables(position=f.shape[0], row=words.shape[0], half=2)
        points = b.E.define(
            "points", vs, (view(M)(vs[0], pos) * X.power(vs[1]) * BASIS_AT_POINTS(1, 2**31 + pos)).sum(pos)
        )
        checks.append(
            (
                leaf,
                equal(
                    leaf(*vs),
                    b.E.define("columns", vs, (view(words, WORD)(row, h) * points.power((row, h), *vs)).sum(row, h)).of(
                        *vs, 0
                    ),
                ),
            )
        )
    elif kind == "query" and more[0].narrow:
        _, (pos, row), [term] = plan.hows[more[0]].words
        (rows, at_points), [col] = term.leaves, term.bound
        basis = b.E.define("basis", [vs[0], col], (view(more[1])(vs[0], pos) * at_points(col, pos)).sum(pos))
        checks.append(
            (
                leaf,
                equal(
                    leaf(*vs),
                    b.E.define("columns", [vs[0], row], (basis(vs[0], col) * value(rows)(col, row)).sum(col)).of(
                        *vs, 0
                    ),
                ),
            )
        )
    elif kind in ("query", "define"):
        f, M = more[:2] if kind == "query" else leaf.reads[::-1]
        rows = next((x.V for x in (b.given, b.guard, b.third) if x and x.word.f is f), None) or plan.hows[f].words[2]
        pos = Var("pos", f.shape[0])
        powers = define(
            "powers", [vs[0], col := Var("col", rows.shape[0])], (M(vs[0], pos) * rules.DOMAIN.power(col, pos)).sum(pos)
        )
        checks.append((leaf, equal(leaf(*vs), (powers(vs[0], col) * value(rows)(col, vs[1])).sum(col))))


def whole_word(f, file, line):
    """The word hashes to a root in the proof. Its sum under r to each position's exponent is the rows' under geometric sums."""
    (n, R), raw, r = f.shape, file.read_bytes(), int.from_bytes(os.urandom(15))
    salted = lambda x, i: H(x + secret("proof", line["salt"], 0, i)[:32] + i.to_bytes(4, "little") + b"\3\0", 1)
    level = [(salted if "salt" in line else lambda x, _: H(x))(raw[16 * R * i : 16 * R * (i + 1)], i) for i in range(n)]
    while level[1:]:
        level = [*map(H, map(b"".join, batched(level, 2)))]
    assert level[0] in (out / f"out/{proved}.proof").read_bytes(), f"{f} has another root"
    powers = lambda x, count: [*accumulate(repeat(x, count - 1), lambda a, y: a * y % PRIME, initial=1)]
    turned = np.arange(n).reshape([2] * (n.bit_length() - 1)).T.ravel()
    halves, mix = np.frombuffer(raw, np.uint64).reshape(n, R, 2), [int.from_bytes(os.urandom(15)) for _ in range(R)]
    on = np.array(powers(r, n), object)[turned]
    total = sum(k * ((halves[:, j, 0].astype(object) + (halves[:, j, 1].astype(object) << 64)) * on).sum() for j, k in enumerate(mix))
    rows = plan.hows[f].words[2]
    below = [1 - r * x for x in powers(pow(3, (PRIME - 1) // n, PRIME), rows.shape[0])]
    before = [*accumulate(below, lambda a, y: a * y % PRIME, initial=1)]
    sums, rest = [], (1 - pow(r, n, PRIME)) * pow(before.pop(), -1, PRIME)
    for x, y in zip(below[::-1], before[::-1]):
        sums.append(rest * y % PRIME)
        rest = rest * x % PRIME
    col, row = indices(rows.shape)
    weights = public(Leaf("sums", rows.shape[:1]), sums[::-1])(col) * public(Leaf("mix", (R,)), mix)(row)
    return Leaf("whole words", ()), equal(total % PRIME * ONE, (weights * value(rows)(col, row)).sum(col, row))


if o.whole:
    files = sorted(out.glob(f"out/{proved}.proof.noted.word.*"), key=lambda x: int(x.suffix[1:]))
    plain_words = (move[1] for move in talk if move[0] == "commit" and not move[1].narrow)
    lines = (x for x in map(json.loads, open(program)) if x.get("op") == "commit" and "keep" not in x)
    checks += [whole_word(*x) for x in zip(plain_words, files, lines, strict=True)]
    print(len(unkeyed.found), "tables, advice and counts are the same under another key")
uses = defaultdict(list)
for claim in filter(None, (b.tape[leaf] for leaf, _ in plan.slots)):
    picks = []
    for t in (-plain(t) for t in claim.terms[1:]):
        [f] = (f for f in t.fs if hasattr(f.leaf, "label"))
        assert all(a.most < n for a, n in zip(f.args, f.leaf.shape)), f"{f.leaf} is read past its end"
        picks.append(t._replace(fs=tuple(g for g in t.fs if g is not f)))
        vs = variables(card_of_stream=f.leaf.shape[0], in_stream=f.leaf.shape[1])
        uses[f.leaf, *vs].append(t._replace(fs=picks[-1].fs + product(map(tie, vs, f.args)).fs).sum(*claim.free))
    checks.append((Leaf("random leaves", ()), equal(ONE, *picks)))
masks = [(leaf.drawn_as[0], n) for leaf, _ in plan.slots if hasattr(leaf, "drawn_as") for n in leaf.drawn_as[1]]
assert len(set(masks)) == len(masks) and all(11 * n < prod(x.shape) for x, n in masks), "a long mask serves twice"
assert all(b.tape[leaf] or hasattr(leaf, "drawn_as") or leaf.name in ("filler", "spare") for leaf, _ in plan.slots)
assert len(streams := [x for x, *_ in uses] + [*dict(masks)]) < len(
    {0, *(x.label for x in streams)}
), "two streams share a label"
for (x, *vs), terms in uses.items():
    count = array("uses", vs, *terms)(*vs)
    checks.append((Leaf("streams", x.shape), equal(count * count, count)))

if o.without:
    heavy = cache(
        lambda leaf: leaf not in sent and (re.search(o.without, leaf.name) or leaf.move and any(map(heavy, leaf.reads)))
    )
    print(
        len(checks) - len(checks := [x for x in checks if not any(map(heavy, x[1].leaves))]), "comparisons are left out"
    )
if wrong:
    reached = cache(lambda leaf: leaf in changed or leaf not in sent and leaf.move and any(reached(x.of) for x in leaf.reads))
    checks = [x for x in checks if any(reached(leaf.of) for leaf in x[1].leaves)]
if o.part:
    checks = checks[(o.part[0] - 1) * len(checks) // o.part[1] : o.part[0] * len(checks) // o.part[1]]
ahead = [*takewhile(lambda move: move[0] == "define", whole.moves)] if named else []
ahead = ahead[: 1 + [move[1] for move in ahead].index(named[3])] if named else []
moves = ahead + [move[:4] + ([],) if move[0] == "draw" else move for move in talk]
seen = {*sent, *(move[1] for move in ahead)}


touched = set()


def emit(leaf):
    touched.add(getattr(leaf, "of", leaf))
    if leaf not in seen and leaf.move:
        seen.add(leaf)
        for other in leaf.reads:
            emit(other)
        moves.append(leaf.move)


for _, claim in checks:
    for leaf in claim.leaves:
        emit(leaf)
assert not wrong or touched.intersection(changed), "no comparison reads the wrong leaf"
moves += [("assert", 0, props([claim]), False) for _, claim in reversed(checks)]  # The last is checked first.
with open(path := out / "rehearsal.moves", "w") as file:
    listed = [*s.unfilled * (not o.once), *s.index.leaves]
    near = ("near", b.third.word.rows, b.third.word.code) if o.once and b.third else ()
    writer = s.writer(file, s.all_reserved)
    writer.put([*s.data, *s.own[1:]])  # These keep their numbers.
    s.data |= {x: y for x, y in data.items() if x in touched}
    writer.line((PRIME, b.code, b.rows, b.tails, b.slots, b.classes, s.own[0].tops))
    writer.line(
        (*([(leaf, leaf.tops) for leaf in leaves] for leaves in ([*listed, *s.data], s.own[1:])), [], [], [props([])], *near)
    )
    writer.line(
        (
            s.certs,
            [
                IN_FOURS if move[1].narrow and not hasattr(move[1], "in_twos") else 1
                for move in moves
                if move[0] == "commit" and not b.tie
            ],
        )
    )
    writer.line([*((leaf, leaf.data) for leaf in listed if hasattr(leaf, "data")), *s.data.items()])
    writer.line(s.kinds)
    writer.line(len(moves))
    for move in moves:
        writer.line(move)
    if b.tie:
        with open(f"{path}.tie", "w") as writer.file:
            writer.line(b.tie)
    elif named:
        with open(f"{path}.index", "w") as writer.file:
            writer.line(
                (
                    s.index.labels,
                    s.index.made,
                    [],
                    [x for x in s.index.granted if {*s.unfilled} & {*plans.leaves_in(x[1])}],
                    [],
                    0,
                    [],
                    [],
                )
            )
    print(
        *(f"{number} {leaf} {leaf.shape}" for leaf, number in writer.ids.items()),
        sep="\n",
        file=open(f"{path}.names", "w"),
    )
for side in (
    filter(
        Path.exists,
        (
            Path(f"{program if o.apart else programs / 'program'}.moves.{name}")
            for name in ("texts", "ends", "guard", "keyed")
        ),
    )
    if not o.once
    else filter(Path.exists, map(Path, (f"{program}.moves.bound", f"{program}.moves.keyed", f"{program}.seal")))
):
    shutil.copy(side, f"{path}{side.suffix}")
for seal in out.glob("out/keep/index.seal"):
    shutil.copy(seal, f"{programs / 'program.moves' if o.once else path}.seal")
for file in *out.glob("out/*.last.*"), *out.glob("out/*.word.*"):
    file.unlink()
print(
    len(checks),
    "comparisons:",
    ", ".join(f"{n} {name}" for name, n in Counter(f"{x}{' in E' * x.narrow}" for x, _ in checks).items()),
    flush=True,
)
asked = [
    programs / "program.moves" if o.once else path,
    *kernel.proofs(programs, folders, out / "out"),
    *[f"{'g' * (o.once == 'safeguard')}once={path}"] * bool(o.once),
    *(
        f"tape{3 + 4 * o.taped + d}={out}/tapes/{x}"
        for d, x in enumerate(header["tape"]["files"] if o.once and taped else ())
    ),
]
real = f"{program if o.once or o.apart else programs / 'program'}.moves"
o.once or [shutil.copy(seal, f"{real}.seal") for seal in out.glob("out/keep/index.seal")]
words = [str(x).replace(str(path), real) for x in asked]
if not wrong:
    run = subprocess.run([tools(o.kl), "verify", *words], capture_output=True, text=True)
    assert "one-time proof passes" in run.stdout if o.once else not run.returncode, run.stdout[-999:]
    print("the plan's own schedule accepts the proof", flush=True)
run = subprocess.run([tools(o.kl), "verify", *["-v"] * o.v, *asked], capture_output=True, text=True)
verdict = re.search(
    r"all moves run.*open claims 0.*(?:batch:|one-time proof) (passes|fails)", run.stdout, re.S
) or sys.exit(f"no verdict: {run.stdout}{run.stderr[-999:]}")
for n in sorted(map(int, re.findall(r"^check (\d+) .*FAILS", run.stderr, re.M)))[:9]:
    print(f"number {n}: {checks[n][0]} {checks[n][0].shape}")
print("the proof is the plan's" if (same := verdict[1] == "passes") else "the proof differs from the plan's")
sys.exit(same == bool(wrong or o.stray))
