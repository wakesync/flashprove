# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Converts a checkpoint, commits to it and to a safeguard under fresh secret PRF keys, and makes and checks the commit proofs.

    python3 run/setup.py CHECKPOINT PK SITE [--safeguards DIR] [--converted DIR] [--samples FILE] [--member FILE] [--served DIR] [--beside SITE [--same-copy]] [--judge SITE]
        [--share BATCHES|alone] [--mark DIR] [--log FILE] [--turn COMMAND] [--ahead | --bare] [--cards] [--published] [--unkept] [--drawn]

CHECKPOINT is a model as released, and PK the provider's own prover and commit keys (run/kit.py), which give the spec (run/README.md). Fastest needs --converted.
SITE/public is for all, SITE/text for clients, each sheet in SITE/hands for one of them, and SITE/private for nobody.
Never copy or restore SITE/private/keep, which counts its own use.
--safeguards names the operator's own safeguard, in place of the stand-in (run/guard.py). --converted and --served (begun here, or taken by own.py) link an earlier site's folders of these names. In hidden-bf16 --converted takes its folder weights, for the stacked experts.
--samples is for classes, as in run/samples.py.
--member names the model's own text (spec/MODELS.md), which must fit the keys' model and the converted files.
--beside also links the committed weights of an earlier site on this or another PK, so that their commitment stays, and its safeguard if that is the same. If both are linked (run/kit.py), the root stays, under new PRF keys. Else both commit programs must have the same label, or none (spec/MACHINE.md, section 13). That site must stay too.
--same-copy also opens that site's present copy of the weights, and counts in its share, so a new safeguard or PK takes neither.
--share fixes for good how many batches the site may prove: 838,860 unless given. Up to 16 sites that share PRF keys have 4,194,304 in all. With alone it has four times that, and no site can stand beside it.
--judge names the site of the spec's judge, set up under the judge's own keys (run/index.py, judge.py). It must stay too.
Each client gets the bits on its own requests, with the judge's. So clients can probe the safeguard, also that of sites which share it, and bits may tell of the weights or name a hidden model. How far Lean shows hiding then, above all among sites that share PRF keys or a root, lean/CLAIMS.md says.
--mark names a folder on another disk, which also counts the use of the PRF keys (~/.local/state/proved-inference). Later calls and the service take it by themselves.
--log names a file of this account's off this machine, which no other can change, to which each batch's name goes ahead of its release. All later calls take it, and halt if it is gone, lacks the last names or has one that the site didn't release, as after a copy or a restore. Name it at the first call. It stays, also behind the site's end, and each site has its own.
--turn goes in front of each command that needs the GPUs, on a machine that deals them out.
--ahead stops ahead of the commitments, and --bare also ahead of audits and writer, with what run/reply.py needs; such a site goes no further. With --converted or --drawn it starts no GPU, and on a key without a name needs none. In a class PK/1 may hold the model's programs, from kit.py join.
PK must be begun here, taken by own.py after a move, or listed in run/plans.sums, and then PK/1 is left out.
--drawn takes a made-up checkpoint (run/drawn.py, made_up.py), and no other. There is no model to compare it with, vLLM doesn't serve it, and its folder converted stands for --converted.
--cards proves a toy on GPUs. --unkept takes a PK that Lean hasn't kept, whose proofs aren't shown sound.
--published commits to public weights under a PRF key that all know, so anyone can make the commitment again. It then hides them no more. The safeguard keeps a secret key.
If run/lean.py has kept PK and run/lean.sums lists it, the last step lays small files for clients' checks by Lean (run/lean.py offer, in which emit writes them: a key takes 20 to 60 minutes and up to 100 GB, in hidden 90 to 150 minutes and 120 to 200 GB). So it lays the verifier's listed programs, which clients need; these also come from this tree, or from a folder lean beside PK. If these are lacking, it calls offer --keep ahead of its check as a client (if PK isn't kept yet, 10 to 130 minutes more, and up to 110 GB a key), and ends without them, but with --unkept.
The same call goes on behind the last step that ended. A person first renames or erases what a broken step left, which is as secret as the weights.
"""

import argparse
import fcntl
import filecmp
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager, suppress
from functools import partial
from importlib import import_module
from itertools import count, takewhile
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from batches import Shape
from check import CACHE
from record import STACKS
from erase import erase
from faults import GUARD, Cards, Halt, asked, local, records
from functions.ends import revealed
from functions.exact.takes import ROOMY, SIZES as BOUNDS
from functions.ends.rules import START
from functions.ints import shapes
from functions.ints.cells import in_cells, with_cells
from functions.menu.member import family_in
from kit import ONCE, batches, of_rooms
from own import STATE as MARK, marked, set_aside, begun, handed, private as closed, sheltered, taken as begun_here
from plan.common import index_files, indexes, part
from plan.first_visit import checked as seal_checked
from plan.indexer import own_setup
from plan.master import follows
from plan.thin import public as public_form
from proved import door
from record import APART, FLOATS, SHAPE, folder_sum, read_model
from statement import fitted
from statement.joined import judges as named_judges
from statement.keys import inputs
from statement.keys import beside as named_files
from statement.specified import FAULTS
from run import board, fill, further, guard, member, published, rooms, seeds
from run.ask import add, lines as records_in, text_sum, typed
from run.board import lay, unlogged
from run.keeps import opens
from run.lean import BUILT, EARLY, by_text, made, required, unkept, vouched
from run.lean import closed as labelled
from run.text import Chat, make_for

FIT = {
    "ten": "--room 81 --binary-runs 3",
    "exact": "--padding skip --room 79.6 --binary-runs 3",
    "hybrid": "--padding skip --room 78.2 --binary-runs 3",
}
GIB = {
    "keep": dict(ten=430, twelve=450, super=450, other=450, exact=1230, hybrid=1230),
    "index": dict.fromkeys(("ten", "twelve", "super", "other", *FLOATS), 210),
    "converted": dict(twelve=770, super=220, other=40, hybrid=225),
    "served": dict(ten=730, twelve=730, exact=730, hybrid=730),
}
SHEETS, SHARES, SITES = 16, 4096, 16  # So many sites may share keys.
TURNS = 2**22, 2**24  # batches and links of all sites that share keys, as in Lean's theorems on hiding, and of a site alone
FIRST, USUAL = 2**15, TURNS[0] // 5  # what a site's first copy counts, and its share
held, locked = [], set()  # locks that pass to the programs


def ended(kind, *more):
    print("Stopped.", file=sys.stderr) if kind is KeyboardInterrupt else sys.__excepthook__(kind, *more)


def run(*words, cards=False, spare=None):
    """What the programs print can name the model, so it goes to a private file. Returns the code, if it is 0 or spare."""
    open(private / "log", "a").close()
    words = [*o.turn * cards, "sh", "-c", 'exec "$@" >> "$0"', private / "log", *map(str, words)]
    try:
        code = (running := subprocess.Popen(words, cwd=ROOT, pass_fds=held)).wait()
    except KeyboardInterrupt:
        print("It wipes first. A second Ctrl-C kills it.", flush=True)
        with suppress(KeyboardInterrupt):
            running.wait()
        running.kill()
        sys.exit("Stopped. Behind a kill, build/prove --test-cards clears the GPUs.")
    if cards and code in (4, 12, 13, 14):
        for site in sharers():
            with suppress(FileExistsError), open(site / "HALTED", "x") as file:
                print(f"A prover stopped with code {code}, and {private / 'log'} may say more.", file=file)
    if code == -9:
        print("A step was killed, most likely for want of memory.")
    if code not in (0, spare):
        sys.exit(
            f"This failed, and {private / 'log'} may say why: {shlex.join(map(str, words[len(o.turn) * cards + 4:]))}"
        )
    return code


def header(path):
    with open(path) as file:
        return json.loads(next(file))


def program(private, name):
    """Setups, the safeguard's proof and links have lines that only this model's prover reads."""
    return next(
        filter(Path.exists, (private / f"programs/{folder}/{name}.jsonl" for folder in ("own", "."))), None
    ) or sys.exit(f"The prover key lacks the program {name}.")


def index_of(private, batch):
    return private / "index" / seeds.H(9, header(batch)["index"].encode()).hex()[:16]


def proving(private, name, proof, keep, mark=MARK):
    """The safeguard's folder lies in KEEP."""
    site = json.loads((private / "site.json").read_text())
    path = name if isinstance(name, Path) else program(private, name)
    if path.name.startswith("guard") and GUARD not in keep.parts[-2:]:
        keep /= GUARD
    words = [
        path,
        proof,
        "--weights",
        private / "weights",
        "--keep",
        keep,
        *(["--index", index_of(private, path)] if "index" in (told := header(path)) else []),
        *(["--second", keep / GUARD] if "index" in told and "thin" not in told else []),
    ]
    if not site["plain"]:
        return [
            ROOT / "build/prove",
            *words,
            "--mark",
            mark,
            *["--strict"] * (not site["toy"]),
            *(
                ["--fit", fit]
                if (fit := Path(f"{words[0]}.fit")).exists()
                else ["--packed"] * site.get("packed", False)
            ),
        ]
    (replay := private / "replay").mkdir(exist_ok=True)
    (keep / "key").exists() or (keep / "key").touch(0o600) or (keep / "key").write_bytes(
        os.urandom(32) + b"keyed streams".ljust(72, b"\0")
    )
    return [
        ROOT / "cpu/prove",
        *words,
        "--weights-key",
        keep / "key",
        "--master-key",
        next(keep.glob("master/key"), keep / "key"),
        "--model",
        f"functions/{site['function']}/model.py",
        "--replay",
        replay,
    ]


def prove(name, proof, keep, *more):
    run(*proving(private, name, proof, keep, o.mark), *more, cards=True)


def text(out):
    shape = Shape(longest := rooms.planned(o.plan))
    make_for(
        longest,
        o.checkpoint,
        out,
        *private.glob("judge/private/kit/proof.thin"),
    )
    for both in ((Chat(path / "text"), Chat(out)) for path in private.glob("judge")):  # Control tokens have no bytes.
        theirs, own = ({i: y.content for i, y in x.added.items() if i not in {both[0].start, both[1].start, *both[1].masked}} for x in both)
        if theirs != own or (private / "judge/text/bytes").read_bytes() != (out / "bytes").read_bytes():
            sys.exit("The judge numbers its tokens otherwise.")
    if any(len((x := fill.filler(Chat(out), i))["prompt"] + x["reply"]) > Chat(out).most - shape.judge for i in (0, 1)):
        sys.exit("The keys, or the judge's, have no room for the texts of empty places.")
    if o.beside and Chat(o.beside / "text").moved != Chat(out).moved:
        sys.exit(f"{o.beside} numbers its tokens otherwise.")
    if o.guard and not (toy or o.drawn):  # A faulty folder shows ahead of the conversion.
        with tempfile.TemporaryDirectory(dir=private) as trial:
            guarded(trial, probed(), of_class and wide or inner["hidden_size"], shape.vocabulary)


def probed():
    """Blocks of Nemotron's kind share layers, and the probe has a line for each of the shape's."""
    return len(inner["hybrid_override_pattern"].replace("M", "")) if kind == "super" else header(setup)["config"]["layers"] if "hybrid_override_pattern" in inner else inner["num_hidden_layers"]


def guarded(out, layers, width, lines):
    told = header(setup.with_name("guard.setup.jsonl")) | header(setup)
    if o.drawn and inner["vocab_size"] <= (clear := guard.planned(told)["clear"]):
        sys.exit(f"The provers want token {clear} (expect) among the member's tokens.")
    try:
        guard.lay(o.site / "text", out, layers, width, lines, own=o.guard, cut=o.drawn, **guard.planned(told))
    except AssertionError as why:
        sys.exit(f"The safeguards don't fit these keys (--safeguards): {why}")


def converted(out):
    if o.converted or toy:
        return out.symlink_to(o.converted or o.checkpoint / "converted")
    run(
        sys.executable,
        "run/convert.py",
        kind,
        o.checkpoint,
        out,
        *[of_class, o.site / "text", *filter(None, [o.samples])] * (kind == "other"),
        *[of_class] * (kind in ("super", "twelve")),
        cards=True,
    )


def model(out):
    """The converted files, with two tokens exchanged if the tokenizer has them so, and the safeguard."""
    source = (private / "converted").resolve()
    shutil.copytree(
        source, out, copy_function=os.symlink, ignore=shutil.ignore_patterns("moments", "safeguard", "*.sum")
    )
    for told in setup.parents[1].glob("record/settings.json") if function == "ints" else ():
        (out / told.name).exists() or shutil.copy(told, out)
    settings, chat = json.loads(path.read_text()) if (path := out / "settings.json").exists() else {}, Chat(o.site / "text")
    if kind == "twelve" and settings and not toy and not in_cells(settings):
        (out / "settings.json").unlink()
        (out / "settings.json").write_text(json.dumps(settings := with_cells(settings, True)))
    if kind in ("other", "twelve") and "words" in settings and not toy:
        (out / "settings.json").unlink()
        (out / "settings.json").write_text(json.dumps(settings | {"words": settings["words"] | {"stops": chat.stops}}))
    if kind == "ten" and not alike_settings(o.plan, settings):
        sys.exit("The keys have other settings or another start token than the converted files.")
    for path in o.plan.glob("record/model") if kind == "ten" else ():
        if (most := shapes.told(source).get("context", 2**40)) < int(re.search(r"\bcontext = (\d+)", path.read_text())[1]):
            sys.exit(f"The model's attention changes or ends past {most} positions, and the keys have a longer context.")
    if settings.get("words", {}).get("start") not in (None, chat.own_start):
        sys.exit("The files were converted for another first token than the chat template's.")
    words = settings.get("words", {}).get("lines", chat.rows + -chat.rows % 256)
    width = settings["shape"]["width"] if function == "ints" else (source / "embedding/lines").stat().st_size // (3 * words)
    if moved := chat.moved:
        for name, digits in ("embedding/lines", (source / "embedding/lines").stat().st_size // (words * width)), ("head/lines", 1 + (kind in ("twelve", "other"))):
            x = np.fromfile(source / name, np.int8).reshape(digits, words, -1)
            x[:, moved] = x[:, moved[::-1]]
            (out / name).unlink()
            x.tofile(out / name)
    guarded(out, sum(path.is_dir() for path in source.glob("layer*")), width, words)


def alike_settings(plan, settings):
    """Whether they give the model of the keys."""
    own = json.loads((plan / "record/settings.json").read_text())
    if own.get("words", {}).get("start", START) not in (None, settings.get("words", {}).get("start", START)):
        return False
    try:
        return own == settings or fitted.public(own, 1) == fitted.public(settings, 1)
    except FAULTS:
        return False


def fixes_of(key="fixes"):
    """A room has its plan's record."""
    record = next(filter(Path.exists, (x / "record/record.json" for x in (o.plan, o.plan.parent))))
    return read_model(record, toy).get(key, {})


def unconverted(out):
    """The prover reads the checkpoint's own files."""
    own = "hybrid" if function == "hybrid" else "exact"
    exact, rules, chat = *(import_module(f"functions.{own}.{x}") for x in ("frame", "rules")), Chat(o.site / "text")
    told = [header(path)["config"] for path in (*o.plan.glob("proof.jsonl"), *o.plan.glob("*/proof.jsonl"))]
    frame = rules.WIDE | (rules.TOY if toy else {}) | {"positions": max(x["longest"] for x in told), "turns": told[0]["turns"]}
    frame |= {"long": None} | {key: told[0][key] for key in ("long", *SHAPE) if key in told[0]}
    fixed = fixes_of()
    cold = {"cold": True} if "rotary" in fixed and not fixed.get("query_factor") else {}
    filler = exact.filler(frame | cold | {"fixes": fixed, "begins": chat.own_start}, o.checkpoint, out)
    if filler.about["positions"] < frame["positions"] - (frame["positions"] == 8192):  # rooms.most books a row less
        sys.exit(f"The model's attention changes past {filler.about['positions']} positions, and the keys serve more.")
    read, moved = filler.read, chat.moved
    if moved and frame["long"]:
        sys.exit("Weights for long requests need the tokenizer's own number for No as the all-clear word.")
    order = np.arange(filler.about["vocabulary"])
    order[moved] = moved[::-1]
    filler.read = lambda name: (
        read(name)[order] if moved and name in ("model.embed_tokens.weight", "lm_head.weight") else read(name)
    )
    for stacks in (earlier / "weights" if o.beside else o.converted or out).glob("stacks"):  # experts that were laid ahead
        out.mkdir(), (out / stacks.name).symlink_to(stacks.resolve())
    filler.fill()
    guarded(out, probed(), inner["hidden_size"], frame["ends"]["lines"])
    (out / "checkpoint").symlink_to(o.checkpoint)  # for run/cache.py


def held_to(plan):
    run(sys.executable, "-m", "statement.weights", o.member, plan / "record/model", o.checkpoint if kind in FLOATS else private / "model")


def weights(out):
    """In the frame's shape, beside the tapes."""
    o.member and held_to(o.plan)
    if kind in FLOATS:
        unconverted(out)
    elif kind == "ten":
        shutil.copytree(private / "model", out, copy_function=os.symlink)
    else:
        run(sys.executable, "-m", "functions.menu.member", of_class, private / "model", out, "fill")
    for name in "tape", "tapes", *["words"] * bool(of_class):
        (out / name).symlink_to(f"../programs/own/{name}")


def kept_gib(setup, usual):
    """Small models have shorter codes."""
    n = max(json.loads(x)["n"] for x in open(setup) if x.startswith('{"op":"commit"'))
    return 20 + usual * min(n, most := 2 ** (34 if usual > 1000 else 32)) // most


def invented(o, config):
    if o.drawn != bool(config.get("drawn")):
        sys.exit("--drawn goes just with a made-up checkpoint.")
    if o.drawn:
        o.served, o.converted = o.checkpoint, o.converted or next(o.checkpoint.glob("converted"), None)


def looked(name, checkpoint, config={}, converted=None):
    if config.get("drawn") and converted:
        return member.KINDS[family_in(converted)], None
    kind, wide = member.looked(name, checkpoint)
    GIB["converted"]["other"] = member.disk(checkpoint, wide)
    return kind, wide


def bounded(out):
    run(sys.executable, "-m", "functions.menu.member", of_class, private / "model", private / "weights", "bounds")
    out.touch()


def scored(out):
    """A conversion that lies far from the released model goes no further."""
    if config.get("drawn"):
        return out.mkdir(exist_ok=True)
    print(
        member.scored(
            of_class,
            o.checkpoint,
            private / "converted",
            private / "weights",
            o.site / "text",
            o.samples,
            out,
            o.turn,
            o.guard,
            int(re.search(r", clear (\d+)", header(setup.with_name("guard.setup.jsonl"))["guards"])[1]),
        )
    )


def served(out):
    if o.served or toy:
        return out.symlink_to(o.served or o.checkpoint)
    run(sys.executable, "run/write.py", "lay", o.checkpoint, private / "writer")  # in place: it can't be moved
    out.symlink_to(private / "writer")


def trusted(plan, toy):
    """Whether the plan is listed. No audit reads all of its files, so any other must be the own."""
    if not ((known := bool(published.listed(plan))) or mine(plan, toy)):
        sys.exit(f"{plan} wasn't planned here, and no audit reads its setups. If you trust it, own.py takes it.")
    mine(plan, False) and print(f"{plan} was begun here, so all files in it count as your own.")
    return known


def sampled(plan):
    audits = [handed(x.parent, x.with_suffix(".audit").name) for x in of_rooms(plan, "class")]
    if not (all(b"class passed" in (x or b"") for x in audits) or not any(audits) and published.sampled(plan)):
        sys.exit("The class fails its audit, or has none (kit.py sample).")


def mine(plan, toy):
    return toy or (plan / ".own").is_file() and begun_here(plan)


def taken(known=False):
    """Of the plan. No link may leave it, or lead to a member's own programs."""
    left = r"^/(samples|\.own|\.scratch)(/|$)" + r"|\.moves" * (not of_class or known)
    left += f"|^/[{1 + mine(o.plan, toy)}-9](/|$)" if of_class else ""
    paths = sorted(
        x
        for x in o.plan.rglob("*")
        if not re.search(left, f"/{x.relative_to(o.plan)}")
        and ".fit" not in x.suffixes
        and x.name != "examined"
        and (x.exists() or not mine(o.plan, toy))
    )
    own = lambda x: bool(of_class) and x.is_relative_to(o.plan / "1")
    if odd := [
        x
        for x in paths
        if not (x.resolve().is_relative_to(o.plan) and (x.is_file() or x.is_dir()) and own(x) >= own(x.resolve()))
    ]:
        sys.exit(f"{ascii(str(odd[0]))} is no plain file of this prover key.")
    if odd := [x for x in paths if x.suffix == ".own"]:
        sys.exit(f"{ascii(str(odd[0]))} would take the place of the program beside it.")
    if odd := [x for x in paths if x.match("*master.jsonl") and not follows(x)]:
        sys.exit(f"{ascii(str(odd[0]))} doesn't follow from the setup beside it, or has other salts.")
    return listed_only(o.plan, unshadowed(o.plan, paths), toy)


def unsplit(plan):
    """The setups that aren't parts of the plan's whole ones."""
    parts = [(plan / "setup.jsonl", stack, plan / f"0/{name}setup.jsonl") for stack, name in (("weights", ""), ("safeguard", "guard."))]
    parts += [(x.with_name("setup.jsonl"), "index", x) for at in ("", "*/") for x in plan.glob(f"{at}index.setup.jsonl")]
    odd = [x for whole, stack, x in parts if part(whole, stack) != (header(x), x.read_text().partition("\n")[2])]
    with tempfile.TemporaryDirectory() as work:
        for x in plan.rglob("*.jsonl.index.setup"):
            own_setup(header(public_form(x.resolve().with_suffix("").with_suffix("")))).write(own := Path(work, "setup"))
            odd += [x] * (own.read_bytes() != x.read_bytes())
    return odd


def listed_only(plan, paths, toy=False):
    try:
        (plan / "record/model").exists() and named_files(plan / "record")
    except FAULTS as why:
        sys.exit(f"{plan}: {why}")
    return paths if mine(plan, toy) else [*filter(published.handed(plan).__contains__, paths)]


def unshadowed(plan, paths):
    """The audited programs are those that get proved."""
    for top in {plan, *(x.parent for x in plan.glob("*/0"))}:
        odd = [x for x in top.glob("0/*.jsonl*") if (top / x.name).exists() and x.name != "setup.jsonl"]
        odd += [top / "own"] * (os.path.lexists(top / "own") and (top / "own").resolve() != (top / "0").resolve())
        odd and sys.exit(f"{ascii(str(odd[0]))} would take the place of an audited program.")
    return paths


def programs(out):
    paths = taken(known)
    out.mkdir()
    for path in paths:
        new = out / path.relative_to(o.plan)
        (
            new.symlink_to(os.path.relpath(path.resolve(), path.parent))
            if path.is_symlink()
            else new.mkdir() if path.is_dir() else shutil.copyfile(path, new)
        )
    if known and not (published.listed if mine(o.plan, toy) else published.copied)(out):
        sys.exit(f"{o.plan} has changed, and its copy isn't the listed one.")
    of_class and joined(out)
    (out / "own").symlink_to(str(int(bool(of_class))))


def joined(out):
    """The model's own programs show its words."""
    if (out / "1").exists():
        if (out / "1/model.json").read_bytes() != (private / "weights/model.json").read_bytes():
            sys.exit(f"{o.plan}/1 was planned for another model.")
    else:
        (joining := private / "record").write_text(
            json.dumps(json.loads((out / "record/record.json").read_text()) | {"settings": "weights"})
        )
        [shutil.copy(path, private) for path in out.glob("record/" + "?" * 64)]  # the tokens' bytes
        run(sys.executable, "kit.py", "join", joining, out, "1", *["--toy"] * toy)


def publish(folder):
    (folder / "key").write_bytes(seeds.H(9, b"published") + b"keyed streams".ljust(72, b"\0"))


def say_published():
    first = next(iter(json.loads((public / "ids.json").read_text()).values()))
    print(
        "The PRF key is the published one, so the weights aren't hidden. client/kits.txt",
        "lists" if f"{first} " in (ROOT / "client/kits.txt").read_text() else "does NOT list",
        "their commitment.",
    )


def origin(private):
    """The first of the sites that share keys or a root with this one (--beside), or itself."""
    if (group := private / "group").is_symlink():
        return group.resolve()
    if any((private / x).is_symlink() for x in ("keep/master/key", f"keep/{GUARD}/master/key", "apart/root")):
        sys.exit(f"{group} is missing, which names the first site of those that share these PRF keys.")
    return private.resolve()


@contextmanager
def booked(first):
    """The sites' shares by name, and what adds one."""
    with open(first / "keep/master/sites", "a+") as file:
        fcntl.flock(file, fcntl.LOCK_EX)
        file.seek(0)
        found = {"first": USUAL} | {name: int(turns) for name, turns in map(str.split, file)}
        yield found, lambda *words: (print(*words, file=file, flush=True), os.fsync(file))


def sharers():
    more = (earlier, origin(earlier)) if o.beside else [origin(private)] * (private / "group").is_symlink()
    return {private, *(x for x in more if (x / "site.json").exists())}


def mark_halt(why):
    """An earlier reason stays."""
    for site in sharers():
        with suppress(OSError), open(site / "HALTED", "a") as file:
            print(why, file=file)


def halt(why):
    toy or mark_halt(why)
    sys.exit(f"{why} Such a file can show the weights. Let nobody see it, and erase it behind your look.")


def tested():
    plain or run(ROOT / "build/prove", "--test-cards", "--gpus", header(program(private, "setup"))["cards"], cards=True)


def mastered():
    """Whether the master of this plan is whole, and all that lies there."""
    done, folder = private / "done/master", private / "keep/master"
    return (
        done.exists()
        and done.read_text() == planned()
        and [*folder.parent.glob("*")] == [folder]
        and not folder.is_symlink()
        and (folder / "key").exists()
    )


def planned():
    return seeds.H(9, program(private, "master").read_bytes()).hex()


def shared(private):
    return any({*x.read_text().split()[::2]} - {"first", "past"} for x in private.glob("keep/master/sites"))


def drawn(private):
    """The name of the share in which a site counts."""
    named = next(filter(Path.exists, (private / "draws", private / "place")), None)
    return named.read_text() if named and (private / "group").is_symlink() else "first"


def borrowed(link):
    """Where a link of --same-copy leads."""
    if not link.is_symlink() and link.with_name("draws").exists() and link.with_name("done").joinpath("keep").exists():
        sys.exit(f"{link} is missing, which names where this site counts its use of a shared copy.")
    return link.is_symlink() and link.resolve()


def counts(private):
    """The folder where a site counts its links."""
    return borrowed(private / "counts") or private / "keep/master"


def maker(keep):
    """The folder of the site that made this copy."""
    return keep.name == "keep" and borrowed(keep.with_name("taken")) or keep


def share(now):
    if not (earlier / "done/checked").exists():
        return o.ahead or sys.exit(f"End the setup of {o.beside} first.")
    (place := private / "place").exists() or now and lay(place, os.urandom(16).hex().encode())  # anew in each setup
    own = place.exists() and place.read_text()
    if origin(private) not in (first := origin(earlier), private.resolve()) or shared(private):
        sys.exit(f"{o.site} shares its PRF keys with other sites already.")
    with booked(first) as (found, add):
        if own not in found:
            len(found) < SITES or sys.exit(f"{SITES} sites share these PRF keys or their root already.")
            if o.same_copy:  # A first copy's count has room for the commit proofs of further safeguards.
                others = o.judge, *earlier.glob("judge")
                if found.get(drawn(earlier), 0) > (most := USUAL if any(others) else TURNS[0]):
                    sys.exit(f"--same-copy takes a share of at most {most:,} here, and {o.beside} has more.")
                wanted = 0
                now and (lay(private / "beside", bytes(earlier)), lay(private / "draws", drawn(earlier).encode()))
            elif (left := TURNS[0] - sum(found.values())) < (wanted := turns()):
                sys.exit(f"The sites that share these PRF keys have {max(left, 0):,} batches left to give (--share).")
            now and add(own, wanted)
    now and not (private / "group").is_symlink() and (private / "group").symlink_to(first)


def judges(private):
    return any(Shape(x).judge for x in batches(private / "programs")[:1] if x.exists())


def fixed_share(o, linked):
    """The first word stays."""
    told = path.read_text() if (path := o.site / "private/share").exists() else None
    if o.share and o.share != told and (told or (path.parent / "done/keep").exists()):
        sys.exit(f"The share of {o.site} is fixed.")
    if o.same_copy and (o.share or not o.beside):
        sys.exit("--same-copy goes with --beside, and without --share.")
    found = {x for x in ("group", "draws", "done/keep", "done/checked") if os.path.lexists(path.parent / x)}
    if found and o.same_copy != ("draws" in found) and (o.same_copy or "done/checked" not in found):
        sys.exit(f"{o.site} was begun otherwise as to --same-copy.")
    if (word := o.share or told) == "alone" and (linked or o.beside or o.judge):
        sys.exit("--share alone goes without links, --beside and judge.")
    if word and word != "alone" and not (word.isdigit() and 2 * FIRST <= int(word) <= TURNS[0]):
        sys.exit(f"--share takes {2 * FIRST} to {TURNS[0]}, or alone.")
    return word


def turns():
    return TURNS[1] if o.share == "alone" else int(o.share or USUAL)


def begun_beside():
    if (private / "group").is_symlink() and not o.beside:
        sys.exit(f"{o.site} was begun with --beside, so give that again.")


def same_guard():
    """Then the earlier site's master serves here too."""

    def rows(folder):  # A padded frame reads the model's files.
        found = {x.name: seeds.H(9, x.read_bytes()) for x in folder.glob("safeguard/*")}
        for told in folder.glob("private.json"):
            for name, x in json.loads(told.read_text())["config"].get("padding", {}).items():
                if name.startswith("safeguard/"):
                    found[name] = x | {"file": seeds.H(9, (folder / x["file"]).read_bytes())}
        return found

    return (
        (earlier / "keep/guard/master/key").exists()
        and header(program(earlier, "guard"))["plan"] == header(program(private, "guard"))["plan"]
        and rows(earlier / "weights") == rows(private / "weights")
    )


def crowded():
    """Whether a key in bf16 may find no places in the room that serves the usual sizes."""
    if toy or kind not in FLOATS or not (ROOT / "run/long/fit.py").exists():
        return False
    (rules, takes), c = (import_module(f"functions.{kind}.{x}") for x in ("rules", "takes")), header(o.plan / "proof.jsonl")["config"]
    usual = all(c.get(key) == rules.WIDE.get(key) for key in (*takes.SIZES, *BOUNDS, "sources", "alone")) and c["slots"] * c["positions"] <= 13 * 1024
    return not (usual and c["positions"] == 1024) and takes.need(c, c["slots"], c["positions"]) > ROOMY


def placed(out):
    for slow in [], ["--slow"]:
        run(sys.executable, "run/long/fit.py", path := private / "programs/proof.jsonl", private / "weights", "--out", f"{path}.fit", *slow)
    out.touch()


def dealt(folder):
    """Neighbouring heads don't lie on one key head, and the cards can prove these weights."""
    due = not (plain or (private / "done/keep").exists())
    if why := due and member.unserved(folder, function in (*FLOATS, "far") and header(setup)["config"]):
        sys.exit(f"REFUSED: {why}")
    for path in folder.glob("layer0/sources") if function in (*FLOATS, "far") else ():
        rows = np.fromfile(path, "<u2").reshape(-1, header(setup)["config"]["sources"]).argmax(1)
        if rows[0] == rows[1] and len({*rows}) > 2:
            sys.exit(f"{folder} has its heads in another order than these programs want. Begin a new site.")


def same_checkpoint():
    """In bf16 each site converts for itself."""
    configs = [Path(x, "config.json") for x in (json.loads((earlier / "site.json").read_text())["checkpoint"], o.checkpoint)]
    numbers = lambda path: (x := json.loads(path.read_text())).get("text_config", x) | {"model_type": None}
    if not (configs[0].exists() and numbers(configs[0]) == numbers(configs[1])):
        sys.exit(f"{configs[0]} is missing, or differs from {configs[1]}.")
    told = [json.loads((x / "weights/private.json").read_text())["config"]["padding"] for x in (earlier, private)]
    for name in told[0].keys() | told[1].keys():
        if not name.startswith("safeguard/"):
            a, b = (x.get(name, {"file": ""}) for x in told)
            files = earlier / "weights" / a["file"], private / "weights" / b["file"]
            if a | {"file": ""} != b | {"file": ""} or not (
                os.path.samefile(*files) or a["file"] == name and filecmp.cmp(*files, shallow=False)
            ):
                sys.exit(f"Give the checkpoint of {o.beside}, and no copy of it.")


def borrow(folder, stack):
    for path in *(earlier / folder).glob(f"{stack}.*"), earlier / folder / "key":
        (private / path.relative_to(earlier)).symlink_to(path.resolve())


def price(private):
    spent = [opens(x) for batch in batches(private / "programs") for x in (batch, *batch.parent.glob("total.jsonl"))]
    return min(tails for _, (_, *counts), _ in spent for _, tails in counts), max(t for *_, t in spent), len(spent)


def present(folders, each=4):
    """The first of these copies of the earlier site's weights that can still take this setup's batches."""
    from run.shift import Site, Spent

    (tails, t, many), (theirs, least, _) = price(private), price(earlier)
    if tails != theirs or not toy and tails // min(t, least) + 3 + 7 * SITES > FIRST:
        sys.exit("Under these keys a first copy's count has no room for further commit proofs.")
    room = argparse.Namespace(shape=Shape(batches(private / "programs")[0]))
    vars(site := Site.__new__(Site)).update(
        private=earlier, first=earlier / "keep", site={"toy": toy}, mark=o.mark, tails=tails, t=min(t, least), room=room
    )
    try:
        site.share()
    except Spent:
        sys.exit(f"{o.beside} has had its links.")
    site.t = t
    for folder in takewhile(Path.exists, folders):
        if (folder / "key").exists() and (folder.name == "keep" or (folder / "public/weights.link").exists()):
            if records(folder / "key", o.mark) is None:
                sys.exit(f"The key file in {folder} was moved, copied or put back; see faults.py.")
            own = (folder / "master/key").resolve() == (earlier / "keep/master/key").resolve()
            if own and min(site.left(folder), site.fresh(folder)) >= each * many:
                return folder
    sys.exit(f"{o.beside} has no copy of the weights with room left. Serve there until it links one, and begin a new site.")


def take_copy(out, folder):
    """Both sites count in the same files, at the prices that leave the fewest links and batches."""
    for path, pick in (counts(earlier) / "least", min), (maker(folder) / "dearest", max):
        found = [price(x)[1] for x in (earlier, private)] + [int(x.read_text()) for x in path.parent.glob(path.name)]
        lay(path, str(pick(found)).encode())
    (earlier / "lent").touch()
    for name, place in ("counts", counts(earlier)), ("taken", maker(folder)):
        (private / name).unlink(missing_ok=True)
        (private / name).symlink_to(place.resolve())
    for path in *folder.glob("weights.*"), folder / "key":
        (out / path.name).symlink_to(path.resolve())
    (out / "public").mkdir()
    for path in folder.glob("public/weights.*"):
        shutil.copyfile(path, out / "public" / path.name)


def same_words():
    if Chat(o.beside / "text").start != Chat(o.site / "text").start:  # A frame lays the model's own line there.
        sys.exit(f"{o.beside} has another start token, so its commitment can't serve here.")
    if of_class and not filecmp.cmp(earlier / "weights/words/all", private / "weights/words/all", shallow=False):
        sys.exit(f"{o.beside} has other words for this model, so its commitment can't serve here.")


def commit(name, folder, done=False, known=False):
    done or prove(name, folder / "unused", folder)
    if not (plain or known) and b"marked" not in (folder / "key").read_bytes()[32:]:
        sys.exit(f"The PRF key in {folder} has no mark, so it comes from a test build or an older site.")


def keep(out):
    """Of weights and safeguard the master, which only one-time proofs and links open, and the first copy."""
    begun_beside()
    o.beside and same_words()
    tested()
    for folder in out, out / "master":
        folder.mkdir(mode=0o700, exist_ok=True)
    (made := mastered()) or (private / "done/master").unlink(missing_ok=True)
    lent = bool(o.beside) and (o.same_copy or not rooted())
    if o.beside and made and lent != (out / "master/key").is_symlink():
        sys.exit(f"{o.site} was begun otherwise as to --beside.")
    o.beside and function in (*FLOATS, "far") and same_checkpoint()
    taking = o.beside and o.same_copy and present(earlier / f"keep{f'.{i}' * bool(i)}" for i in count())
    together()
    o.beside and share(True)
    if o.share and not o.beside:
        with booked(private) as (_, add):
            add("first", turns())
        o.share == "alone" and print(f"Past {TURNS[0]:,} batches, lean/CLAIMS.md says whether hiding is proved or argued.")
    lent and not made and borrow("keep/master", "weights")
    if known := o.published and "weights" not in linked():
        made or publish(out / "master")
    commit("master", out / "master", made or lent, known)
    (private / "done/master").write_text(planned())
    take_copy(out, taking) if taking else commit("setup", out)
    for folder in out / GUARD, out / GUARD / "master":
        folder.mkdir(mode=0o700)
    if lent := o.beside and same_guard():
        borrow(f"keep/{GUARD}/master", "safeguard")
    elif o.beside:
        print(f"{o.beside} has another safeguard, so this one gets a commitment of its own.", flush=True)
    commit("guard.master", out / GUARD / "master", lent)
    commit("guard.setup", out / GUARD)


def indexed():
    """By frame, the folders in which run/index.py has committed indexes here, beside this prover key. They must stay."""

    def made(path, name):
        seals = [x.read_bytes() for x in (Path(f"{path}.seal"), keys / name / "index.seal") if x.exists()]
        trees = plain or (keys / name / "index.tree.0").exists()  # The plain prover keeps none.
        return own and trees and seals[1:] == seals[:1] != [] and keys / name

    plan = globals().get("whole", o.plan)  # A long setup goes on with a copy.
    keys, own = plan.with_name("index"), plan.name == "prover" and mine(plan, False)
    return {header(path)["index"]: made(path, name) for path, name in indexes(plan).items()}


def index(out):
    """The public tables, and their seals for those who make keys."""
    tested()
    out.mkdir()
    for batch, name in indexes(private / "programs").items():
        if not (folder := index_of(private, batch)).exists():
            if o.beside and (earlier / "done/index").exists() and (old := index_of(earlier, batch)).exists():
                folder.symlink_to(old.resolve())
            elif made := indexed().get(header(batch)["index"]):
                folder.symlink_to(made)
            else:
                folder.mkdir()
                setup, _, tapes = index_files(private / "programs", batch)
                words = setup, folder / "unused", "--index", folder, "--weights", tapes
                run(ROOT / ("cpu/prove" if plain else "build/prove"), *words, cards=True)
        shutil.copyfile(folder / "index.seal", out / f"{name}.seal")


def twice(name, proof, keep, *more):
    command = lambda proof: [*proving(private, name, proof, keep, o.mark), *["--check"] * (not plain), *more]
    if not Cards(turn=o.turn, plain=plain, cwd=ROOT, work=proof.parent, lock=next(iter(held), None)).once(
        command, proof
    ):
        halt(f"{proof} failed, or came out twice unlike. The logs beside it may say why.")
    return command(proof)


def true_seal(path):
    """A false one would cost a try of the tie."""
    if "index" in header(path):
        _, check, weights = index_files(private / "programs", path)
        seal_checked(check, weights / "tapes", index_of(private, path) / "index.seal")


def unchecked(out):
    """The one-time proofs."""
    tested()
    out.mkdir()
    for name in ONCE.values():
        true_seal(private / "programs" / name)
    for stack, (name, _) in STACKS.items():
        if stack == "weights" and o.same_copy:
            [shutil.copyfile(x, out / x.name) for x in o.beside.glob("public/keep/weights.proof*")]
            continue
        twice(name, out / f"{stack}.proof", private / "keep")
    for path in *private.glob(f"keep/{GUARD}/public/*"), *private.glob("index/*index.seal"):
        shutil.copyfile(path, (out if path.parent.name == "index" else private / "keep/public") / path.name)


def linked():
    return {stack: x for stack, x in APART.items() if (o.plan / f"0/{x[0]}.jsonl").exists()}


def rooted():
    """Then the root carries the ID, and each site has its own master."""
    return "weights" in linked() and (earlier / "apart/root").exists()


def beside():
    """The earlier site's setup, if it can serve this plan."""
    if any((x / "HALTED").exists() for x in sharers() - {private}):
        sys.exit(f"{earlier} has HALTED. Mend its cause first, since this site shares its PRF keys.")
    if rooted() and not (o.ahead or (earlier / "done/apart").exists()):
        sys.exit(f"{o.beside} has begun its links. End its setup first.")
    theirs = header(program(earlier, "setup"))
    if earlier == private or not (rooted() or theirs["model"] == header(setup)["model"]):
        sys.exit(f"{o.beside} has another model or commit key.")
    label = lambda home: {header(x).get("written") for x in home.glob("ranges.jsonl.thin")} - {None}
    if not rooted() and label(earlier / "programs") != label(o.plan):
        sys.exit(f"{o.beside} proves its commitment under another label, or only one site has one.")
    if not (private / "done/weights").exists():
        o.guard or sys.exit(
            "--beside takes --safeguards, since no safeguard is passed on. An empty one (mkdir -m 700) gives the stand-in."
        )
    share(False)
    if o.same_copy:
        alike(theirs)
        print(
            "With --same-copy both sites, the earlier one too, keep soundness alone: Lean doesn't check that they hide together,"
            " later copies are each site's own, and clients can't see it.",
            flush=True,
        )
    if rooted() and header(earlier / "programs/0/root.jsonl")["plan"] != header(o.plan / "0/root.jsonl")["plan"]:
        sys.exit(f"{o.beside} has another commit key for the root, so that commitment cannot serve this PK.")
    return theirs


def alike(theirs):
    """The copy's commit proof, link and twin must serve this plan too. No service runs meanwhile."""
    names = "ranges", "0/link", "0/twin"
    plans = lambda home: {name: seeds.H(9, x.read_bytes()) for name in names for x in home.glob(f"{name}.jsonl.thin")}
    if theirs["model"] != header(setup)["model"] or not len(own := plans(o.plan)) > 1 or plans(earlier / "programs") != own:
        sys.exit(f"{o.beside} has other commit programs or links, so its copy can't serve this PK.")
    same_proofs(earlier / "programs/record/par", o.plan / "record/par")
    if judges(earlier) or Shape(batches(o.plan)[0]).judge or o.judge and origin(o.judge / "private") == origin(earlier):
        sys.exit("A judge shares no copy, nor does a site with a judge of its own group.")
    if (told := private / "beside").exists() and told.read_bytes() != bytes(earlier):
        sys.exit(f"{o.site} was begun beside another site.")
    if o.ahead or (private / "done/checked").exists():
        return
    hold_group(origin(earlier))
    if any(x for home in (earlier, maker(earlier / "keep").parent) for x in home.glob("PROVING.*")):
        sys.exit(f"{earlier}, or the site of its copy, has PROVING.*. Let its service prove a batch first.")
    (private / "done/keep").exists() and present([private / "keep"], 2)


def same_proofs(*pars):
    if len({tuple(re.findall(r"(?:proofs|linked) = (\d+)", x.read_text() if x.exists() else "")) for x in pars}) > 1:
        sys.exit(f"{o.beside} serves another number of proofs a copy.")


def hold_group(first):
    if first in locked:
        return
    try:
        fcntl.flock(lock := os.open(first / "keep", os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        sys.exit("A service runs on a site that shares these PRF keys.")
    held.append(lock), locked.add(first)


def pinned(public):
    read = lambda path: (public / path).read_bytes().hex()
    ids = {name: read(f"keep/{name}.id") for name in (linked().get(stack, [stack])[-1] for stack in STACKS)}
    for name in named_judges(inputs(private / "programs")):
        ids["judges"] = {name: read("judge/keep/weights.id"), f"{name}.prompt": read("judge/keep/safeguard.id")}
    return ids


def apart(out):
    """The root, whose ID serves all plans, and the proof that these weights have its rows."""
    begun_beside()
    out.mkdir()
    if not linked():
        return
    o.beside and share(True)
    if o.same_copy:
        (out / "root").symlink_to((earlier / "apart/root").resolve())
        return [shutil.copyfile(x, out / x.name) for x in earlier.glob("apart/twin.*") if x.is_file()]
    if o.beside and rooted():
        (home := out / "root").symlink_to((earlier / "apart/root").resolve())
    else:
        for folder in (home := out / "root"), home / "master":
            folder.mkdir(mode=0o700)
        o.published and publish(folder)
        for name, folder in ("master", home / "master"), ("setup", home):
            prove(f"root.{name}", folder / "unused", folder)
        twice("root", home / "root.proof", home)
    (request := out / "request").write_text(
        json.dumps({"prompt": [0], "reply": [0], "seed": "0" * 64, "temperature": 0}) + "\n"
    )  # The twin knows three words.
    files = "--requests", request, "--receipts", out / "twin.receipt", "--openings", out / "twin.opening"
    twice("twin", out / "twin.proof", private / "keep", "--second", home.resolve(), *files)


def kit(out):
    making.stdin.close()
    if making.wait():
        sys.exit(f"No verifier key was made, and {private / 'log'} may say why.")


def verify(name, proof, stacks, *more, halt=halt):
    done = asked([*room.verifier(name), proof, *more, *["--toy"] * toy])
    print(f"{proof}: {done.stdout.splitlines()[-1:]}")
    ids = [f"^{stack} {(private / f'keep/public/{stack}.id').read_bytes().hex()} " for stack in stacks]
    if done.returncode or not all(re.search(line, done.stdout, re.M) for line in ids):
        return halt(f"{proof} is WITHHELD.") or ""
    return done.stdout


def head(keep, stack, first):
    """A copy's link, or the commit proof."""
    return link if (link := keep / f"public/{stack}.link").exists() else first / f"{stack}.proof"


def links_of(keep):
    """What goes with a batch on a linked copy."""
    return [x for link in sorted(keep.glob("public/*.link")) for x in (link.with_suffix(".names"), link)]


def fillers(chat):
    texts = [fill.filler(chat, which) for which in (0, 1)]
    if o.guard and (path := o.guard / "filler.tokens").exists():
        read = re.fullmatch(rb"([0-9 ]{1,300})\n([0-9 ]{1,300})\n?", path.read_bytes())
        prompt, reply = ([*map(int, x.split())] for x in (read.groups() if read else (b"", b"")))
        if not prompt or chat.refuses(prompt) or chat.refuses(prompt + reply[:-1]) or reply[-1:] >= [chat.rows] or not 0 < len(reply) <= 36 - len(prompt):
            sys.exit("filler.tokens has a prompt and a reply of the model's tokens, 36 at most.")
        texts[0] |= dict(prompt=prompt, reply=reply)
    return texts


def first(out):
    """A batch that never leaves. It shows that batches get a yes, and which text the safeguard clears, for empty places.
    A room of one place proves one filler at a time, the second only if the safeguard doesn't clear the first."""
    chat, shape = Chat(o.site / "text"), room.shape
    texts, places = room.read(fillers(chat)), shape.slots >> bool(shape.ahead)
    out.mkdir()
    files = {kind: out / kind for kind in ("receipts", "openings", *["layout"] * (shape.spans > 1))}
    files = [word for kind, path in files.items() for word in (f"--{kind}", path)]
    heads = [
        word
        for stack in STACKS
        for word in (
            "--head",
            f"{stack}={head(private / 'keep', stack, private / 'unchecked')}",
            "--names",
            f"{stack}={private}/keep/public/{stack}.names",
        )
    ]
    for tried in [texts] if places * shape.spans > 1 else [[text] for text in texts]:
        batch = (
            shape.take(tried)[0] if shape.spans > 1 else [tried[i % len(tried)] | {"number": i} for i in range(places)]
        )
        (out / "requests").unlink(missing_ok=True)
        add(out / "requests", room.laid(batch))
        prove(
            room.path,
            out / "proof",
            private / "keep",
            "--requests",
            out / "requests",
            *files,
            *(room.words if room.name else fit.split()) * (not plain),
        )
        said = verify(room.program, out / "proof", STACKS, *files[2 * shape.narrow() :], *heads)  # A filler's score may not be listed.
        [*map(erase, [out / "proof", *files[1::2]])]
        loud = [r["prompt"] for r in batch if f"request {r['number']}: bits 0\n" not in said]
        if (quiet := [r for r in tried if r["prompt"] not in loud]) and (other := private / "judge").exists():
            from run.judge import cleared

            quiet = cleared(other.resolve(), shape.start, quiet, mark=o.mark, turn=o.turn)
        if quiet:
            return add(out / "filler", quiet[:1])
    sys.exit(
        "The safeguard clears neither filler, so empty places would show. Give another (filler.tokens, spec/WEIGHTS.md), or lay another question, probe, prompt or policy in a new site. If the bit for caps is revealed, the model doesn't fit."
    )


def walked(out):
    """The cards are tested, every route proves a known batch, and the second copy is made."""
    from run.hall import Seats, Site

    out.mkdir()
    try:
        (
            shift := (partial(Seats, all_rooms=rooms.of_site(o.site)) if room.name else Site)(
                o.site, out, room.words, turn=o.turn, mark=o.mark, room=room, strict=True
            )
        ).walk()
    except Halt as why:
        (private / "HALTED").exists() and mark_halt(why)
        sys.exit(str(why))
    shift.stop()


def lowered(seals):
    """A plan that Lean has kept gets its index records, and with them the verifier's programs."""
    if BUILT.exists() and any(whole.rglob("proof.jsonl.moves")) and not unkept(whole, "bare") and unkept(whole):
        subprocess.run([sys.executable, ROOT / "run/lean.py", "keep", whole, *["--own"] * mine(whole, False), *by_text(whole), "--seals", seals], stderr=subprocess.STDOUT)
        if not (o.unkept or all("proved" in x.split()[-1] for x in unkept(whole))):
            sys.exit(f"Lean hasn't kept the index records, so no proof leaves: run/lean.py keep {whole} --index-records {private}/unchecked")


def as_clients(staged):
    """The check of a first visit, with its copies in the staged folder."""
    kit = room.verifier("ranges")[1].parent
    if not (theirs := door.relay(kit, public, whole.parent) or door.relay(kit, public, public)):
        for end in EARLY.glob("ahead/end"):
            print("If Lean's programs are being built, this waits.", flush=True)
            fcntl.flock(open(end), fcntl.LOCK_SH)
        lowered(staged / "keep")
        built = EARLY.with_name("built") if BUILT.is_relative_to(EARLY.resolve()) else BUILT
        if (built != BUILT or (built / "klv").exists()) and labelled(whole):  # Clients run the programs from the text.
            print("Lean now writes the clients' programs, without the cards. That may take hours.", flush=True)
            if code := subprocess.run(["env", f"KL={built}", sys.executable, ROOT / "run/lean.py", "offer", whole, staged, *["--keep"] * (not o.unkept)], stderr=subprocess.STDOUT).returncode:
                print(f"run/lean.py offer FAILED with code {code}.")
            if not (theirs := door.relay(kit, public, staged)):
                why = "The listed programs are lacking, so this check ISN'T that of clients who take them."
                print(why) if o.unkept else sys.exit(f"{why} No proof leaves, but with --unkept.")
    theirs and shutil.copytree(public / "lean", staged / "lean", dirs_exist_ok=True)
    (staged / "ids").write_text(json.dumps(pinned(staged) | {"kit": folder_sum(kit)}))
    theirs or (closed(staged / CACHE.name) / "lean").symlink_to(CACHE / "lean")
    words = ROOT / "check.py", kit, staged / "ids", staged, "--once", "--lean", "off", "--unkept", *["--toy"] * toy
    done = asked(["env", f"XDG_CACHE_HOME={staged}", sys.executable, *words], 0)
    done.returncode == 1 and halt(f"{staged} is WITHHELD: {done.stdout.splitlines()[-1]}.")
    if done.returncode and "NO VERDICT: the verifier lacks programs" not in done.stdout:
        sys.exit(f"The clients' check gives no verdict, so no proof leaves: {done.stdout[-200:]}")
    if done.returncode or "proved verifier on all proofs" not in done.stdout:
        print("NOT ALL of these proofs met the clients' verifier, only the unproved tool:", *done.stdout.splitlines()[-1:])


def checked(place):
    """A proof that fails is not zero knowledge, so it goes out only behind the verifiers' yes."""
    out = set_aside(private, private / "staged") / "keep"
    o.same_copy and same_proofs(earlier / "kit/par", private / "kit/par")
    for stack, (name, _) in STACKS.items():
        verify(name, private / f"unchecked/{stack}.proof", [stack])
    shutil.copytree(private / "keep/public", out, copy_function=shutil.copyfile)
    if (out / "weights.link").exists():  # Batches bring it. These names go with the commit proof.
        (out / "weights.link").unlink(), shutil.copyfile(o.beside / "public/keep/weights.names", out / "weights.names")
    for stack in STACKS:
        shutil.copyfile(private / f"unchecked/{stack}.proof", out / f"{stack}.proof")
    for path in private.glob("unchecked/*index.seal"):
        shutil.copyfile(path, out / path.name)
    if linked():
        home = private / "apart/root"
        files = {
            "root.proof": home / "root.proof",
            "root.names": home / "public/safeguard.names",
            "root.id": home / "public/safeguard.id",
            "twin.names": out / "weights.names",
        }
        verify("root", files["root.proof"], [])
        heads = "--head", f"weights={out}/weights.proof", "--names", f"weights={out}/weights.names"
        heads += "--head", f"safeguard={files['root.proof']}", "--names", f"safeguard={files['root.names']}"
        said = verify("twin", private / "apart/twin.proof", ["weights"], *heads, "--openings", own := private / "apart/twin.opening")
        for name, path in (files | {"twin.proof": private / "apart/twin.proof"}).items():
            shutil.copyfile(path, out / name)
        add(out / "twin.receipt", revealed.told(records_in(own.with_suffix(".receipt")), own.read_text(), said))
    for path in private.glob("judge/public/keep/"):
        shutil.copytree(path, out.parent / "judge/keep")
    as_clients(out.parent)
    shutil.copytree(out, place, copy_function=shutil.copyfile).chmod(0o755)
    erase(out.parent)
    room.name or shutil.copy(private / "kit.txz", public)
    for name in (f"record/{path.name}" for path in private.glob("programs/record/*") if path.name != "shapes"):  # which may list the model
        (public / "record").mkdir(exist_ok=True)
        told = handed((private / "programs").resolve(), name)
        (public / name).write_bytes(published.spelled(told) if name == "record/record.json" else told)  # whoever planned
    for path in private.glob("judge/public/[kr]e*/"):  # keep and record
        shutil.copytree(path, public / "judge" / path.name, dirs_exist_ok=True)


def offered(plan):
    """The verifier's programs and Lean's small files, for clients."""
    made(private / "kit")
    door.relay(private / "kit", public, plan.parent)
    if (BUILT / "klv").exists():
        print("== offered", flush=True)
        subprocess.run([sys.executable, ROOT / "run/lean.py", "offer", plan, public], stderr=subprocess.STDOUT)


def together():
    """Lean's check of all sites that share keys or a root, ahead of their use, if their plans are kept."""
    if (refused := private / "REFUSED").exists():
        sys.exit(f"Lean didn't pass this site beside the others. Begin another, or mend the cause and remove {refused}.")
    each = (spent := price(private))[0] // spent[1] + 3
    own = {str(private.resolve()): [str(whole) * (not (judges(private) or o.same_copy)), min(1022, (turns() - FIRST) // each)]}
    listed = origin(earlier if o.beside else private) / "keep/master/plans"
    fcntl.flock(lock := os.open(listed.parent, os.O_RDONLY), fcntl.LOCK_EX)  # Setups at once must see each other.
    every = dict(map(json.loads, listed.open() if listed.exists() else ())) | own
    sites = {name: x for name, x in every.items() if x[0]}
    past = any("past" in x.read_text().split() for x in listed.parent.glob("sites"))
    if len(every) > 1 and (past or len(sites) < len(every)):
        print("A judge or links past a share lie outside Lean's check of these sites, so hiding there is argued. Sites on one copy keep soundness alone.")
    if len(sites) > 1 or sites and linked():
        words = "run/lean.py", "beside", *(x for x, _ in sites.values())
        words += ("links=" + ",".join(str(n) for _, n in sites.values()),)
        code = subprocess.run([sys.executable, *words], cwd=ROOT).returncode if (BUILT / "klr").exists() else 3
        code in (0, 2, 3) or refused.touch() or together()
        code == 3 and print("Hiding beside shared PRF keys or a root counts only behind: python3", shlex.join(words))
    len(every) > 1 and print("Clients get their bits, so hiding among these sites holds only as far as lean/CLAIMS.md claims it, whatever Lean's check of them said.")
    board.joined(map(Path, every.keys() - own.keys()), sys.exit)
    with open(listed, "a") as file:
        print(json.dumps(*own.items()), file=file)
    os.close(lock)


UNFIT = "is gone, lacks this site's last batches or has others. It is another log or an older one, or the site was copied or put back and must prove no more."


def logs(private, given, mark, *others):
    """A log begins with what the site has released, and stays."""
    if given and (path := private / "logs").exists() and path.read_bytes() != bytes(given):
        sys.exit(f"This site's log is {path.read_text()}, and stays.")
    if given and not path.exists():
        (private / "done/logs").exists() and sys.exit(f"{path} is gone. Put the name of the site's log back there.")
        inside = any(map(given.is_relative_to, (private.parent.resolve(), mark.resolve())))
        if inside or not sheltered(given).is_file() or given.stat().st_uid != os.geteuid():
            sys.exit(f"{given} must be a file of this account's, apart from the site and its marks.")
        unlogged(private, given, False) is None and sys.exit(f"{given} {UNFIT}")
        with open(given, "a") as file:
            file.write("\n" + (own.read_text() if (own := private / "released").exists() else ""))
            file.flush(), os.fsync(file)
        lay(path, bytes(given)), (private / "done/logs").touch()
    for x in private, *others:
        if (path := x / "logs").exists() and unlogged(x, log := Path(path.read_text())) is None:
            sys.exit(f"{log}, the log of {x.parent}, {UNFIT}")
    (private / "logs").exists() or print("This site has no log (--log), so an image of it and its marks can be put back unseen.")


def uncache(*paths):
    """A full file cache makes the loading of weights many times slower."""
    began = time.monotonic()
    for path in (path for given in paths for path in (given, *given.glob("*")) if path.is_file()):
        with open(path, "rb") as file:
            os.posix_fadvise(file.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
    print(f"== uncache: {time.monotonic() - began:.0f} s", flush=True)


def size(folder):
    return sum(os.lstat(os.path.join(at, name)).st_blocks for at, _, names in os.walk(folder) for name in names) * 512


def marks(private, given):
    """Once there are keys, their folder stays."""
    site = json.loads(path.read_text()) if (path := private / "site.json").exists() else {}
    if given and site and site.get("mark") != str(given):
        if Path(site.get("mark", given)).exists() and "mark" in site and (private / "keep").exists():
            sys.exit(f"The marks of this site lie in {site['mark']}. Leave out --mark, or move that folder.")
        path.write_text(json.dumps(site | {"mark": str(given)}))
    return given or Path(site.get("mark", MARK))


def unlinked(site):
    if links := [
        x for name in ("public", "text") for x in (site / name, *site.glob(f"{name}/**/*")) if x.is_symlink()
    ]:
        sys.exit(f"{links[0]} is a link. Setup opens and replaces what lies there, so copy from it instead.")
    if not (site / "private/site.json").exists() and {*os.listdir(site / "public")} - {"lean"}:
        sys.exit(f"{site}/public has files of an earlier setup, which would be published again. Move them away.")


def step(make, place):
    if (done := private / "done" / make.__name__).exists():
        return
    toy and set_aside(private, place)
    if os.path.lexists(place) and (
        place.is_symlink() or make.__name__ not in ("converted", "scored", *["keep"] * mastered())
    ):  # These go on.
        sys.exit(
            f"{place} is left of a step that broke off. A person must rename or erase it{' but for its folder master' * (make is keep and (private / 'done/master').exists())}. It can hold PRF keys and unchecked proofs, which are as secret as the weights."
        )
    began = time.monotonic()
    make(place)
    done.write_text(
        said := f"{make.__name__}: {time.monotonic() - began:.0f} s, {size(place) * place.resolve().is_relative_to(o.site) / 2**30:.1f} GiB\n"
    )
    print("==", said, end="", flush=True)


if __name__ == "__main__":
    sys.excepthook = ended
    parser, absolute, places = argparse.ArgumentParser(usage=__doc__), lambda path: Path(path).resolve(), []
    for name in "checkpoint", "plan", "site":
        parser.add_argument(name, type=lambda path, look=str if name == "checkpoint" else sheltered: places.append(path) or absolute(look(path)))
    for name in ("--guard", "--converted", "--samples", "--member", "--served", "--beside", "--judge", "--log"):
        parser.add_argument(name, type=absolute)
    parser.add_argument("--turn", type=shlex.split, default=[])
    parser.add_argument("--mark", type=lambda path: sheltered(path).resolve())
    parser.add_argument("--open")
    parser.add_argument("--seating")
    parser.add_argument("--share", type=str)
    for name in "--ahead", "--bare", "--cards", "--published", "--same-copy", "--unkept", "--drawn":
        parser.add_argument(name, action="store_true")
    o, _ = parser.parse_args(), os.umask(0o77)
    o.ahead |= o.bare
    [sheltered(x) for name in ("plan", "served", "converted", "guard") if (x := getattr(o, name, None))]
    if rooms.recorded(o.plan):
        (ROOT / "run/long").is_dir() or sys.exit("This tree lacks the setup for length keys.")
        words = [*sys.argv[1:]]
        [words.remove(x) for x in places]
        os.execv(
            sys.executable,
            [sys.executable, ROOT / "run/long/setup.py", "setup", places[0], places[2], "--plan", places[1], *words],
        )
    o.share, whole = fixed_share(o, linked()), o.plan
    (o.open or o.seating) and sys.exit("--open and --seating are for length keys.")
    public, private, room = o.site / "public", o.site / "private", rooms.Room("", o.site)
    config = json.loads((o.checkpoint / "config.json").read_text())
    inner = config.get("text_config", config)
    toy = header(setup := o.plan / "0/setup.jsonl")["toy"]
    if toy != ("toy" in config) or toy and o.converted and not o.beside:
        sys.exit("A toy's keys hide nothing, so they go only with a checkpoint of run/toy.py or drawn.py.")
    invented(o, config)
    function = "hybrid" if "kinds" in header(setup)["config"] else header(setup)["name"].split("/")[0]
    of_class = function == "menu" and read_model(o.plan / "record/record.json", toy)["frame"]
    kind = "twelve" if of_class else function.replace("ints", "ten")
    of_class or toy or o.drawn or o.converted and kind != "hybrid" or o.beside or member.admitted(
        "long" if fixes_of("long") else kind, o.checkpoint, fixes_of(), *o.plan.glob("record/model") if kind in FLOATS else ()
    )
    if of_class and not toy:
        kind, wide = looked(of_class, o.checkpoint, config, o.converted)
    fit = "--room 80.8 --binary-runs 3" if of_class else "--padding skip" if (tight := crowded()) else FIT[kind]
    if o.beside:
        earlier = begun(o.beside, new=False) / "private"
        o.mark = o.mark or marks(earlier, None)
        o.converted, o.served, theirs = (
            earlier / "converted",
            o.served or next((x.parent for x in earlier.glob("served/venv")), None),
            beside(),
        )
    plain = toy and not o.cards
    if o.beside and (o.published or json.loads((earlier / "site.json").read_text()).get("published")):
        sys.exit("A published site stands beside no other.")
    if kind == "ten" and not (o.converted or toy):
        sys.exit("Fastest takes --converted.")
    o.bare or further.meets(inputs(o.plan), o.judge)
    if (shape := Shape(rooms.planned(o.plan))).judge:
        o.log and sys.exit("A judge is held to the logs of the sites that it serves.")
        o.served = sys.exit("A judge takes whole slots.") if shape.spans > 1 else o.checkpoint  # It writes nothing.
    taken()
    (known := trusted(o.plan, toy)) or toy or o.ahead or vouched(o.plan) or required(o.plan)
    toy or sampled(o.plan)
    if not (plain or o.ahead) and Path("/proc/swaps").read_text().count("\n") > 1:
        sys.exit("This machine has swap, where secrets would stay, so the prover refuses it (swapoff -a).")
    (begun(o.site) / "public").mkdir(exist_ok=True)
    unlinked(o.site)
    (closed(private) / "done").mkdir(exist_ok=True)
    o.share and lay(private / "share", o.share.encode())
    if o.served and (o.served / "cache").exists() and not marked((o.served / "cache").resolve()):
        sys.exit(f"The writer couldn't write in {o.served}. If it is your own folder, own.py takes it.")
    if o.mark and any(x.is_relative_to(o.mark) for x in (o.checkpoint, o.site, *filter(None, [o.served]))):
        sys.exit(f"The writer is shut out of {o.mark}, so give the marks a folder of their own.")
    o.mark = sheltered(marks(private, o.mark))
    toy or local(private, o.mark)
    logs(private, o.log, o.mark, *([earlier] if o.beside else []))
    if (private / "HALTED").exists():
        sys.exit(f"{private} has HALTED. Mend the cause, and remove that file.")
    record = {
        "function": function,
        "checkpoint": str(o.checkpoint),
        "plan": header(o.plan / "proof.jsonl")["plan"],
        "toy": toy,
        "plain": plain,
        "published": o.published,
        "bare": o.bare,
    }
    if not (path := private / "site.json").exists():
        words = f"--check --defer --pin --searchers 8 {fit}"
        path.write_text(json.dumps(record | {"prover": words, "mark": str(o.mark)}))
    if not record.items() <= ({"published": False, "bare": False} | json.loads(path.read_text())).items():
        sys.exit(f"{o.site} was begun with another checkpoint or PK, or otherwise as to --published or --bare")

    try:
        fcntl.flock(lock := os.open(private, os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        sys.exit(f"Another call, or a program that it started, is setting up {o.site}.")
    held.insert(0, lock)
    GIB["keep"][kind] = kept_gib(setup, GIB["keep"][kind])
    due = sum(
        sizes.get(kind, 10)
        for name, sizes in GIB.items()
        if not (toy or getattr(o, name, None) or (private / name).exists() or o.bare and name != "converted" or o.ahead and name in ("keep", "index") or name == "index" and all(indexed().values()) or name == "keep" and o.same_copy)
    )
    if not (toy or o.ahead or (private / "apart").exists() or o.beside and rooted()):
        due += GIB["keep"][kind] // 2 * bool(linked())
    if due > (free := shutil.disk_usage(private).free >> 30):
        sys.exit(f"This needs about {due} GiB of disk, and {free} are free.")

    o.judge and not (private / "judge").exists() and (private / "judge").symlink_to(begun(o.judge, new=False))
    step(text, o.site / "text")
    aside = (pool := ThreadPoolExecutor()).submit(*(int,) if o.bare else (step, served, private / "served"))
    for make_next in *[converted, model] * (kind not in FLOATS), weights:
        aside.done() and aside.result()
        step(make_next, private / make_next.__name__)
    dealt(private / "weights")
    planning = pool.submit(step, programs, private / "programs")
    for make_next in [bounded, *[scored] * (not (toy or o.ahead))] * bool(of_class):
        step(make_next, private / make_next.__name__)
    planning.result()
    o.bare and sys.exit()
    of_class or not tight or step(placed, private / "placed")
    if making := not (private / "done/kit").exists():  # Its audits need no cards, so they run beside them.
        set_aside(private, private / "kit", private / "kit.txz")
        words = (
            "nice",
            sys.executable,
            "kit.py",
            "make",
            private / "programs",
            private / "unchecked",
            private / "kit",
            *private.glob("judge/private/kit"),
            "--wait",
        )
        making = subprocess.Popen(
            words, cwd=ROOT, stdin=subprocess.PIPE, stdout=open(private / "log", "a"), pass_fds=held
        )
    if o.ahead:
        making and making.communicate(b"end"), aside.result()
        sys.exit(making and making.returncode)
    try:
        for make_next in keep, index, unchecked, apart:
            making and making.poll() and kit(None)
            step(make_next, private / make_next.__name__)
        if not plain and o.mark.stat().st_dev == private.stat().st_dev:
            print(f"The marks in {o.mark} share the site's disk, so an image of it can be put back unseen.")
        aside.result()
        uncache(
            private / "keep/master", private / "converted/moments", *[o.checkpoint] * (kind in ("ten", "twelve"))
        )  # vLLM has its own copy of Maverick.
        step(kit, private / "kit")
    finally:
        making and making.terminate()
    step(first, private / "first")
    plain or step(walked, private / "walked")
    (private / "done/checked").exists() or set_aside(private, public / "keep", public / "judge")
    step(checked, public / "keep")
    offered(o.plan)
    ids = pinned(public)
    if not (public / "ids.json").exists():
        for _ in range(SHEETS):
            seeds.hand(o.site, SHARES)
        (public / "ids.json").write_text(json.dumps(ids) + "\n")
    for path in public, *public.rglob("*"), o.site / "text", *o.site.glob("text/*"):
        path.is_symlink() or path.chmod(
            (0o755 if path.is_dir() else 0o644) & ~(7 * path.is_relative_to(o.site / "text"))
        )
        os.utime(path, follow_symlinks=False)  # Dates would tell how long each step took.
    o.published and say_published()
    print("Clients pin:", *typed(ids), folder_sum(private / "kit"), text_sum(o.site / "text"))
