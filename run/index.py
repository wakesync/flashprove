# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""Plans all programs for a model, its constraints and protocol parameters, and writes the three keys. It needs no weights.

    python3 run/index.py MODEL CONSTRAINTS ... PAR KEYS [--settings DIR] [--cards [--seating length|booked] | --from PUBLIC] [--judge VK] [--kept|--unkept] [--hiding] [--toy] [--prover] [--host FILE] [--crowd MEMBER ...]

Take the texts from someone whom you trust, or read them. A provider runs this itself, since a handed prover key could bare its weights.
KEYS/prover gets the commit key and the prover key, which other commands call PK. KEYS/verifier gets the verifier key, or VK, and for one length verifier.txz the same.
That key holds commitments to the index. With --cards the GPU prover makes them in KEYS/index (70 GB for each length key, total program and commit program), for a toy the plain one. With --from they come from the public folder of the provider whom you check, and may fit no other. Either way they are checked against the own index, also in a later call. A provider's commit takes those in KEYS/index, and else makes them.
Files that a text names lie beside it or in DIR, under their name or digest. Public numbers also follow from the settings.json in DIR: run/convert.py's folder, or PUBLIC/record, which is the default. Public patterns want the file of the tokens' bytes (run/guard.py; PUBLIC/record has it).
KEYS/judge gets the keys of the spec's judge, under which its provider commits first, unless VK is the own verifier key for it.
All programs follow from the texts and the lists of labels (spec/COMPILER.md). With --hiding Lean also checks that the members of --crowd, given by their models, look alike. A toy class names its host's file without the ending, and DIR has a member's model.json.
If Lean's programs are built (run/lean.py), they check the parameters and keep them, with --hiding also for completeness and zero knowledge. Behind build --checked, emit writes the files of whole listed sets. If they say no, there are no keys. Nor are there any without them, but for a toy (client/src/road/unkept.txt), which --kept holds to that too. --unkept gives the keys all the same, which aren't shown sound.
--prover ends ahead of the verifier key. The same call goes on behind the last step that ended, and reads neither changed plans nor a late --crowd. run/README.md has times and memory. The exit code is 0 for keys, 1 for a refusal, and 3 if the call is wrong.
"""

import argparse
import fcntl
import json
import os
import subprocess
import sys
from functools import partial
from multiprocessing import get_context
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
import kit
from own import STATE, begun, fence, fresh, handed, private, set_aside, sheltered, take
from plan.pinned import PINS
from run import examples, published, rooms
from run.kit import copied
from run.lean import BUILT, REFUSED, by_text, closed, unkept
from statement import derive, fitted, limits, spec, specified
from statement.joined import judged
from statement.keys import FAULTS, files as named_in, holds


def planned(out):
    fence(fresh(out, itself=True))
    lean = BUILT if BUILT.exists() else None
    if toy and model["function"] != "menu":  # The plain prover wants small codes.
        sys.path.append(str(ROOT / "tests"))
        import row

        small = row.PAIRED if model.get("long", model["function"] == "far") else row.TOYS[model["function"].replace("ints", "ten").replace("hybrid", "whole")][1]
    if model["function"] == "far":
        more = dict(toy=True, tape=None, set=dict.fromkeys(("proof", "total", "ranges"), small)) if toy else {}
        rooms.plan(out, o.keys, {name: x | more for name, x in rooms.rows_of(model).items()}, model["specs"])
        for x in [] if known or toy else out.glob("*/total.jsonl"):  # Ahead of Lean and cards.
            kit.within(x.with_name("proof.jsonl"), [*kit.once_for_all(out), x, *kit.index_of(x.resolve())])
    elif (out / "record").exists():
        pass
    elif toy and model["function"] != "menu":
        own = kit.laid(model, out) | dict.fromkeys(["moves", "plans"] * bool(lean), True)
        kit.settle(lean)
        kit.plan(own, out, partial(lambda model, name, at: row.planner(model, name, at, small, True), own))
    else:
        kit.planned(model, out, toy, lean)
    if o.crowd:
        words = sys.executable, "-m", "functions.menu.crowd", out / "class", *o.crowd
        lines = subprocess.run(words, cwd=ROOT, check=True, stdout=subprocess.PIPE).stdout
        lines.count(b"\n") == len(o.crowd) or sys.exit("--crowd takes members in different sizes.")
        (out / "record/shapes").write_bytes(lines)
    linked and kit.apart(out, lean)
    lean and not (toy or model["function"] == "ints") and published.tell(out)


def run(*words):
    return subprocess.run([sys.executable, *words], cwd=ROOT).returncode


def unsealed(why):
    """What a provider gave doesn't stay."""
    [x.unlink() for x in prover.rglob("*.jsonl.seal")]
    sys.exit(why)


def kept(plan, file):
    """Lean checks the schedules, and then the commitments to the index."""
    if BUILT.exists() and any(plan.rglob("proof.jsonl.moves")) and (o.hiding or file == "kept" or refused.exists() or unkept(plan, file)):
        if run("run/lean.py", "keep", plan, "--own", *by_text(plan) * (file == "kept"), *["--hiding"] * o.hiding):
            public and file == "kept" and not o.unkept and unsealed(f"No verifier key: Lean refuses the commitments of {public}.")
            o.hiding and refused.write_text("hiding") or refused.touch()  # A later call asks again.
            print("Lean's check ends in a no.") if o.unkept and not o.hiding else sys.exit("No keys: Lean's check ends in a no.")
        elif not o.unkept:
            refused.unlink(missing_ok=True)
    elif o.hiding:
        parser.exit(3, "--hiding takes Lean's programs, also while the parameters are derived.\n")
    if left := unkept(plan, file):
        why = f"Lean hasn't kept all ({', '.join(left)})"
        sys.exit(f"No keys: {why}.") if strict else print(f"{why}, so these keys aren't shown sound.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__, allow_abbrev=False)
    parser.add_argument("texts", nargs="+")
    for name in "keys", "--settings", "--from", "--judge":
        parser.add_argument(name, type=lambda path, look=sheltered if name == "keys" else Path: look(path).resolve())
    for flag in "--kept", "--unkept", "--hiding", "--toy", "--cards", "--prover":
        parser.add_argument(flag, action="store_true")
    parser.add_argument("--seating", choices=rooms.SEATS)
    parser.add_argument("--host")
    parser.add_argument("--crowd", nargs="+", default=[], type=lambda path: str(Path(path).resolve()))
    parser.error = lambda why: parser.exit(3, f"{why}; -h has the options.\n")
    o, _ = parser.parse_args(), os.umask(0o77)
    public = vars(o)["from"]
    try:
        (s, par), files = specified.given(*o.texts), specified.named_files(o.texts)
        texts = spec.texts(s) | {"par": spec.canonical(par)}
        for folder in filter(None, (o.keys, o.settings, public and public / "record")):
            files |= {name: x for name in {*named_in(texts)} - files.keys() if (x := handed(folder, name, 2**28)) and spec.hashed(x) == name}
            if {*named_in(texts)} - files.keys() and derive.folds(s) and (own := copied(folder)):
                files |= {spec.hashed(x): x for x in fitted.written(own)[1].values()}
            for name in {spec.get(x, "model")[1] for x in spec.of_kind(s.blocks, "Judge").values()} - files.keys():
                if (x := handed(folder, name, spec.LARGEST)) and spec.digest(x.decode("latin1")) == name:
                    files |= specified.named_files([folder / name]) | {name: x}
        if lacks := sorted({*named_in(texts)} - files.keys()):
            parser.exit(3, f"The file 0x{lacks[0]} is missing. It lies beside the texts, or follows from --settings.\n")
        toy, linked = derive.is_toy(par), spec.get(par, "linked") != "none"
        toy and not o.toy and parser.exit(3, "These parameters are a toy's, which hides and proves nothing. It takes --toy.\n")
        model = derive.recorded(s := specified.with_files(s, files), par, o.keys, o.host)
        judges = [specified.texts(*x) for x in judged(s, par)]
        o.judge and not judges and parser.error("--judge is for a spec that has one")
        [*map(print, limits.notes(s, par))]
    except FAULTS as why:
        sys.exit(f"NO: {spec.said(why)}")
    known = examples.name_of(texts) in PINS
    derived, prover, verifier = map(o.keys.joinpath, ("derived", "prover", "verifier"))
    if (strict := o.kept or (REFUSED or not known) and not (toy or o.unkept)) and not BUILT.exists():
        parser.exit(3, f"No keys without Lean's programs in {BUILT}: python3 run/lean.py build\n")
    for name, x in ({name: x.encode() for name, x in texts.items()} | files).items():
        (own := begun(o.keys) / name).exists() or own.write_bytes(x)
        own.read_bytes() == x or parser.exit(3, f"{o.keys} was begun with another {name}.\n")
    try:
        fcntl.flock(os.open(o.keys, os.O_RDONLY), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        parser.exit(3, f"Another call is at work in {o.keys}.\n")
    o.kept and o.unkept and parser.error("--kept doesn't go with --unkept")
    o.hiding |= (refused := o.keys / "refused").exists() and refused.read_text() == "hiding" and not o.unkept
    texts = [*map(o.keys.joinpath, texts)]  # What is planned is held to these.
    if (reads := strict and not toy) and not (BUILT / "kld").exists():
        parser.exit(3, f"{BUILT} lacks kld: python3 run/lean.py build\n")
    for words in (("check", *texts), ("walk", *texts[:-1])) * reads:
        if (said := subprocess.run([BUILT / "kld", *words], capture_output=True, text=True)).returncode:
            sys.exit(f"NO: Lean's reader says {ascii(said.stdout + said.stderr)}")
    for own in judges * (not o.judge):
        [(begun(home := o.keys / "judge") / name).write_text(x) for name, x in own.items()]
        words = *(f"--{x}" for x in ("kept", "unkept", "hiding", "toy", "cards", "prover") if vars(o)[x]), *(["--from", public / "judge"] if public else [])
        run("run/index.py", *map(home.joinpath, own), home, "--settings", o.keys, *words) and sys.exit("No keys for the judge.")
        o.judge = home / "verifier"
    if not (prover.exists() or (o.keys / "derived.done").exists()):
        "rooms" in model or (derived / "record").exists() or set_aside(o.keys, derived)  # Those go on.
        if model["function"] != "ints":
            model["settings"] = toy and o.settings or derived
        print(f"Deriving in {derived}. It says little for minutes, or with Lean for up to an hour.", flush=True)
        (fenced := get_context("fork").Process(target=planned, args=[derived])).start()
        fenced.join() or fenced.exitcode and sys.exit("No keys.")
        (o.keys / "derived.done").touch()
    holds(plan := begun(prover if prover.exists() else derived, new=False), *texts)
    toy or kit.enough(plan, spec.canonical(par))
    known and not closed(plan) and print(f"These texts have listed keys, but {plan} has others.")
    kept(plan, "bare")
    prover.exists() or take(derived.rename(prover))
    print(f"commit key and prover key: {prover}")
    o.prover or "judge" in model["safeguard"] or print(o.keys, file=open(private(STATE) / "keys", "a"))  # ./fp commit and run look here.
    if (public or o.cards or toy) and not (o.prover or verifier.exists()):
        more = *filter(None, [o.judge]), *["--unkept"] * o.unkept, *["--seating", o.seating] * bool(o.seating)
        made = set_aside(o.keys, *(x for at in ("", "index/") for x in o.keys.glob(f"{at}kit*")), o.keys / ("index/" * (not public) + "kit"))
        words = ("make", prover, public, made) if public else ("index", prover, made.parent)
        run("run/kit.py", *words, *more) and unsealed(
            "No verifier key." + f" If an index record doesn't fit, {public} was derived from other texts, or with another build of Lean's programs or none." * bool(public)
        )
        holds(made, *texts)
        usual = known and not (linked or o.judge or o.unkept or public and rooms.names(public) and handed(public, "seats", 16) in map(str.encode, rooms.SEATS))
        if public and usual and rooms.kit_sum(made) not in (ROOT / "client/kits.txt").read_text():
            unsealed(f"No verifier key: these parameters have a listed one, and {public} gives another.")
        kept(prover, "kept")
        [x.rename(verifier.with_suffix(x.suffix)) for x in (*made.parent.glob("kit.txz"), made)]
    if verifier.exists():
        listed = (own := rooms.kit_sum(verifier)) in (ROOT / "client/kits.txt").read_text()
        print("verifier key:", verifier, own, ("(listed)" if listed else "(not listed)"))
        told = (json.loads(x.read_text()).get("commit", {}) for x in verifier.glob("*facts") if "judge-" not in x.name)
        print(*sorted({f"commit key of {stack}: {x}" for keys in told for stack, x in keys.items()}), sep="\n")
    else:
        print("The verifier key comes from this call with --cards or --from PUBLIC, or with the first commitment.")
