# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The indexer: OUT gets the prover and commit keys, and VK the verifier key, by which check.py verifies. It needs no weights, and only index needs cards.

    python3 kit.py plan MODEL OUT [--toy]   plans all programs and compiles their circuits, for a provider and an indexer alike
    python3 kit.py join MODEL OUT d [--toy] plans in OUT/d the programs of one more model of a class
    python3 kit.py sample MODEL OUT [--toy] audits a class on small models that have all its kinds; plan does so too, but for a toy
    python3 kit.py twin OUT [--rows]        if wanted, adds those that give the weights one commitment for all keys;
                                            with --rows it names only the matrices, which long requests share with a record that has "group"
    python3 kit.py make OUT KEEP VK [JUDGE]
                                            audits them, compares circuits and verifier programs with them, checks the index records, and prints the key's digest;
                                            VK.txz has the same files, for shipping; a key over 250 MB ships as a folder
    python3 kit.py index OUT KEYS [JUDGE]
                                            does so without a provider: PROVER commits each index in KEYS/NAME, for its option --index, and KEYS/kit gets the verifier key

MODEL is a folder with canonical texts and the files that they name, such as a provider's PUBLIC/record. In tests it may be a record (record.py), whose keys have no spec. run/index.py takes other texts. With --lean FOLDER, which holds Lean's programs (run/lean.py), plan and twin
also write the schedules, take Lean's circuits and print their digest, one for each batch program. At its end plan refuses tensors that these programs don't know. OUT must be the indexer's own. KEEP has NAME.seal for each index (plan/common.py), from anyone.
With --wait, make reads KEEP only once its input has ended, and stops there if that wasn't empty. JUDGE is the indexer's own VK for the spec's judge.
VK depends on MODEL, the index records, Lean's circuits if taken (emit's for plan/compiled.txt) and the lists of labels (spec/MACHINE.md, section 13) alone (a file that it names by digest lies beside it, under that name), so indexers can compare digests.
With length keys OUT/NAME has one's batch program, and VK/NAME its key. "room MODEL OUT NAME" plans one ahead, and plan then takes it untested, so it must be the indexer's own too.
"again MODEL OUT --lean FOLDER" gives bf16's length keys Lean's digests anew, and so new indexes. "seals OUT KEEP" is make's check of the index records alone, which lays each beside its program. A prover's weights need OUT/0/tape* beside them.
The variable PROVER names a prover that commits each index again, at full size on cards, and refuses any but the usual ones. With --unkept, make and index take programs that Lean hasn't kept, which aren't shown sound.
"""

import os
import sys

if (
    __name__ == "__main__" and os.environ.pop("PYTHONPATH", None) is not None
):  # No module comes from the caller's folders.
    os.execv(sys.executable, sys.orig_argv)
import json
import lzma
import pickle
import re
import shutil
import subprocess
import tarfile
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from functools import cache, partial
from multiprocessing import Pipe, get_context
from multiprocessing.connection import wait as ended
from pathlib import Path
from tempfile import TemporaryDirectory, TemporaryFile
from threading import Event

import record
from faults import pad
from functions.ends import facts
from functions.menu import classes
from own import fence, fresh, handed, marked, set_aside, sheltered, usage
from plan import blind, common, first_visit, members, pinned
from plan.audit import audit, of_class, together
from plan.common import held
from plan.extra import extra
from plan.moves import kernel, layout
from plan.progress import MARK
from plan.size import size
from plan.taped import agrees, taped
from plan.thin import digest, public
from plan.tried_masks import masked
from run import examples, published
from run.keeps import opens
from run.lean import BUILT, made, passed, required, vouched
from run.rooms import toys_only
from statement import joined, keys as texts

ONCE = {"weights": "ranges.jsonl", "safeguard": "0/guard.jsonl"}
LINKS = "0/link.jsonl", "0/guard-link.jsonl"
TWINS = "0/twin.jsonl", "0/root.jsonl", "0/root-link.jsonl"
FIXED = {  # layouts of the published weights, which have passed fixed()
    "7cfca6167b5639ed14aa27bf8590b86a06d76c63680cb5d4677bd9c4ebf63167",
    "b8125cf7450ff7171f4c58d875a27aee8df437d7276549a574a19a714860853a",
    "30aa1deef4d5db70f84ef6e4a84e69931e0e3132a5f0210081fc82f5e93b9146",
    "15ff0226bfa3ad6366dd55115bfbb7c519e6615a153bc7f569031ac9d7bdc0e0",
}


# Planners are then about a tenth quicker. They must not take pages that the machine has reserved.
running = set()  # the steps at work, and None once one has failed


def run(words, env=None):
    last, name = (
        deque(maxlen=4),
        [words[0], *(x.parent.name if x.name == "setup.jsonl" else x.name for x in words if isinstance(x, Path))][-1],
    )
    with (
        TemporaryFile() as said,
        subprocess.Popen(
            [sys.executable, "-E", "-m", *words],
            cwd=first_visit.ROOT,
            env=env,
            stdout=said,
            stderr=subprocess.PIPE,
            text=True,
        ) as done,
    ):
        running.add(done)
        None in running and done.terminate()
        for line in map(str.rstrip, done.stderr):
            print(f"{name}: {line}", flush=True) if line.startswith(MARK) else last.append(line)
        said.seek(0)
        told = said.read()
        for line in (x for x in told.splitlines() if b"AUDIT FAILS" in x):
            print(f"{words[0]}: {line.decode(errors='replace')}", flush=True)
    running.remove(done)
    if done.returncode:
        why = "it was killed, most likely for want of memory" if done.returncode == -9 else "\n".join(last)
        sys.exit(f"This step failed: python3 -m {' '.join(map(str, words))}\n{why}")
    return told


def or_none(work, *words):
    """If it fails, the steps beside it end too."""
    try:
        return work(*words)
    except BaseException:
        running.add(None)
        [x.terminate() for x in filter(None, [*running])]
        raise


def tools(lean):
    """The one of Lean's programs that compiles tapes and prints pins."""
    return lean / ("klt" if (lean / "klt").exists() else "klv")


def settle(lean=None):
    """The caller's variables have no say in a plan."""
    for name in "TAPE", "THIN", "COMMON", "LIVE", "KLB", "KLT", "HEAD", "SHARE", "WORDS":
        os.environ.pop(name, None)
    if lean:
        os.environ.update(KLB=f"{lean}/klb", KLT=f"{tools(lean)} tape", LEAN_ABORT_ON_PANIC="1")
        os.environ.setdefault("LEAN_STACK_SIZE_KB", "4000000")


def laid(model, out):
    """With the class or the settings that follow from the texts in files."""
    for key, name, place in ("frame", "class", str(out / "class")), ("settings", "settings", out):
        if type(model.get(key)) is dict:
            out.mkdir(parents=True, exist_ok=True)
            (path := out / f"{name}.json").exists() or path.write_text(json.dumps(model[key]))
            path.read_text() == json.dumps(model[key]) or sys.exit(f"{out} was begun with other texts")
            model = model | {key: place}
    return model


def following(model, out):
    """With the class and the texts of a finished plan."""
    own = {"frame": str(out / "class")} if (out / "class.json").exists() else {}
    return model | own | ({"specs": told} if (told := texts.inputs(out)) else {})


def planned(model, out, toy=False, lean=None, member=None, room=None, samples=False):
    """Plans a record. 'lean' is the folder of Lean's programs."""
    for path in first_visit.VERIFIER, *([lean / "klb", tools(lean), *[lean / "emit"] * (not (toy or member))] if lean else []):
        if not os.access(sheltered(path), os.X_OK):
            sys.exit(f"{path} is missing: {'./build.sh verifier' if path == first_visit.VERIFIER else 'run/lean.py build'} makes it")
    fresh(out)
    left = r"\.own|\.scratch|(class|settings)\.json"
    left += r"|0|tapes|samples|found.*|(setup|ranges)\.jsonl.*|proof\.jsonl\..*|record\.part" * ("rooms" in model)
    if not member and any(not (x in record.rooms(model) or re.fullmatch(left, x)) for x in os.listdir(out)):
        sys.exit(f"{out} must be new or empty" + ", or have these length keys unfinished" * ("rooms" in model))
    model = following(model, out) if member else laid(model, out)
    if model["function"] == "ints" and not (settings := model["settings"] / "settings.json").exists():
        sys.exit(
            f"{ascii(str(settings))} is missing: the converted weights have it, and the record lies beside it or names its folder"
        )
    if odd := [
        x
        for x in map(Path(model.get("settings", out)).joinpath, ("settings.json", "model.json", "private.json"))
        if x.exists() and (not x.is_file() or x.stat().st_size > 2**26)
    ]:
        sys.exit(f"{ascii(str(odd[0]))} is no plain file of at most 64 MiB")
    if name := (model.get("safeguard") or {}).get("token_bytes"):
        tokens(model, name)
    if not (lean or member) and any(out.glob("*/*.laid")):
        sys.exit(f"{out} was begun with --lean")
    if not toy and (model.get("for_tests") or model.get("nested")):
        sys.exit("only a toy's record may be for tests, or nest chats")
    if model["function"] == "menu":
        lengths, asked = [*classes.listed(model["frame"]).get("lengths", ())], [str(x[2]) for x in model.get("rooms", ())]
        if "positions" in model or asked != [n for n in lengths if n in asked] or lengths and ("slots" in model or not asked):
            sys.exit(f"A set has some of its class's lengths, in their order: {lengths}")
    if member and member not in [*"123456789"]:
        sys.exit("a member's number is one of 1 to 9")
    settle(lean)
    moves = masked(batches(out)[0]) if member else bool(lean)
    model, known = model | dict.fromkeys(["moves", "plans"] * moves, True), " ".join(pinned.PINS.get(examples.name_of(model.get("specs")), ()))
    if model["function"] == "menu" and not (toy or member):
        model["settings"] = out  # A class is planned from no member.
    tapes = record.circuits(model) if lean else {}  # Those of another compiler are searched.
    if room:
        planner = partial(record.planner, model, toy=toy)
        model["function"] == "menu" and (out.mkdir(exist_ok=True) or find_words(model, out, planner, 16e9))
        return plan_rooms(model, out, planner, room, tapes)

    @cache
    def pinned_as():
        if lean and not (toy or member):
            pin = " ".join(
                first_visit.run(tools(lean), "pin", *kernel.words(out, name)).split()[-1]
                for name in kernel.batches(out)
            )
            print(f"pin {pin}" + (", the listed one" if pin == known else f", NOT the listed {known}" * bool(known)), flush=True)
            return pin

    spare = any({*(known or "?").split()} <= {*x} for x in published.rows("plan")) if lean else known and published.rows("sampled")
    plan(model, out, partial(record.planner, model, toy=toy), member, tapes, pinned_as, spare and not samples)
    return pinned_as()


def grounds(model, planner):
    """All that a room's programs rest on: record, code, settings and Lean's programs."""
    files = sorted(
        path
        for top in ("plan", "functions", "statement", "verifier/src", "third_party")
        for path in (first_visit.ROOT / top).rglob("*")
        if path.suffix in (".py", ".txt", ".json", ".rs")
    )
    files += (
        [Path(__file__), Path(record.__file__), first_visit.ROOT / "client/src/road/labelled.txt"]
        + [Path(model["settings"], name) for name in ("settings.json", "private.json") if "settings" in model]
        + [Path(f"{model.get('frame')}.json")]
        + [Path(os.environ[key].split()[0]) for key in ("KLB", "KLT") if key in os.environ]
        + [Path(os.environ[key].split()[0]).with_name("emit") for key in {"KLT"} & {*os.environ}]
    )
    words = ({key: x for key, x in model.items() if key not in ("settings", "folder", "frame")}, planner.keywords)
    return digest(
        json.dumps(words, default=str).encode()
        + b"".join(digest(path.read_bytes()).encode() for path in files if path.exists())
    )


def plan_rooms(model, out, planner, only=None, tapes={}):
    if model["function"] == "far":
        return extra("functions.far.kit").in_rooms(model, out, planner, only, tapes)
    rooms = record.rooms(model)
    sizes = common.plan(
        out,
        {name: tapes.get(name) if tape is None else tape for name, (_, tape) in rooms.items()},
        lambda name, env: run(planner.func(rooms[name][0], "proof", out / name, **planner.keywords), env),
        only,
        grounds(model, planner),
    )
    print("rooms:", json.dumps([[name, x["slots"], x["positions"], sizes[name]] for name, (x, _) in rooms.items()]))


def find_words(model, out, planner, room):
    own, basis = classes.listed(model["frame"]), {key: model.get(key) for key in ("frame", "cards", "fixes")}
    find = lambda n, home: run([*in_room(planner, model | {"positions": int(n)}, "proof", home), "--words"])
    members.find_words(out, own.get("lengths", [str(own["positions"])]), find, room, grounds(basis, planner))


def in_room(planner, model, name, home):
    """The command for a class's program. A room's has the room's name ahead."""
    room, name = Path(name).parent, Path(name).name
    own = record.rooms(model)[room.name][0] if room.name else model
    return planner.func(own, name, home / room, **planner.keywords)


def states(model, out):
    "specs" in model and texts.write(model["specs"], out, model["folder"])


def fixed(out):
    """Lean's digest of a layout leaves out tensors that its function lacks, and an ID wouldn't say where these lie. A class must be kept anyway."""

    def told(at):  # with a further digit in a factor or name
        return layout.asked(kind, text[:at] + "1" * bool(at) + text[at:], *"1234567")

    for key, kind in [("safeguard", "guard"), ("model", "model")][: 2 - any(out.glob("*.class"))]:
        paths = [path for at in ("", "*/") for path in sorted(out.glob(f"{at}[pr]*.jsonl.{key}.laid"))]
        headers = [first_visit.header_of(path.with_suffix("").with_suffix("")) for path in paths]
        if all(x["toy"] for x in headers):
            continue
        found = {
            text: [*re.finditer(r"^\d+ (?:weight|guard) (\S+) .*\n", text, re.M)] for text in map(Path.read_text, paths)
        }
        marks = {digest("".join([x[key][-64:], *(y[0] for y in lines)]).encode()) for x in headers for lines in found.values()}
        if len(marks) > 1:
            sys.exit(f"No keys: the programs lay the tensors in different ways ({key}).")
        for text, lines in [*found.items()][: None if kind == "guard" else int(not marks <= FIXED)]:
            terms = {y.start() + x.end(): y[1] for y in lines for x in re.finditer(r" \+ -?\d+", y[0])}
            terms |= {y.end(1): y[1] for y in lines if not re.search(r" \+ -?\d", y[0])}
            with published.threads() as pool:
                whole, *others = pool.map(told, [0, *terms])
            if whole in others:
                sys.exit(
                    f"No keys: Lean's programs don't know {ascii([*terms.values()][others.index(whole)])} in these sizes, so a commitment wouldn't fix where it lies. "
                    "Plan in a new folder without them: kit.py plan without --lean, or run/kit.py plan with KL naming no folder. run/kit.py rooms and run/long/setup.py need them."
                )


def plan(model, out, planner, member=None, tapes={}, sealed=lambda: None, spare=False):
    """planner(name, folder) is the command that writes that program. The folder OUT/d gets what is model d's own.
    'tapes' has sizes to try first, by program. A class calls 'sealed' once it is, and its audit on samples may begin before.
    With 'spare' a listed plan leaves the audits to a kit's maker."""

    def with_samples():
        with ThreadPoolExecutor(1) as pool:
            ends = [sealed, *[audits := lambda: [within(x, once_for_all(out)) for x in batches(out)]] * (not spare)]
            planning = pool.submit(or_none, all_programs, model, out, planner, None, tapes, ends)
            if not (spare and (planning.result() or published.sampled(out))):
                spare and audits()
                sample(out, planner, planning, "ranges" in tapes)

    if model["function"] == "far":
        extra("functions.far.kit").plan(model, out, planner, tapes=tapes)
        states(model, out)
    elif model["function"] == "menu" and not (member or "--toy" in planner("proof", out)):
        return publish(model, out, with_samples)
    else:
        all_programs(model, out, planner, member, tapes)
    member or publish(model, out)


def all_programs(model, out, planner, member, tapes, sealed=()):
    def once(path, words):
        first_visit.fitted(path, path.with_name("tapes"), partial(run, words), tapes.get(path.stem))

    def own(d, source):
        (home := out / str(d)).mkdir(exist_ok=True)
        (
            shutil.copy(source, home / "setup.jsonl")
            if source
            else members.join(
                out,
                home,
                lambda name, follows, env: run(in_room(planner, model | follows, name, home), env),
            )
        )
        is_class and members.keep_words(out, home)
        source or shutil.copy(model["settings"] / "model.json", home)
        setups = common.split(home / "setup.jsonl", home)
        if name := (model.get("safeguard") or {}).get("token_bytes"):
            (home / "tapes" / name).write_bytes(tokens(model, name))
        source and once(home / "guard.jsonl", ["functions.ends.once", setups["safeguard"], home / "guard.jsonl", *moves])
        for stack, (_, link) in record.STACKS.items():
            run(["plan.link", setups[stack], home / f"{link}.jsonl", stack, "--thin", *moves])
        source or members.follow(out, home)
        source or (out / "0/twin.jsonl").exists() and run(["plan.twin", out, home.name])
        is_class or ranges.result()
        for path in out.glob("tapes/*") if source else ():
            (home / "tapes" / path.name).unlink(missing_ok=True)
            (home / "tapes" / path.name).symlink_to(f"../../tapes/{path.name}")

    moves = [f"--{key}" for key in ("moves", "plans") if model.get(key)]
    is_class = model["function"] == "menu"
    with ThreadPoolExecutor() as pool:
        if member:
            own(member, None)
        else:
            out.mkdir(
                parents=True, exist_ok=not any(out.glob("record" if "rooms" in model else "*.jsonl"))
            )  # Rooms go on where they broke off.
            batch = lambda: taped(out, partial(run, planner("proof", out)), tapes.get("proof"))
            ranges = partial(once, out / "ranges.jsonl", planner("ranges", out))
            if is_class:
                find_words(model, out, planner, 16e9 * bool(sealed))
                ranges = pool.submit(held, 30e9 * bool(sealed), ranges)
                if "rooms" in model:
                    plan_rooms(model, out, planner, None, tapes)
                else:
                    or_none(held, 44e9 * bool(sealed), batch)
                ranges.result()
                for text in out.glob("ranges.jsonl.moves.laid"):  # A call that broke off may have added the sample.
                    [x.write_text(text.read_text()) for x in out.glob("*/proof.jsonl.model.laid") if x.read_text().startswith(text.read_text())]
                members.lay(out)
            else:
                ranges = pool.submit(ranges)
                plan_rooms(model, out, planner, None, tapes) if "rooms" in model else batch()
            indexes = pool.submit(plan_indexes, out)
            own(0, out / "setup.jsonl")
            indexes.result()
    member or states(model, out)
    for link in () if member else out.glob("*/link.jsonl"):
        first_visit.pair(members.own(out, link.parent, "ranges"), link)
        first_visit.pair(link.with_name("guard.jsonl"), link.with_name("guard-link.jsonl"))
    with ThreadPoolExecutor() as pool:
        [*pool.map(lambda end: end(), sealed)]


def plan_indexes(out):
    def write(setup, program):
        if b"FAILS" in run(["plan.indexer", setup, program]):
            sys.exit(f"No keys: {program} fails its audit.")

    common.plan_indexes(out, write)


def tokens(model, name):
    if digest(file := handed(model["folder"], name) or b"") != name:
        sys.exit(f"the file {ascii(name)} beside the record is missing, or has another digest")
    return file


def shown(model, out):
    if model.get("frame") == str(out / "class"):
        model = model | {"frame": record.CLASS}
    return (
        json.dumps(
            {
                key: x
                for key, x in model.items()
                if key in record.TYPES.keys() - {"settings"} and (x is not None or key == "safeguard")
            },
            default=str,
        )
        + "\n"
    )


def publish(model, out, first=None):
    """The public record comes last, so it also shows that the plan is whole."""
    (part := out / "record.part").mkdir(parents=True, exist_ok=True)
    (part / "record.json").write_text(shown(model, out))
    for name, text in model.get("specs", {}).items():
        (part / name).write_text(text)
    for name, file in texts.beside(part, model["folder"]).items() if "specs" in model else ():
        (part / name).write_bytes(file)
    if model["function"] == "ints" and "settings" in model:
        shutil.copyfile(Path(model["settings"], "settings.json"), part / "settings.json")
    if name := (model.get("safeguard") or {}).get("token_bytes"):
        (part / name).write_bytes(tokens(model, name))
        model["function"] not in ("menu", "hybrid") or print(
            "The public record now has the tokenizer's bytes, which name the model to all (spec/LIMITS.md)."
        )
    first and first()
    for name, sizes in record.circuits(model).items() if model.get("moves") else ():
        tape = first_visit.header_of(public(out / (f"{name}.jsonl" if name in ("proof", "ranges") else f"{name}/proof.jsonl")))["tape"]
        if (due := [tape["unit"], *tape["blocks"]]) != [*map(int, sizes.split())]:
            sys.exit(f"No keys: the parameters' circuit for {name} is too small; {due} fits")
    fixed(out)
    part.rename(out / "record")
    for mark in *out.glob("*/common"), *out.glob("*.grounds"):
        mark.unlink()


def sample(out, planner, planning=None, soon=False):
    """Each sample follows the class's programs, as a member does. It reads a copy, so the job 'planning' may still seal them."""

    def one(i, name, follows, env):
        words = in_room(planner, planner.args[0] | follows, name, home := out / f"samples/{i}")
        if not (found := pickle.loads(run([*words, "--sample", str(i)], env))):
            return None  # The room doesn't serve it.
        run(["plan.blind", path := home / f"{name}.jsonl", "--class", f"{path}.words", "--tapes", str(home)])
        return (path, None), *found

    def every():
        copy.mkdir(parents=True, exist_ok=True)
        for path in (f"{name}.jsonl.{ending}" for name in names for ending in members.FOLLOWED):
            (copy / path).parent.mkdir(exist_ok=True)
            shutil.copyfile(out / path, copy / path)
        for path in ["proof.jsonl.names"] * bool(rooms):
            shutil.copyfile(out / path, copy / path)
        with ThreadPoolExecutor(1 + (n := len([*classes.samples(classes.listed(planner.args[0]["frame"]))]))) as pool:
            over = Event()
            if planning:  # Its helpers and tapes need room too, as long as samples could take it.
                planning.add_done_callback(lambda _: over.set())
                pool.submit(held, max(0, min(60e9, common.memory() - 45e9)), over.wait, now=True)
            try:
                return [*pool.map(lambda i: members.both(copy, out / f"samples/{i}", partial(one, i)), range(n))]
            finally:
                over.set()

    rooms = [f"{name}/proof" for name in record.rooms(planner.args[0])]
    names, copy = (*(rooms or ["proof"]), "ranges"), out / "samples/class"
    for name in names:
        (out / name).parent.mkdir(exist_ok=True)
        (out / f"{name}.jsonl.audit").write_text("FAILS: the audit broke off\n")
    ready = lambda: soon and all((out / f"{name}.jsonl.thin").exists() for name in names)
    found = common.early(planning, ready, partial(members.unsealed, out), every) if planning else every()
    assert members.unsealed(copy) == members.unsealed(out), "the class has changed"
    for name, own in zip(names, zip(*found)):
        models, findings, (rules, *_) = zip(*filter(None, own))
        (out / f"{name}.jsonl.audit").write_text(of_class(models, findings, rules))
    if failed := [path.name for path in of_rooms(out, "audit") if "class passed" not in path.read_text()]:
        sys.exit(f"The class fails its audit: see {failed} in {out}")


def sample_of(model, out, toy=False):
    settle()
    model = following(record.read_model(model, toy), out) | dict.fromkeys(["moves", "plans"] * masked(batches(out)[0]), True)
    sample(out, partial(record.planner, model, toy=toy))


def apart(out, lean, rows=False):
    if Path(f"{batches(out)[0]}.moves").exists() and not lean:
        sys.exit("This prover key has schedules, so it takes --lean.")
    if "texts" in first_visit.header_of(kernel.shown(batches(out)[0])) and not any(out.glob("*.moves")):
        sys.exit("This takes the schedules too.")
    settle(lean)
    for setup in sorted(out.glob("[0-9]/setup.jsonl")):
        more = ["--rows", *{json.loads(line).get("keep") for line in setup.open()} & {"words"}] if rows else []
        run(["plan.twin", out, setup.parent.name, *more])
    for name in kernel.batches(out) * bool(lean):
        print(
            "pin",
            first_visit.run(
                lean / "klo", "pin", "twin", *kernel.apart(out)["twin"], *kernel.words(out, name)[1:]
            ).split()[-1],
        )


def serves(out, linked=True):
    """How many proofs the randomness of a copy hides."""
    found = [opens(x) for batch in batches(out) for x in (batch, *batch.parent.glob("total.jsonl"))]
    (tails, *_), t = sorted(n for _, (_, *counts), _ in found for _, n in counts) or [2**40], max(t for *_, t in found)
    twins = [(tails - pad(tails)) // max(t, opens(x)[2]) - 3 for x in out.glob("[0-9]/twin.jsonl") if linked]
    return min([(tails - pad(tails) - 2) // t, *twins])


def enough(out, par):
    for key, n in re.findall(r" (proofs|linked) = (\d+)", par):
        if int(n) > (most := serves(out, key == "linked")):
            sys.exit(f"No verifier key: a copy of the commitment serves {most} proofs, and the parameters ask for {key} = {n}.")


def batches(out):
    """The batch's program, or that of each room."""
    return (
        [out / "proof.jsonl"]
        if (out / "proof.jsonl").exists()
        else sorted(out.glob("*/proof.jsonl")) or [out / "proof.jsonl"]
    )


def of_rooms(out, ending):
    """Such files of the plan and of its rooms."""
    return sorted({*out.glob(f"*.{ending}"), *(x for path in batches(out) for x in path.parent.glob(f"*.{ending}"))})


def audited(programs):
    """A client would take any of these programs, so all their errors add up."""
    print(report := together(programs))
    if "FAILS" in report:
        if not first_visit.header_of(programs[0])["toy"] or re.search("^AUDIT FAILS: (no|the programs) ", report, re.M):
            sys.exit("No verifier key: the audit fails, as the lines above say.")
        print("A toy gets its key all the same.")
    for path in (x for x in programs if "uncertified" in first_visit.header_of(x)):
        print(f"UNCERTIFIED: {path}, so clients take this key only as a toy")
    return report.splitlines()[-1]


def once_for_all(out):
    return [out / name for name in (*ONCE.values(), *LINKS, *(f"{name}.index" for name in ONCE.values()))] + [
        *filter(Path.exists, map(out.joinpath, TWINS))
    ]


def unworked(found):
    """Whole bits, so that a key's digest seldom follows the audit's code."""
    return "".join(re.findall(r"(\d+)\.\d+ without work", found))


def noted(bits):
    return f"by the audit, {bits} bits or more are left without the proofs of work\n" * bool(bits)


def short(batch):
    if (proof := size(batch)).most > proof.limit and not first_visit.header_of(batch)["toy"]:
        print(f"A batch's proof may take {proof.most:,} bytes, and listed keys keep {proof.limit:,}. A larger byte_price shortens it.")
        home = next((y.parent for x in batch.resolve().parents for y in x.glob("record*/par")), None)
        if proof.most > 2**26 or home and examples.name_of({x: (home / x).read_text() for x in texts.names(home)}) in pinned.PINS:
            sys.exit("No verifier key: these texts are listed, or that passes 64 MiB.")


def within(batch, programs, told=None):
    short(batch)
    found = audited([batch, *programs, *index_of(batch)])
    told and told.send((batch, unworked(found)))


def index_of(batch):
    """A model of a class has its class's."""
    return [next(filter(Path.exists, (at / "index.jsonl" for at in (*batch.parents[:2], batch.parent.parent.parent / batch.parent.name))))]


def by_itself(call):
    common.taken.clear()  # The caller has counted it.
    call()


def abreast(calls, large=()):
    """Each in a process of its own. An audit takes under a quarter of a planner's memory. Large calls come with what they take beyond that."""
    due, working, codes = [(x, more + common.ROOM / 4) for x, more in (*large, *((x, 0) for x in calls))], {}, []
    common.memory(), sys.stdout.flush()
    while due or working:
        for call, room in [x for x in due if common.fits(x[1]) and not common.taken.append(x[1])]:
            due.remove((call, room))
            (job := get_context("fork").Process(target=by_itself, args=[call], daemon=True)).start()
            working[job.sentinel] = job, room
        for job, room in map(working.pop, ended(working)):
            job.join(), codes.append(job.exitcode), common.taken.remove(room)
    if any(codes):
        sys.exit("No verifier key: an audit failed or broke off.")


def examined(out):
    """Names the plan's files and the tools, so that a provider's setup needn't examine them twice."""
    files = {
        path.resolve(): str(path.relative_to(out))
        for at, _, names in sorted(os.walk(out, followlinks=True))
        if not re.search(r"/tmp\w{8}(/|$)", at.removeprefix(str(out)))
        for path in sorted(map(Path(at).joinpath, names))
        if path.name != "examined" and path.exists() and not {".seal", ".fit", ".moves", ".audit"} & {*path.suffixes}
    }
    return record.digest(
        first_visit.VERIFIER,
        Path(__file__),
        published.LIST,
        *sorted(
            x for end in ("py", "txt") for x in Path(__file__).parent.glob(f"plan/**/*.{end}") if x.name != "pinned.py"
        ),
        *sorted(x.name for x in out.glob("*.moves")),
        *files.values(),
        *files,
    )


def make(out, keep, kit, *others, wait=None):
    def alike(first_one, path):
        if (
            whole
            and "FAILS" in audit(path)
            or "uncertified" in first_visit.header_of(path)
            and not header["toy"]
            or Path(f"{path}.thin").read_bytes() != Path(f"{first_one}.thin").read_bytes()
        ):
            sys.exit(f"{path} fails its audit, or shows its model")

    def taped_alike(*tape):
        agrees(*tape) or sys.exit("No verifier key: a circuit isn't its program's, or the memory ran out while it was compared")

    def compared(path):
        words = ("--words", f"{path}.words") * (public(path) != path)
        for ours, its in ((Path(f"{x}.{end}") for x in (path, public(path))) for end in ("thin", "thin.late")):
            if ours.exists() != its.exists() or ours.exists() and ours.read_bytes() != its.read_bytes():
                sys.exit(f"No verifier key: {ours} isn't its class's")
        print(f"{path}:", blind.compare(public(path), "--tapes", out / "0/tapes", *words))

    def classed(path):
        print(f"{path}:", blind.compare_class(path, f"{path}.words", "--tapes", out / "0/tapes", public=path in [*rooms, *programs]))

    toys_only(out)
    rooms, programs = batches(out), [out / name for name in (*ONCE.values(), *LINKS)]
    at = lambda path: path.relative_to(out) if path in rooms else path.name  # in a member's folder
    owned = [
        partial(run, ["plan.long.own", Path(at, name).with_suffix("")])
        for at, _, names in os.walk(out, followlinks=True)
        for name in names
        if Path(name).suffix == ".own"
    ]
    header = first_visit.header_of(rooms[0])
    if any(first_visit.header_of(x)["toy"] != header["toy"] for x in rooms):
        sys.exit("No verifier key: only some keys are toys")
    if Path(f"{rooms[0]}.model.laid").exists() and not (header["toy"] or (out / "record").is_dir()):
        sys.exit(f"No verifier key: {out} isn't finished")  # fixed() comes ahead of the record.
    wait or required(out)  # Setup has looked.
    for path in (*rooms, *once_for_all(out), *out.glob("total.jsonl"), *out.glob("*/total.jsonl")):
        if path.suffix == ".jsonl" and path.exists() and not Path(f"{path}.thin").exists():
            sys.exit(f"No verifier key: {path} has no verifier program")
    files = texts.filed(out)  # It can end the call, and so comes ahead of the long steps.
    header["toy"] or enough(out, files.get("par", ""))
    if "chain" in header["config"]:
        abreast(owned)
        return extra("functions.far.kit").make(out, keep, kit, rooms, programs, others, wait)
    for path in (
        first_visit.VERIFIER,
        *rooms,
        *programs,
        *(keep / f"{name}.seal" for name in common.indexes(out).values() if not wait),
    ):
        path.exists() or sys.exit(f"No verifier key: {path} is missing")
    if kit.exists():
        sys.exit(f"No verifier key: {kit} must be new")
    programs = once_for_all(out)
    seen = wait and examined(out)
    earlier, _, counts = (seen and handed(out, "examined") or b"").decode("latin1").partition(" ")
    due = not (seen and earlier == seen)
    lone = rooms[0].parent == out
    known = header["name"] != "ints" and (lone or any(out.glob("*.class"))) and published.listed(out)
    listed, spared = wait and known, wait and any(out.glob("*.class")) and published.sampled(out)
    whole = due and not listed  # Of a listed plan a provider examines only its model's own programs.
    for home in out.glob("[1-9]") if listed else ():
        owned += (partial(within, home / at(room), [home / path.name for path in programs]) for room in rooms)
    if (
        header["name"] == "ints"
        and (fitted := re.match(r"ints, settings (\w+)", header["form"]))
        and not (header["toy"] or wait or fitted[1] in pinned.SETTINGS)
    ):  # A provider, who waits, wrote them itself.
        if not (
            Path(f"{rooms[0]}.moves").exists()
            and (BUILT / "klt").exists()
            and all(passed(out, name) for name in kernel.batches(out))
        ):
            run(["functions.ints.outcomes", out / "record/settings.json", rooms[-1]])
    heard, told = Pipe(False)
    calls = [partial(within, path, programs, told) for path in rooms * whole] + owned * due  # A verdict rests on one room.
    programs = [x for x in programs if x.suffix != ".index"]
    calls += (partial(alike, x, other) for x in (rooms + programs) * due for other in out.glob(f"[1-9]/{at(x)}"))
    tapes = [
        (program, program.parent / f"{d}/tape", d)
        for program in rooms
        for d in range(len(first_visit.header_of(program).get("tape", {}).get("files", ())))
    ]
    tapes += [
        (out / name, out / "0/tapes" / folder, d)
        for name in ONCE.values()
        for d, folder in enumerate(first_visit.header_of(out / name)["tape"]["folders"])
    ]
    calls += (partial(compared, x) for x in ([x for x in rooms if Path(f"{x}.thin").exists()] + programs) * whole)
    calls += (
        partial(classed, x.with_suffix("")) for x in of_rooms(out, "class") * whole + [*out.glob("[1-9]/*.class"), *out.glob("[1-9]/*/*.class")] * due
    )
    large = [(partial(taped_alike, *x), 48 * (x[1] / "addresses").stat().st_size) for x in tapes * whole]
    abreast(calls, large + [(partial(vouched, out), common.ROOM / 2)] * (not (header["toy"] or wait or known)))
    if whole:
        counts = ",".join(bits for _, bits in sorted(heard.recv() for _ in rooms))
    if wait:  # for seals that are still being made
        (out / "examined").write_text(f"{seen} {counts}")
        wait()
        header["toy"] or known or vouched(out)
    sampled = spared or all(path.with_suffix(".audit").exists() for path in of_rooms(out, "class"))
    if any("class passed" not in path.read_text() for path in of_rooms(out, "audit")) or not (
        sampled or first_visit.header_of(rooms[0])["toy"]
    ):
        sys.exit("No verifier key: the class fails its audit, or has none (kit.py sample)")
    seals(out, keep)
    for room, bits in zip(rooms, (listed[5] if listed else counts).split(","), strict=True):
        pack(out, room, programs, kit / room.parent.relative_to(out), others, sampled, bits)
    if listed and lone and record.folder_sum(kit) != known[2]:
        sys.exit(f"No verifier key: run/plans.sums has {known[2]} for these programs")


def committed(out, path, folder, prover):
    setup, _, weights = common.index_files(out, path)
    return first_visit.committed(setup, weights, folder, prover)


def seals(out, keep):
    def checked(name, batch):
        with TemporaryDirectory(dir=out / "0") as work:
            Path(work, "seal").write_bytes(seal := handed(keep, f"{name}.seal", 2**20) or sys.exit(f"No verifier key: {keep} lacks {name}.seal"))
            _, check, weights = common.index_files(out, batch)
            first_visit.checked(check, weights / "tapes", f"{work}/seal")
            if "PROVER" in os.environ and seal != committed(out, batch, Path(work), os.environ["PROVER"]):
                sys.exit(f"No verifier key: {name}.seal isn't that of the own index")
        return seal

    found = {}
    for batch, name in common.indexes(out).items():
        seal, own = found.get(name) or found.setdefault(name, checked(name, batch)), Path(f"{batch}.seal")
        if own.is_symlink() or not own.is_file() or own.read_bytes() != seal:  # A listed key may be a stranger's.
            own.unlink(missing_ok=True)
            own.write_bytes(seal)


def indexed(out, keys, prover):
    for batch, name in common.indexes(out).items():
        if not (seal := keys / f"{name}.seal").exists():
            keys.mkdir(parents=True, exist_ok=True)
            if os.path.lexists(folder := keys / name) and not marked(keys.resolve()):
                sys.exit(f"{folder} is there already, in a folder that wasn't begun here.")
            set_aside(keys, folder).mkdir()
            (part := folder / "part").write_bytes(committed(out, batch, folder, prover))
            part.rename(seal)


def on_cards(out):
    return "PROVER" in os.environ or not first_visit.header_of(batches(out)[0])["toy"]


def index(out, keys, *others):
    toy = first_visit.header_of(batches(out)[0])["toy"]
    prover = os.environ.pop("PROVER", None) or first_visit.ROOT / ("cpu/prove" if toy else "build/prove")
    required(out)
    indexed(out, keys, prover)
    make(out, keys, keys / "kit", *others)


def pack(out, batch, programs, kit, others, sampled, bits):
    kit.mkdir(parents=True)
    note = noted(bits) + "the class was audited on few of its kinds\n" * (not sampled)
    note and (kit / "note").write_text(note)
    for path in filter(
        Path.exists,
        (Path(f"{path}.{ending}") for path in (batch, *programs) for ending in ("thin", "thin.late", "bound", *["seal"] * (path != batch))),
    ):
        shutil.copy(path, kit / path.name.replace(".jsonl", ""))
    finish(out, kit, batch, others)


def finish(out, kit, batch, others):
    shutil.copy(f"{batch}.seal", kit / "proof.seal")
    for path in batch.parent.glob("total.jsonl"):
        shutil.copy(f"{path.resolve()}.seal", kit / "total.seal")
    if files := texts.filed(out):
        shutil.copy(f"{batch}.spec", kit / "spec")
    else:
        with open(kit / "note", "a") as note:
            note.write("this prover key has no spec\n")
    for name, other in zip(joined.judges(files), others, strict=True):
        [shutil.copy(path, kit / f"judge-{name}.{path.name}") for path in other.iterdir()]
    for name, text in files.items():
        (kit / name).write_text(text)
    facts.write(kit, max(size(path).most for path in (batch, *batch.parent.glob("total.jsonl"))), batches(out))
    if sum(path.stat().st_size for path in kit.iterdir()) < 250e6:  # check.py unpacks little more
        with tarfile.open(f"{kit}.txz", "x:xz", preset=9 | lzma.PRESET_EXTREME) as packed:
            for path in sorted(kit.iterdir()):
                packed.add(
                    path,
                    path.name,
                    filter=lambda x: x.replace(mtime=0, mode=0o644, uid=0, gid=0, uname="", gname="", deep=False),
                )
    print("kit", record.folder_sum(kit))


if __name__ == "__main__":
    os.umask(0o77)
    toy, words = "--toy" in sys.argv, [word for word in sys.argv[1:] if word not in ("--toy", "--wait", "--rows", "--unkept")]
    lean = Path(words.pop(words.index("--lean") + 1)).resolve() if "--lean" in words[:-1] else None
    words, written = [word for word in words if word != "--lean"], dict(make=(1, 3), index=(1, 2), twin=(1,), seals=(1,))
    [sheltered(word) for i, word in enumerate(words) if i in written.get(words[0], (2,))]
    match words[:1] + [Path(word).resolve() for word in words[1:]]:
        case "plan" | "join", model, out, *member:
            fence(fresh(out, itself=not member))
            planned(
                record.read_model(model, toy), out, toy, lean, *(x.name for x in member), samples=True
            ) and published.tell(out)
        case "room", model, out, name:
            fence(fresh(out))
            planned(record.read_model(model, toy), out, toy, lean, room=name.name)
        case "again", model, out if lean:
            fence(out)
            settle(lean)
            extra("functions.far.kit").plan(
                record.read_model(model, toy) | {"moves": True, "plans": True}, out, None, True
            )
        case "sample", model, out:
            fence(out)
            sample_of(model, out, toy)
        case "twin", out:
            fence(out)
            apart(out, lean, "--rows" in sys.argv)
        case "seals", out, keep:
            "PROVER" in os.environ or fence(out)
            seals(out, keep)
        case "index", out, keys, *others:
            on_cards(out) or fence(out, fresh(keys, itself=True), made())
            if published.strangers(out):
                sys.exit("run/kit.py index takes a listed prover key from others.")
            settle()
            index(out, fresh(keys, itself=True), *others)
            (keys / "kit/facts").exists() and "--unkept" not in sys.argv and made(keys / "kit", *others)
        case "make", out, keep, kit, *others:
            "PROVER" in os.environ or fence(out, kit.parent, made())
            if "--wait" not in sys.argv and published.strangers(out):  # Setup has looked.
                sys.exit("run/kit.py make takes a listed prover key from others.")
            settle()
            make(out, keep, kit, *others, wait="--wait" in sys.argv and (lambda: sys.stdin.read() and sys.exit()))
            (kit / "facts").exists() and made(kit, *others)
        case _:
            usage(__doc__)
