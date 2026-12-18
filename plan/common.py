# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The programs of a plan that go together: its rooms, its three setups and its indexes (spec/PROTOCOL.md, section 13).

Rooms share the weights and the safeguard, with their setups, one-time proofs, links and IDs. Each has an index of its own.
They have numbers from 0, those with a tape first. OUT/NAME gets a room's programs, and OUT/0 the folders "tape0", "tape1", ... and "tapes" that go beside the weights.
Steps run side by side as far as cores and free memory go. The variable PLANNERS gives them 36 GB times its number instead.
"""

import json
import os
import re
import shutil
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import cache, partial
from pathlib import Path
from threading import Condition, Lock, Semaphore
from time import sleep, time

from plan import first_visit, master, thin
from plan.moves import kernel
from plan.program import for_fetching
from plan.progress import cores, free_memory
from plan.taped import ROOMY, all_compiled, fitting, with_tapes

ROOM, UNTAPED = 36e9, 2  # bytes of memory for one planner; a total program is long, like one with the largest tapes, and counts as so many
taken, turn = [], Condition()  # the bytes of each step at work
NAMES = r"^taped as \w+; (indexed as \w+; )?"


def header_of(path):
    with open(path) as file:
        return json.loads(next(file))


@cache
def memory():
    """What was free when this program first asked."""
    return ROOM * int(os.environ.get("PLANNERS", 0)) or free_memory()


def at_once(room=ROOM):
    """How many planners fit the memory, if each takes so many bytes."""
    return max(1, int(memory() / room))


def fits(room):
    return not taken or len(taken) <= cores() and sum(taken) + room <= memory()


def held(room, work, *words, now=False, line=None):
    """Does the work once so many bytes and a core are free, or nothing else is at work. In a line the largest goes first."""
    with turn:
        (line := [] if line is None else line).append(room)
        memory(), now or turn.wait_for(lambda: fits(room) and room == max(line))
        line.remove(room), taken.append(room), turn.notify_all()
    try:
        return work(*words)
    finally:
        with turn:
            taken.remove(room), turn.notify_all()


def early(first, ready, grounds, then):
    """then() begins once ready() holds, while the job 'first' still runs. It counts only if grounds() are the same at the end, and else runs again."""
    while not (ready() or first.done()):
        sleep(1)
    first.done() and first.result()
    seen, failed = grounds(), None
    try:
        result = then()
    except (Exception, SystemExit) as why:
        failed = why
    first.result()
    if grounds() != seen:
        return then()
    if failed:
        raise failed
    return result


def change(path, new):
    header, lines = Path(path).read_text().split("\n", 1)
    thin.rewrite(path, thin.text(json.loads(header) | new) + "\n" + lines)


def plan(out, rooms, write, only=None, grounds=""):
    """rooms has by name a tape's sizes, None to find them, or "" for a program without a tape. write(name, environment) plans a room. Returns the sizes.
    With 'only', it plans that room and stops. A later run on the same grounds takes the room's folder unseen, so it must come from a machine of your own.
    """

    def planned(name):
        common, sizes = {"room": sorted(rooms, key=lambda x: x not in taped).index(name)}, rooms[name]
        before = json.loads(done.read_text()) if (done := out / name / "common").exists() else [0]
        if before[:-1] == [common, grounds, sizes]:
            print(f"room {name} was planned before", flush=True)
            return before[-1]
        print(f"room {name} begins", flush=True)
        began, program = time(), out / name / "proof.jsonl"
        done.unlink(missing_ok=True)
        (out / name).mkdir(parents=True, exist_ok=True)
        env = os.environ | {"TAPE": "", "COMMON": json.dumps(common)}
        env["SHARE"] = str(memory() * places(name) / min(at_once(), sum(map(places, [only] if only else rooms))))
        name in taped or write(name, env)
        while name in taped:
            with_tapes(program, partial(write, name), env | {"TAPE": sizes or ROOMY})
            records, fits = all_compiled(program, [out / name / "0/tape"])
            if sizes and all(fits):
                break
            if sizes == (sizes := fitting(records, header_of(program))):
                sys.exit(f"the sizes of {name}'s tape don't settle")
        done.write_text(json.dumps([common, grounds, rooms[name], sizes]))
        print(f"room {name} took {(time() - began) / 60:.0f} min", flush=True)
        return sizes

    taped = [name for name in rooms if rooms[name] != ""]
    places = lambda name: 1 if name in taped and not (name.endswith("-total") or (rooms[name] or "").startswith("17 ")) else min(UNTAPED, at_once())
    if only:
        return rooms | {only: planned(only)}
    free, door = Semaphore(most := at_once()), Lock()

    def in_turn(name):
        with door:
            held = [free.acquire() for _ in range(places(name))]
        try:
            return planned(name)
        except SystemExit:
            print(f"room {name} broke off, and the end says why", flush=True)
            raise
        finally:
            free.release(len(held))

    with ThreadPoolExecutor(most) as pool:
        first = sorted([*rooms][::-1], key=taped.__contains__)  # The last take longest.
        sizes = rooms | dict(zip(first, pool.map(in_turn, first)))
    print("all rooms are planned; their common programs follow", flush=True)
    seal(out, [*rooms], taped)
    return sizes


def seal(out, rooms, taped):
    def one(name):
        program, folder, setup = (out / name / x for x in ("proof.jsonl", "0/tape", "setup.jsonl"))
        if name in taped:
            return thin.seal(program, [folder], [setup])
        seal_whole(program, setup)

    def shared(name):
        return [
            (header | {"config": 0}, lines)
            for header, lines in (part(out / name / "setup.jsonl", stack) for stack in ("weights", "safeguard"))
        ]

    with ThreadPoolExecutor(len(rooms)) as pool:
        [*pool.map(lambda name: held(needs(out / name / "proof.jsonl"), one, name), rooms)]
    if other := [name for name in rooms if shared(name) != shared(rooms[0])]:
        sys.exit(f"{other[0]} and {rooms[0]} commit other rows, or under other frames")
    shutil.copy(out / rooms[0] / "setup.jsonl", out)
    (out / "0/tapes").mkdir(parents=True, exist_ok=True)
    for room, name in enumerate(taped):
        file = header_of(out / name / "proof.jsonl")["tape"]["files"][0]
        for link, to in (f"tape{room}", f"../{name}/0/tape"), (f"tapes/{file}", f"../../{name}/0/tape/addresses"):
            (out / "0" / link).unlink(missing_ok=True)
            (out / "0" / link).symlink_to(to)


def needs(path):
    """The bytes that Lean's digests of a schedule take."""
    sizes = (sum(x.stat().st_size for x in path.parent.glob(at)) for at in (f"{path.name}.moves", "0/tape/addresses"))
    return max(12 * next(sizes), 20 * next(sizes))


def seal_whole(path, setup):
    """For a program without a tape, whose plan is its own digest, and the prover's own file."""
    said = partial(kernel.digest, role="batch", moves=f"{path}.moves", tapes={})
    indexed = Path(f"{path}.moves.index").exists() and said("index")
    frame = "taped as none; " + f"indexed as {indexed}; " * bool(indexed) + re.sub(NAMES, "", header_of(path)["index"])
    change(path, {"index": frame}), change(setup, {"index": frame})
    if (texts := Path(f"{path}.moves.texts")).exists():  # Without klt, its plan stays.
        thin.keyed(f"{path}.moves", header_of(path))
        if bound := said("bound"):
            change(path, {"texts": bound})
            change(path, {"plan": thin.digest(thin.bare(path)) + bound})
        thin.texts(path, {"plan": texts.read_text().split("\n")[1]} | header_of(path))
        return thin.own_follows(path)
    if (own := Path(f"{path}.own")).exists():
        change(own, {"index": frame, "plan": thin.digest(path.read_bytes())})


def part(setup, stack):
    """One stack's lines of a setup, with its buffers numbered anew. So they don't depend on the other stacks."""
    header, *lines = map(json.loads, open(setup))
    kept, waiting, names = [], [], {}
    for line in (x for x in lines if x["op"] not in ("buf", "const")):
        waiting.append(line)
        if line["op"] == "save":
            kept, waiting = kept + waiting * (line["stack"] == stack), []
    declared = {x["name"]: x for x in lines if x["op"] == "buf"}
    renamed = lambda x: re.sub(
        r'"([^"]+\.)\d+"',
        lambda y: names.setdefault(y[0], f'"{y[1]}{len(names)}"') if y[0][1:-1] in declared else y[0],
        thin.text(x),
    )
    body = [*map(renamed, kept)]
    consts = [renamed(x) for x in lines if x["op"] == "const" and thin.text(x["out"]) in names]
    others = {key for keys in master.OWN.values() for key in keys} - {*master.OWN[stack]}
    header = {key: x for key, x in header.items() if key not in others}
    header |= {"name": f"{stack}/setup"} if stack != "weights" else {}
    header["config"] = {"weights": header["config"], "safeguard": for_fetching(header["config"])}.get(stack, {})
    return header, "".join(f"{x}\n" for x in (*(renamed(declared[y[1:-1]]) for y in [*names]), *consts, *body))


def write_part(setup, stack, path):
    header, lines = part(setup, stack)
    path.unlink(missing_ok=True)
    path.write_text(thin.text(header) + "\n" + lines)
    return path


def split(setup, home):
    """Writes the setups of both secret stacks, for masters and copies. Returns the copies' by stack."""
    whole = shutil.copy(setup, home / "setup.part")
    found = {
        stack: write_part(whole, stack, home / f"{name}setup.jsonl")
        for stack, name in (("weights", ""), ("safeguard", "guard."))
    }
    whole.unlink()
    for path in found.values():
        master.write(path, path.with_name(path.name.replace("setup", "master")))
    return found


def of_batches(out):
    """By batch program, the name of its index. Equal frames have one."""
    names, found = {}, {}
    for at in kernel.batches(out):
        path = out / at / "proof.jsonl"
        found[path] = names.setdefault(header_of(thin.public(path))["index"], f"{at}.index".lstrip(".").replace("/", "."))
    return found


def indexes(out):
    """The same for all programs that read or bind one."""
    own = sorted(x.with_suffix("") for at in ("", "0/") for x in out.glob(f"{at}*.jsonl.index"))
    links = {"ranges": out / "0/link.jsonl", "guard": out / "0/guard-link.jsonl"}
    found = of_batches(out) | {x: f"{x.stem}.index" for x in own}
    return found | {links[x.stem]: found[x] for x in own if x.stem in links}


def index_files(out, path):
    """The setup of the program's index, the check of its seal, and the folder that holds the tapes."""
    if (own := Path(f"{path}.index")).exists():
        return Path(f"{own}.setup"), own, out / "0"
    return path.with_name("index.setup.jsonl"), path.with_name("index.jsonl"), out / "0"


def plan_indexes(out, write):
    """write(setup, program) plans the check of an index's seal."""
    first = {}
    for path, name in of_batches(out).items():
        first.setdefault(name, path.parent)
    with ThreadPoolExecutor(len(first)) as pool:
        [
            *pool.map(
                lambda home: held(
                    ROOM / 8,
                    write,
                    write_part(home / "setup.jsonl", "index", home / "index.setup.jsonl"),
                    home / "index.jsonl",
                ),
                first.values(),
            )
        ]
    for home, other in ((path.parent, first[name]) for path, name in of_batches(out).items()):
        for file in other.glob("index.*") if home != other else ():
            (home / file.name).unlink(missing_ok=True)
            (home / file.name).symlink_to(os.path.relpath(file, home))
