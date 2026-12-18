# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Length keys: a site with a key for each length. A request goes to the least that holds its prompt, its limit and the safeguard's question.

examples/long-bf16.par has those that are planned here. A table has others, without a spec. Each has a record (record.py), and perhaps sizes of the circuit to try first ("tape", or with schedules "lean"). A table of toys alone may have "set", further settings of the planner by program, and "words".
All keys of a site share both commitments. PK/NAME has one's batch programs, and SITE/public/rooms the names. A site without them has one key, which has no name.
VK has the files of all, each with NAME. ahead. client/src/road books as this file does.
"""

import json
import lzma
import os
import re
import shlex
import shutil
import sys
import tarfile
from argparse import Namespace
from concurrent.futures import ThreadPoolExecutor
from contextlib import suppress
from functools import cached_property, partial
from pathlib import Path
from tempfile import TemporaryDirectory

import record
from batches import Batches
from check import VERIFIER, parts, unpack
from functions.versions import VERSIONS
from own import set_aside, No, handed, loads
from run import cache

TABLE, LONG, TAPE = "rooms.json", "long-bf16", r"\d+( \d+){4}|None"
LIMIT, LARGEST = 1024, 2**30  # a reply's tokens if the client names none; bytes of a proof or kit
ASLEEP = "2.6"  # GB that vLLM keeps on a card
STAYS = 3e9  # bytes of a card that vLLM leaves a sleeping prover
USUAL = "--check --defer --pin --padding skip --searchers 8"


SEATS = "length", "booked"
TIES = Path(__file__).parents[1] / "client/src/road/ties.txt"  # the usual seats, and how far rooms score alike


def rules(kit):
    """The versions of score and function."""
    frame = "".join(json.loads(next(x.open()))["form"] for x in kit.glob("ranges.[tj]*"))
    return f"score {'+'.join(sorted({str(x.get('score')) for x in own_facts(kit)}))} " + frame.rpartition(", rules ")[2].split(",")[0]


def own_facts(kit):
    return [x for path in kit.glob("*facts") if "judge-" not in path.name and "rooms" not in (x := json.loads(path.read_text()))]


def edge(kit, name, usual):
    """The key's number in a list of the road, which names the listed models by start token and digests, and toys by their rules."""
    (_, score, own), facts = rules(kit).split(" ", 2), own_facts(kit)
    if all(json.loads(next(x.open()))["toy"] is True for x in kit.glob("ranges.[tj]*")):
        own = "toy " + (own if any("far" in x for x in facts) else own.split(" far ")[0])
    else:
        own = "+".join(sorted({" ".join([json.dumps(x["start"]), *(x.get("blocks", {}).get(y, "") for y in ("model", "prove"))]) for x in facts})).strip()
    lines = (x.split(" # ")[0].split(" ", 1) for x in TIES.with_name(name).read_text().splitlines())
    return next((int(n) for n, x in lines if x == f"score {score} {own}"), usual * (score == str(VERSIONS["score"])))


def variant(kit):
    """Which of its commitment's functions a key proves."""
    return any(x.get("far") is not None for x in own_facts(kit)), b"".join(sorted({x.read_bytes() for x in kit.glob("*prove")}))


def by_length(kit):
    return json.loads((kit / "facts").read_text()).get("seats", TIES.read_text().split()[0]) == SEATS[0]


class Room:
    """A provider's."""

    pins = 72e9  # bytes of the host that a sleeping vLLM pins for each card

    def __init__(self, name, site, program="proof"):
        self.name, self.site, self.program, self.private, self.ahead = (
            name,
            site,
            program,
            site / "private",
            f"{name}." * bool(name),
        )
        self.first = self.private / f"{self.ahead}first"

    def verifier(self, program):
        return verifier(self.private / "kit", program, self.ahead)

    @property
    def path(self):
        own, path = (self.private / "programs" / at / self.name / f"{self.program}.jsonl" for at in ("own", ""))
        return own if own.exists() else path

    @cached_property
    def shape(self):
        return Batches(self.verifier("proof")[1])

    @property
    def most(self):
        return min([most(self.shape), *(x.most - x.judge for x in map(Batches, self.private.glob("kit/judge-*.proof.thin")))])

    @cached_property
    def long(self):
        """A request takes all cards."""
        row = json.loads((self.private / "site.json").read_text()).get("rooms", {}).get(self.name, {}).get("record", {})
        return row.get("function") == "far" or any(map(row.get, ("spread", "chain"))) or self.chunked

    @cached_property
    def chunked(self):
        """A class's request takes several slots."""
        return record.chunked(json.loads((self.private / "site.json").read_text()).get("rooms", {}).get(self.name, {}).get("record", {}))

    @cached_property
    def fits(self):
        return [
            json.loads(path.read_text()) for end in ("", ".slow") if (path := Path(f"{self.path}.fit{end}")).exists()
        ]

    @cached_property
    def beside(self):
        """Whether its prover was fitted beside a sleeping vLLM, and the host can pin for both. It's asked before either starts."""
        return not self.long and all(
            x["beside"] >= float(ASLEEP) * 1e9 - 1
            and not (x["heap"] and self.name)  # It takes huge pages.
            and (
                x["weights"] <= 1e11
                or x["pinned"] + x["own"] + x["weights"] + self.pins * x["cards"] + (150 << 30) <= cache.memory()[1]
            )
            for x in self.fits[:1]
        )

    @property
    def stays(self):
        """Whether its prover may sleep while vLLM writes."""
        return (
            self.beside
            and self.most <= LIMIT
            and all(x["asleep"] <= STAYS and not {"rest", "park"} & {*x["words"]} for x in self.fits[:1])
        )

    def laid(self, batch):
        """What the prover reads: with a classifier, each text again behind its prompt."""
        return (
            self.shape.take(
                batch, memoryview((self.private / "weights/safeguard/prompt").read_bytes()).cast("I").tolist()
            )[0]
            if self.shape.ahead
            else batch
        )

    def read(self, texts):
        """The site's own texts, as its program takes them."""
        return [self.shape.judged(r, self.shape.start) for r in texts] if self.shape.judge else texts

    @cached_property
    def words(self):
        """The prover's. The total program proves one batch a start, and needs more memory and patience."""
        words = shlex.split(json.loads((self.private / "site.json").read_text()).get("prover", USUAL))
        words += path.read_text().split() if (path := self.private / f"{self.ahead}words").exists() else []
        if self.program == "proof" or Path(f"{self.path}.fit").exists():
            return words
        return [
            x for before, x in zip(["", *words], words) if x not in ("--pin", "--defer") and "--room" not in (before, x)
        ] + ["--patience", "30", *["--queries", "host"] * (self.most > 2**14)]

    @cached_property
    def total(self):
        """The same room under the program that refuses no row, if it has one."""
        if self.program == "proof" and (self.private / f"kit/{self.ahead}total.thin").exists():
            return Room(self.name, self.site, "total")


def verifier(kit, program, ahead=""):
    for path in filter(Path.exists, (kit / f"{ahead}{program}.thin", kit / f"{program}.thin")):
        return VERIFIER, path
    raise No(f"the verifier key lacks {program}")


def most(shape):
    """Tokens of prompt and reply."""
    rows = shape.rows // shape.spans * shape.longest
    if rows == 8192 and shape.extra:  # Maverick's next rule begins at row 8,191, also where a key doesn't shut it.
        return min(shape.most, rows - 1 - shape.extra - shape.ahead)
    return shape.most if shape.extra else rows - 1


def planned(plan):
    return thin if (thin := plan / "proof.jsonl.thin").exists() else plan / "proof.jsonl"


def names(public):
    return (handed(public, "rooms", 2**10) or b"").decode().split()


def kit_sum(kit):
    facts = loads(handed(kit, "facts", 2**20) or "{}")
    names = facts.get("rooms", {}) if type(facts) is dict else {}
    if type(names) is not dict or len(names) > 16 or not all(map(re.compile(r"[\w-]+").fullmatch, names)):
        raise No("the verifier key's facts are malformed")
    return record.folder_sum(kit)


def for_makers(public):
    """What run/kit.py plans the rooms from."""
    record = filter(
        re.compile(r"\w[\w.-]*").fullmatch, os.listdir(public / "record")[:256] if (public / "record").is_dir() else []
    )
    return {
        name: x
        for name in ("rooms", "seats", "settings.json", *(f"record/{x}" for x in record))
        if (x := handed(public, name)) is not None
    }


def of_site(site):
    return [Room(name, site) for name in json.loads((site / "private/kit/facts").read_text()).get("rooms", [""])]


def of_home(home):
    facts = json.loads((home / "kit/facts").read_text())
    return [Namespace(name=name, most=n) for name, n in facts.get("rooms", {}).items()]


def book(rooms, prompt, limit):
    """The least room that holds prompt and limit, or else the largest, which cuts the limit. The reply is never read for this."""
    side = [room for room in rooms if len(prompt) < room.most]
    return next((room for room in side if len(prompt) + limit <= room.most), side[-1] if side else None)


def usual(rooms, prompt, edge):
    """The limit of a request that names none. The rule has bars for rooms up to the edge."""
    if not rooms:
        return 2**20
    if rooms[0].most <= LIMIT and 2 * len(prompt) <= rooms[0].most:
        return rooms[0].most - len(prompt)
    rest = max((room.most for room in rooms if room.most <= edge + 1), default=0) - len(prompt)
    return min(rest, LIMIT) if rest > 63 * (len(prompt) > LIMIT) else LIMIT  # Shorter replies tell nothing there.


def floor(most):
    """Behind one door, prompts of no more tokens stay with the site that takes MOST, whatever their limit."""
    return most - min(LIMIT, most // 2)


def counts(rooms, wanted):
    """Batches a turn for each room. WANTED is "N" or "ROOM=N,ROOM=N"."""
    if wanted.isdigit() and int(wanted):
        return dict.fromkeys(rooms, int(wanted))
    named = dict(re.findall(r"([\w-]+)=(\d+)", wanted))
    if not named or named.keys() - {room.name for room in rooms}:
        sys.exit(f"--batches takes a number of 1 or more, or ROOM=N for any of {[room.name for room in rooms]}")
    return {room: int(named.get(room.name, 0)) for room in rooms}


def seal(kit, names, seats=None):
    """Adds the facts that name the rooms of a kit, the shortest first. Returns its pin."""
    shapes = sorted(((name, Batches(verifier(kit, f"{name}.proof")[1])) for name in names), key=lambda x: x[1].most)
    if len({x.most for _, x in shapes}) < len(shapes):
        raise No("two length keys have one length")
    for name, _ in shapes:  # Only the largest room cuts a text into pieces.
        (path := kit / f"{name}.facts").write_text(
            json.dumps(json.loads(path.read_text()) | {"widest": shapes[-1][1].most}, sort_keys=True) + "\n"
        )
    facts = {"program": record.folder_sum(kit), "rooms": {name: most(x) for name, x in shapes}}
    facts |= {"seats": seats} if seats in SEATS else {}
    facts |= {"class": True} if vars(shapes[0][1])["class"] else {}
    (kit / "facts").write_text(json.dumps(facts) + "\n")
    return record.folder_sum(kit)


def join(made, out, seats=None):
    """One kit from what kits() made. One-time programs and links that are the same in all rooms come once."""
    files = lambda kit, program: {path.name: path.read_bytes() for path in kit.iterdir() if path.name.split(".")[0] == program}
    if not (kits := sorted(made.glob("*/"))):
        shutil.copytree(made, out, dirs_exist_ok=True)
    further = {path.name.split(".")[0] for kit in kits[:1] for path in kit.glob("*-*.*")}
    once = *record.STACKS.values(), *((*x, f"{x[1]}-link") for x in record.APART.values()), further, ("model", "prove", "constraints", "par")
    shared = {
        program
        for some in once
        for program in some
        if all(files(kits[0], program) == files(kit, program) for kit in kits)
    }
    for kit in kits:
        for path in kit.iterdir():
            shutil.copyfile(path, out / (f"{kit.name}." * (path.name.split(".")[0] not in shared) + path.name))
    return seal(out, [kit.name for kit in kits], seats)


def fetch_kit(public, out):
    """Large kits come as folders, whose files may be packed."""
    if packed := handed(public, "kit.txz"):
        return unpack(packed, out)
    room = 2 * LARGEST
    for name in filter(re.compile(r"\w[\w.-]*").fullmatch, os.listdir(public / "kit")[:1024]):
        with open(out / name.removesuffix(".xz"), "xb") as file:
            for part in parts(handed(public, f"kit/{name}", LARGEST), name.endswith(".xz")):
                if (room := room - file.write(part)) < 0:
                    raise No("the verifier key has over 2 GiB")


def pack(path, out):
    with open(path, "rb") as file, lzma.open(f"{out}.xz", "w", preset=1) as packed:
        shutil.copyfileobj(file, packed)


def show_kit(kit, public):
    """Another kit of an earlier setup moves aside, in either form."""
    with TemporaryDirectory(dir=kit.parent) as shown, suppress(No, OSError):
        fetch_kit(public, Path(shown))
        if record.folder_sum(Path(shown)) == record.folder_sum(kit):
            return
    old = set_aside(public.with_name("private"), public / "kit.txz", public / "kit")
    if sum(path.stat().st_size for path in kit.iterdir()) > 2**26:
        old.mkdir()
        return [*ThreadPoolExecutor().map(lambda path: pack(path, old / path.name), kit.iterdir())]
    with tarfile.open(public / "kit.txz", "w:xz") as packed:
        for path in sorted(kit.iterdir()):
            packed.add(
                path,
                path.name,
                filter=lambda x: x.replace(mtime=0, mode=0o644, uid=0, gid=0, uname="", gname="", deep=False),
            )


def rows_of(model):
    """Of a record in long bf16."""
    rest = {key: x for key, x in model.items() if key in record.TYPES.keys() - {"rooms", "settings"} and x}
    return {name: {"record": rest | {"length": n}} for name, n in model["rooms"]}


def offered():
    from run import examples
    from statement.derive import derive

    return rows_of(derive(*examples.listed(LONG))) if LONG in examples.plans() else {}


def specs(wanted, table=None):
    """The texts for these keys."""
    from run import examples
    from statement import specified

    return not table and specified.texts((own := examples.listed(LONG))[0], examples.some(own[1], wanted))


def listed(wanted, table=None):
    table = loads(table.read_text()) if table else offered()
    if (
        strange := [name for name in wanted if name not in table]
        or len({table[name]["record"]["function"] for name in wanted}) != 1
        and wanted
    ):
        sys.exit(f"{strange}: the length keys must be among {[*table]}, and of one function")
    return {
        name: row for name, row in table.items() if name in wanted
    }  # In the table's order, which numbers the rooms.


def recorded(plan):
    """The rows of a plan of kit.py whose record has rooms in integers, the exact function or a class."""
    model = loads(handed(plan, "record/record.json") or "{}")
    if model.get("function") not in ("ints", *record.FLOATS, "menu"):
        return {}
    toy = {"toy": True} if json.loads(next(open(plan / "0/setup.jsonl")))["toy"] else {}
    return {
        name: {"record": {key: x for key, x in own.items() if key != "rooms"}} | toy
        for name, (own, _) in record.rooms(model).items()
    }


def unready(rows):
    """Why these rooms can't be planned here, or nothing."""
    from run.lean import BUILT, emits

    if not (emits() or any(row.get("toy") for row in rows.values())) and rows:
        return f"Planning takes Lean's klt and emit, and {BUILT} lacks one: python3 run/lean.py build, or name a built folder in KL."


def shown_only(rows, *more):
    """A table may come from the provider, so it may say only what the public record shows."""
    for name, row in rows.items() if not all(x.get("toy") is True for x in rows.values()) else ():
        own = row["record"]
        if (
            row.keys() - {"record", "tape", "lean"}
            or own.keys() & {"for_tests", "nested", "settings", *more}
            or any(type(own.get(key, 0)) is not int for key in ("slots", "positions", "length"))
            or not all(re.fullmatch(TAPE, str(row.get(key))) for key in ("tape", "lean"))
        ):
            sys.exit(f"The length key {name} has settings that only a table of toys may have.")


def real(out):
    """The programs of a plan that aren't toys, and what isn't a file."""
    found = *out.rglob("*.jsonl"), *out.rglob("*.thin")
    return (x for x in found if not x.is_file() or loads(open(x).readline(2**26)).get("toy") is not True)


def toys_only(out, drop=False):
    """Of a finished plan. The words of a toy's table can undo that mark."""
    shown_only(rows := loads(handed(out.resolve(), TABLE) or "{}"))
    if any("toy" in row for row in rows.values()):
        if odd := [*real(out)]:
            [x.unlink() for x in odd * drop]
            sys.exit(f"{odd[0]} is no toy, but its table says so.")


def planner(row, model, program, out):
    words = record.planner(model, program, out, row.get("toy", False))
    if (more := row.get("set", {}).get(program)) and "--set" in words:
        words[at] = json.dumps(json.loads(words[at := words.index("--set") + 1]) | more)
    engine = next((json.loads(x[7:]) for x in map(str, words) if x.startswith("engine=")), {})
    return (
        words
        + [f"engine={json.dumps(engine | (more or {}))}"] * bool(more and "--set" not in words)
        + row.get("words", [])
    )


def plan(out, settings, rows, specs=None):
    """SETTINGS is a folder with the public settings.json. A provider's also has private.json. All rooms are one plan."""
    import kit
    from run.lean import BUILT

    shown_only(rows, "moves", "plans")
    out.mkdir(mode=0o700, parents=True, exist_ok=True)
    if not (table := out / "rooms.json").exists():
        table.write_text(json.dumps(rows, indent=0) + "\n")
    if json.loads(table.read_text()) != rows:
        sys.exit(f"{out} was begun with other length keys.")
    if (told := settings / "settings.json").exists():
        (out / told.name).exists() or shutil.copyfile(told, out / told.name)
        if (out / told.name).read_bytes() != told.read_bytes():
            sys.exit(f"{out} was begun with other settings.")
    if (out / "planned").exists():
        return
    print(f"planning {', '.join(rows)} (run/ROOMS.md has the needs)", flush=True)
    toy = any(row.get("toy") for row in rows.values())
    lean = (
        BUILT if BUILT.exists() and ("KL" in os.environ or not toy) else None
    )  # Lean's programs add the kernel's schedules.
    (why := unready(rows)) and sys.exit(why)
    moves = dict.fromkeys(["moves", "plans"] * bool(lean), True)
    print(
        "planning",
        "with" if lean else "without",
        "schedules for Lean's verifier (run/lean.py builds its programs)",
        flush=True,
    )
    if (first := next(iter(rows.values())))["record"]["function"] == "far" and not first["record"].get("thin"):
        sys.exit('Length keys in bf16 are planned with the setting "thin".')
    if (
        len(
            {
                json.dumps(
                    {
                        key: x
                        for key, x in row["record"].items()
                        if key not in ("slots", "positions", "length", *record.OWN)
                    },
                    sort_keys=True,
                )
                for row in rows.values()
            }
        )
        > 1
    ):
        sys.exit("The keys of one set may differ only in their sizes, and in how they lie on the cards.")
    if first["record"]["function"] == "menu" and not toy:
        sys.exit("A class is planned from its record: run/kit.py plan PK --spec hidden --length-keys all.")
    sizes = ("slots", "positions") if first["record"]["function"] != "far" else ("length",)
    apart = [key for key in record.OWN if len({row["record"].get(key) for row in rows.values()}) > 1]
    listed = [
        [name, *map(row["record"].get, sizes), *[row.get("lean" if lean else "tape")] * ("tape" in row or bool(apart))]
        + [{key: row["record"][key] for key in apart if key in row["record"]}] * bool(apart)
        for name, row in rows.items()
    ]
    model = (
        record.checked(
            {key: x for key, x in first["record"].items() if key not in (*sizes, *apart)} | {"rooms": listed},
            settings / "record",
        )
        | moves
        | ({"specs": specs} if specs else {})
    )
    if name := (model.get("safeguard") or {}).get("token_bytes"):  # Public expressions run on these.
        if not (found := [x for x in (settings / name, settings / "record" / name) if x.is_file()]):
            sys.exit(
                f"{settings / name} is missing: run/text.py makes a folder TEXT, and python3 -m run.guard TEXT {settings} the file. A provider plans ahead of setup for this."
            )
        model["folder"] = found[0].parent
    if "chosen" in model:
        model["chosen"] = {name: x for name, x in model["chosen"].items() if name in (*rows, "ranges")}
    kit.settle(lean)
    toy and os.environ.setdefault("PLANNERS", "4")
    if (done := out / "record").exists() and [handed(done, x) for x in ("record.json", "settings.json")] != [
        kit.shown(model, out).encode(),
        handed(out, "settings.json") if model["function"] == "ints" else None,
    ]:
        sys.exit(f"{out} was planned by another call.")
    done.exists() or kit.plan(
        model,
        out,
        partial(lambda model, program, folder: planner(rows.get(folder.name, first), model, program, folder), model),
        tapes=record.circuits(model) if lean else {},
    )
    toys_only(out, drop=True)
    (out / "planned").touch()


def link(out):
    """Adds the programs for an ID that further sites keep."""
    import kit
    from run.lean import BUILT

    kit.apart(out, BUILT if (out / "0/link.jsonl.moves").exists() else None)


def kits(out, keep, made, wait=None):
    """The files of all rooms."""
    import kit

    kit.settle()
    kit.make(out, keep, made, wait=wait)


def make(out, public, made, wanted=None):
    """The kit of all rooms of PUBLIC, from the maker's own plans."""
    made.mkdir()
    with TemporaryDirectory(dir=made.parent) as work:
        kits(out, public / "keep", work := Path(work, "kits"))
        if wanted:  # The list has the kit without a word on seats.
            pin, _ = join(work, made), (made / "facts").unlink()
            pin == wanted or sys.exit(f"No verifier key: run/plans.sums has {wanted} for these programs")
        print("kit of all length keys", join(work, made, (handed(public, "seats", 16) or b"").decode(errors="replace")))
        print("seats by length where the keys allow it, on the provider's word" if by_length(made) else "seats as booked")


if __name__ == "__main__":
    kits(*map(Path, sys.argv[1:]), wait=lambda: sys.stdin.read() and sys.exit())
