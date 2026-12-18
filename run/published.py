# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Prover keys (PK) whose files have passed all audits. run/plans.sums lists their sums, so that providers needn't repeat these.

python3 run/published.py PK PUBLIC    makes the verifier key as run/kit.py does, and prints the line for the list; it and the schedules must be listed
python3 run/published.py PK           the same for a class without schedules, whose line spares only the samples
"""

import json
import os
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from own import fence, loads, taken, usage
from plan import pinned
from plan.common import at_once
from plan.moves import kernel
from record import digest as named, folder_sum
from run import lean
from run.rooms import real

LIST, KINDS = ROOT / "run/plans.sums", ("programs", "schedules")
LEFT = r"\.own|\.scratch|examined|own|samples|.*\.(seal|audit|grounds)|\w+/common|.*\.fit(\.\w+)*"
LEFT += r"|(?!record/)[\w-]+(/\d|/tapes)?/tmp\w{8}"  # of a call that was killed
APART = re.compile(r"(0/)?(twin|root)[.-].*")


def threads():
    return ThreadPoolExecutor(min(len(os.sched_getaffinity(0)), at_once(1e9)))


def files(out, kind):
    """By name, the programs or the schedules: each file's path, or for a link the name that it leads to."""
    found, left = {}, LEFT + "|[1-9]" * any(out.glob("*.class"))
    for at, folders, names in os.walk(out := out.resolve()):
        short = lambda x: str(Path(at, x).relative_to(out))
        folders[:] = [x for x in folders if not re.fullmatch(left, short(x))]
        for x in [*names, *(x for x in folders if Path(at, x).is_symlink())]:
            if (path := Path(at, x)).exists() and not re.fullmatch(left, name := short(x)):
                if (".moves" in path.suffixes) == (kind == "schedules"):
                    plain = path.is_file() and not path.is_symlink()
                    found[name] = path if plain else os.path.relpath(path.resolve(), out)
    if "record/record.json" not in found:  # The plan's last step is still due.
        found = {name.replace("record.part/", "record/"): x for name, x in found.items()}
    return dict(sorted(found.items()))


def handed(out):
    """The paths under the sum of programs, with their folders. A stranger's plan is taken no further."""
    found = {out / x for name in files(out, "programs") for x in (Path(name), *Path(name).parents)}
    left = re.compile(f"({LEFT}|[1-9])(/.*)?")
    if odd := [
        x for x in {*out.rglob("*")} - found if not (x.is_file() or left.fullmatch(str(x.relative_to(out))))
    ]:  # Some steps go by names alone.
        sys.exit(f"{ascii(str(odd[0]))} is no part of this prover key.")
    return found


def meant(record):
    return sorted(pair for pair in loads(record).items() if pair[1] is not False and pair[1] != {})


def spelled(record):
    """One text for all calls that mean the same."""
    return json.dumps(dict(meant(record))).encode() + b"\n"


def copied(out):
    """The line of a stranger's plan, by its copy. The record goes public, so it loses its author's spelling."""
    if row := handed(out) and listed(out):
        (path := out / "record/record.json").write_bytes(spelled(path.read_text()))
    return row


def summed(found):
    def mark(name, x):
        if name == "record/record.json" and type(x) is not str:  # Its text follows the call.
            return meant(x.read_text())
        if name == "record/par" and type(x) is not str:  # Links move no program.
            return re.sub(r", roots]\n  linked = [1-9][0-9]*\n}\n\Z", "]\n}\n", x.read_bytes().decode("latin1"))
        return [x] if type(x) is str else lean.digest(x)

    with threads() as pool:
        return named(*found, *pool.map(mark, found, found.values()))


def rows(kind):
    return [words[1:] for words in map(str.split, LIST.read_text().splitlines()) if words[:1] == [kind]]


def listed(out):
    """The line that has the sum of the plan's programs: it, that of the schedules, kit, name, code, the bits without work and more."""
    own = summed(files(out, "programs"))
    return next((row for row in rows("plan") if row[0] == own), None)


def strangers(out, toy=None):
    """Nothing for one's own plan, and the listed kit for another's. Audits don't show which function a plan has."""
    sites = [out.parent.parent] * (out.match("private/plans") or out.match("private/programs"))
    if toy is None:
        toy = not any(real(out))
    if not (toy or any((x / ".own").is_file() and taken(x) for x in (out, *sites))):
        row = handed(out) and listed(out)
        return row[2] if row else sys.exit(f"{out} wasn't planned here. If you moved your own, own.py takes it.")


def held(kit, wanted):
    if wanted and wanted != folder_sum(kit):
        [x.unlink(missing_ok=True) for x in (kit / "facts", Path(f"{kit}.txz"))]
        sys.exit(f"No verifier key: run/plans.sums has {wanted} for these programs")


def sampled(out):
    """Whether the class has passed on its samples, which don't read the programs for links."""
    own = summed({x: y for x, y in files(out, "programs").items() if not APART.fullmatch(x)})
    return any(row[0] == own for row in rows("plan") + rows("sampled"))


def tell(out):
    """Of a plan that was made here."""
    row = listed(out)
    same = row and row[1] == summed(files(out, "schedules"))
    print(f"The files are those of {row[3]} in run/plans.sums." if same else "run/plans.sums doesn't list these files.")


def pins(out):
    """The plan's, and those of its links."""
    batches = [kernel.words(out, name) for name in kernel.batches(out)]
    return [lean.lean(kernel.tools(lean.BUILT), "pin", *words) for words in batches], [
        lean.lean("klo", "pin", kind, *texts, *words[1:])
        for words in batches
        for kind, texts in kernel.apart(out).items()
    ]


def kit_of(out, public):
    with TemporaryDirectory() as work:
        run([sys.executable, ROOT / "run/kit.py", "make", out, public, kit := Path(work, "kit")], check=True)
        notes = (x.read_text() for x in sorted(kit.glob("*note"), key=lambda x: x.stem) if "judge-" not in x.name)
        return folder_sum(kit), ",".join(re.search(r"\d+|$", x)[0] for x in notes) or "-"


def examined(out):
    """All that needs no seal."""
    (out / "examined").unlink(missing_ok=True)
    run([sys.executable, ROOT / "kit.py", "make", out, out, out / "kit", "--wait"], input=b"end", check=True)
    names = "ranges", *(Path(name, "proof") for name in kernel.batches(out))
    return all("class passed" in (out / f"{name}.jsonl.audit").read_text() for name in names)


def lines(out, public=None):
    found = [files(out, kind) for kind in KINDS]
    inside = lambda to, some: any(f"{x}/".startswith(f"{to}/") for x, y in some.items() if type(y) is not str)
    if odd := [x for some in found for x, y in some.items() if type(y) is str and not inside(y, some)]:
        sys.exit(f"{ascii(odd[0])} is no plain file of this prover key.")
    code = sorted(x for top in ("plan", "verifier/src", "third_party") for x in (ROOT / top).rglob("*.[pr][ys]"))
    code = named(*code, *map(ROOT.joinpath, ("plan/written.txt", "plan/compiled.txt", "client/src/road/labelled.txt")))
    if not public:
        examined(out) and not found[1] or sys.exit("The class fails, or has schedules.")
        return print("sampled", summed(found[0]), code)
    (own, apart), (kit, bits) = pins(out), kit_of(out, public)
    if {*own, *apart} - {*lean.PINS} or kit not in (ROOT / "client/kits.txt").read_text():
        sys.exit(f"A digest of schedules, or the verifier key {kit}, isn't listed.")
    name = next(name for name, pins in pinned.PINS.items() if {*own} <= {*pins})
    print("plan", *map(summed, found), kit, name + "-linked" * bool(apart), code, bits, *own, *dict.fromkeys(apart))


if __name__ == "__main__":
    0 < len(words := [Path(x).resolve() for x in sys.argv[1:]]) < 3 and words[0].is_dir() or usage(__doc__)
    fence(words[0], lean.made())
    lines(*words)
