# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""How the programs get from Lean's kept file to a client. run/lean.py, ask.py, setup.py and shift.py call this."""

import lzma
import os
import re
import subprocess
import sys
from contextlib import suppress
from functools import cache
from hashlib import blake2b
from pathlib import Path
from tempfile import TemporaryDirectory

from check import CACHE, FV, LOWERED, PROVED, locked, lowered_names
from own import No, handed, private
from record import tagged

UNBUILT = "The clients' verifier isn't built from these sources for this machine: ./build.sh proved"


def digest(content):
    return blake2b(content).hexdigest()[:64]


def listed(program):
    return re.findall(rf"(?m)^(\w{{64}}) plan .* {program}$", LOWERED.read_text())


def parts(plan):
    """The programs' digests and names."""
    return re.findall(r"(?m)^(\w{64})  (\w+\.program)$", plan.decode())[:3]


def offer(name, homes, public):
    """'homes' has each batch program's folder and notes. Without 'public' it prints the lines for the list."""
    if not all("proved" in told and "take" not in told and any(x.glob("proved/plan")) for x, told in homes.values()):
        laid = public and all(any((public / "lean" / x).exists() for x in listed(home.name)) for home, _ in homes.values())
        return laid or print("Not all programs are lowered for the verifier: proved/build.sh lower, then keep (length keys by name).")
    made = [(room, x.parent, *told[x.parent.name][:2]) for room, (home, told) in homes.items() for x in home.glob("proved*/plan") if x.parent.name in told]
    if not public:
        return [print(sum, "plan", name, room or "-", program) for room, _, sum, program in made]
    if not all(told["proved"][0] in listed(home.name) for home, told in homes.values()):
        return print(LOWERED, "doesn't list the lowered programs, so they aren't offered.")
    lay(public, (x.read_bytes() for _, folder, sum, program in made if sum in listed(program) for x in (folder / "plan", *folder.glob("*.program"))))


def lay(public, contents, preset=None):
    (public / "lean").mkdir(exist_ok=True)
    (public / "lean").chmod(0o755)
    for content in contents:
        if not (file := public / "lean" / digest(content)).exists():
            (part := file.with_name(".part")).write_bytes(lzma.compress(content, preset=preset))
            part.chmod(0o644), part.replace(file)
    print("Clients take the verifier's programs from", public / "lean")


def gathered(kit, get):
    """All that the key needs, from this tree or by get(name)."""

    @cache
    def fetched(sum):
        packed = handed(PROVED / "stored", f"lean/{sum}") or get(f"lean/{sum}") or b""
        content = lzma.LZMADecompressor(memlimit=2**28).decompress(packed, 2**28)
        return digest(content) == sum and content

    def files(name):
        plan = next((x for x in map(fetched, listed(name)) if x and x[:64] in sources), b"")
        if not all((found := {"plan": plan} | {x: fetched(sum) for sum, x in parts(plan)}).values()):
            raise No("none are listed for this key and these sources, or they aren't offered")
        return found

    sources = (PROVED / "FV/Sources.lean").read_bytes()
    return {name: files(name) for *_, name in lowered_names(kit) or sys.exit("it takes no judge")}


def relay(kit, public, folder):
    """Offers what this tree or the folder has, which takes no keep. True if that is all."""
    with suppress(No, lzma.LZMAError, SystemExit):
        return not lay(public, [x for some in gathered(kit, lambda name: handed(folder, name, 2**28)).values() for x in some.values()])


@cache
def held(site, program, room=""):
    """The words for a call on a site's own batch, if the key has a spec, and programs are offered or else were lowered here."""
    name, sources = tagged(program.read_bytes()), (PROVED / "FV/Sources.lean").read_bytes()
    if FV.exists() and subprocess.run(["env", FV, "sources"], capture_output=True).stdout.strip() not in sources.split(b'"')[1::2]:
        sys.exit(UNBUILT)
    try:
        files = gathered(program.parent, lambda x: handed(site / "public", x, 2**28))[name]
    except (No, KeyError, lzma.LZMAError, SystemExit):
        folder = CACHE / "lean" / name / "proved"
        if b'"take"' in (handed(folder.parent, "own.json") or b"") or (own := handed(folder, "plan") or b"")[:64] not in sources.split(b'"'):
            return any((site / "public/lean" / x).exists() for x in listed(name)) and sys.exit(f"{site}/public/lean is damaged, or lacks files.")
        digest(own) in (listed(name) or [digest(own)]) or print("The verifier runs own programs, NOT the listed ones of clients: run/lean.py offer", flush=True)
    else:
        folder = private(site / "private/proved") / name
        [((part := private(folder) / f".{os.getpid()}").write_bytes(content), part.replace(folder / x)) for x, content in files.items()]
    plan, spec = (folder / "plan").read_bytes(), [f"spec={x}" for x in map(program.with_name, (f"{room}spec", "spec")) if x.exists()]
    if more := spec[:1] + ["toy=yes"] * (b"\nbuild TOY " in plan):
        return [FV if FV.exists() else sys.exit(UNBUILT), "verify", folder, f"plan={digest(plan)}", *more]


def accept(home, get, kit=None):
    """A fault leaves the home as it is."""
    try:
        if (home / "proved").is_file() or any(not re.fullmatch(r"[\w.]{64,}|plan|\w+\.program", x.name) for x in home.glob("proved/**/*")):
            raise No(f"{home}/proved holds more than taken files; move it away")
        with TemporaryDirectory(dir=home, prefix=".") as work:
            for name, some in gathered(kit or home / "kit", get).items():
                [(private(folder := Path(work, "proved", name)) / x).write_bytes(content) for x, content in some.items()]
            lock = locked(home)
            (home / "proved").exists() and (home / "proved").rename(Path(work, "old"))
            folder.parent.rename(home / "proved")
            os.close(lock)
    except (Exception, SystemExit) as why:
        return print(f"No programs for the verifier are taken: {ascii(str(why))[1:-1]}", file=sys.stderr)
    print("The verifier has listed programs, which are taken on trust.", file=sys.stderr)
    return True
