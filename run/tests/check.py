# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""ask.py and check.py on a toy, with honest proofs and a provider who meddles with the files.

    python3 run/tests/check.py SITE OUT [LEAN]    SITE by run/toy.py and run/setup.py, or the folder of tests/kits.py; LEAN as for check.py --lean

With LEAN all checks ask Lean too. It lies in another cache than this call's.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path[0] = str(ROOT)
import batches
from check import REFUSED, VERIFIER
from functions.ends import facts
from functions.ends.revealed import told
from own import take
from record import folder_sum, tagged
from run import ask, seeds
from run.lean import digest
from run.setup import proving
from run.text import Chat, make
from run.toy import checkpoint


def laid(toy, site):
    """A site around the toy of tests/kits.py."""
    if not site.exists():
        shutil.copytree(toy / "given/keep", site / "public/keep")
        facts.write(
            kit := shutil.copytree(toy / "kit", site / "private/kit", ignore=shutil.ignore_patterns("twin.*", "root*"))
        )  # So the weights' own ID serves.
        shutil.copytree(kit, site / "public/kit")
        (site / "private/keep").symlink_to(toy / "out/0/cpu")
        (site / "public/ids.json").write_text(
            json.dumps({x: (site / f"private/keep/public/{x}.id").read_bytes().hex() for x in ask.STACKS})
        )
        checkpoint(site, None, 1248, 5, 9, {})
        make(site, site / "text", 5, most=61)
    return site


toy, out, *lean = (Path(x).resolve() for x in sys.argv[1:])
site = toy if (real := (toy / "public").exists()) else laid(toy, toy / "site")
private, ids, chat = site / "private", json.loads((site / "public/ids.json").read_text()), Chat(site / "text")
thin, pins = private / "kit/proof.thin", [*ids.values(), folder_sum(private / "kit"), ask.text_sum(site / "text")]


def call(name, *words):
    return subprocess.run([sys.executable, ROOT / f"{name}.py", *map(str, words)], stdout=subprocess.PIPE, text=True)


def prove(name, proof, keep, *more):
    words = [
        "cpu/prove",
        toy / "out/proof.jsonl",
        proof,
        "--keep",
        keep,
        "--index",
        keep / "index",
        "--weights",
        toy / "out/0/weights",
        "--test-keys",
        "--model",
        "functions/ints/model.py",
        "--replay",
        toy / "out/0/replay",
    ]
    subprocess.run(
        [*(proving(private, name, proof, keep) if real else words), *more],
        cwd=ROOT,
        check=True,
        stdout=subprocess.DEVNULL,
    )


def renewed():
    if not real:
        for link in toy.glob("out/0/*.link"):
            shutil.copy(link, toy / "later/public")
        return toy / "later"
    (keep := out / "keep").mkdir()
    (keep / "master").symlink_to(private / "keep/master")
    (keep / "guard").mkdir()
    (keep / "guard/master").symlink_to(private / "keep/guard/master")
    for name in "setup", "guard.setup":
        prove(name, keep / "unused", keep)
    for stack, name in ("weights", "link"), ("safeguard", "guard-link"):
        prove(name, keep / f"public/{stack}.link", keep)
    shutil.copytree(keep / "guard/public", keep / "public", dirs_exist_ok=True)
    return keep


def provide():
    """Two lines in a plain batch, one on a linked copy, one withheld and one refused."""
    for folder in "", "inbox":
        (out / folder).mkdir()
    (out / "texts").write_text('one\n{"text": "my password", "temperature": 1}\nthree\nfour\nfive\n')
    name = call(
        "run/ask",
        out / "home",
        out / "texts",
        out / "inbox",
        "--open",
        site / "public",
        *pins,
        "--vouched",
        "the test",
        "--hands",
        seeds.hand(site, 8),
        "--temperature",
        0,
        "--limit",
        20,
    ).stdout.strip()
    asked = ask.lines(out / "inbox" / name)
    shares = seeds.Shares(site).reveal_all(asked)
    assert seeds.Shares(site).reveal_all([asked[0], asked[0] | {"mine": "0" * 64}]) == [shares[0], None]
    replies = [{"share": share, "reply": [0] * 20, "proofs": []} for share in shares[:4]] + [{"refused": "no"}]
    requests = [
        {
            "prompt": (prompt := chat.prompt(line["text"])),
            "reply": [0] * 20,
            "seed": seeds.seed(pins[0], line, share, prompt),
            "temperature": line["temperature"],
            "stops": chat.stops,
        }
        for line, share in zip(asked, shares)
    ]
    for batch, own in ("a", (0, 1)), ("b", (2,)), ("c", (3,)):
        keep, folder = renewed() if batch == "b" else private / "keep", out / "honest" / name / "batches" / batch
        folder.mkdir(parents=True)
        ask.add(out / f"{batch}.requests", [requests[i] for i in own])
        batches.main(thin, out / f"{batch}.requests", out / batch)
        prove(
            "proof",
            folder / "proof",
            keep,
            "--requests",
            out / batch / "0",
            "--receipts",
            out / batch / "receipts",
            "--openings",
            openings := out / batch / "openings",
            "--layout",
            folder / "layout",
        )
        if batch == "b":
            shutil.copytree(keep / "public", folder / "keep")
        once = lambda x, end: folder / f"keep/{x}.{end}" if batch == "b" else site / f"public/keep/{x}.{end.replace('link', 'proof')}"
        words = [y for x in ask.STACKS for y in ("--head", f"{x}={once(x, 'link')}", "--names", f"{x}={once(x, 'names')}")]
        words += "--seal", thin.with_suffix(".seal"), "--openings", openings, "--toy"
        words += ["--layout", folder / "layout"] * (folder / "layout").exists()
        said = subprocess.check_output([VERIFIER, thin, folder / "proof", *words], text=True)
        own_lines = told(ask.lines(out / batch / "receipts"), openings.read_text(), said)
        ask.add(out / batch / "told", own_lines)
        for r in own_lines:
            for reply in (replies[i] for i in own if requests[i]["seed"] == r["seed"]):
                reply["late" if batch == "c" else "proofs"] = [
                    {"batch": batch} | {key: r[key] for key in ("number", "score", "receipt", "bits", "opening")}
                ]
    ask.add(out / "honest" / name / "replies", replies)


def expect(code, states, *flags, change=lambda home, folder, replies: None, only="a", home=None):
    """Runs on copies. Lines of other batches than these are withheld, to save time."""
    [honest], trial = (out / "honest").iterdir(), Path(tempfile.mkdtemp(dir=out))
    fresh = not home
    home, folder = home or shutil.copytree(out / "home", trial / "home"), shutil.copytree(honest, trial / honest.name)
    take(home)
    replies = [
        r if r.get("proofs") and r["proofs"][0]["batch"] in only else r | {"proofs": r.get("late", []) * ("c" in only)}
        for r in ask.lines(folder / "replies")
    ]
    for batch in {*"abc"} - {*only}:
        shutil.rmtree(folder / "batches" / batch)
    change(home, folder, replies)
    (folder / "replies").write_text("".join(json.dumps(r) + "\n" for r in replies))
    on_page = (ROOT / "client/road.wasm").exists() and change != link and fresh and not {"--lean", "--hours"} & {*flags}
    page = (
        subprocess.run(
            ["node", ROOT / "tests/page.mjs", home, folder, "--toy", *flags], stdout=subprocess.DEVNULL
        ).returncode
        if on_page
        else None
    )
    done = call("check", home, folder, "--toy", "--abreast", 4, *["--lean", *lean] * bool(lean), *flags)
    said = " ".join(
        line.split()[2].strip(",;") for line in done.stdout.splitlines() if line.startswith(("line", "batch"))
    )
    print(change.__name__, *flags, "\n ", done.stdout.replace("\n", "\n  "), flush=True)
    assert (done.returncode, said) == (code, states), (
        "false accept" * (said.count("yes") > states.count("yes") or code > done.returncode == 0),
        done.returncode,
        said,
    )
    assert page in (None, code), ("false accept" * (page == 0), page)
    return home, done.stdout


def edit(path, old, new):
    assert old in (text := path.read_text())
    path.write_text(text.replace(old, new, 1))


def flip(name, at, noted=False):
    def byte(home, folder, replies):
        x = bytearray((path := (home if name.startswith("keep") else folder / "batches") / name).read_bytes())
        x[at % len(x)] ^= 1
        path.write_bytes(x)
        if name.startswith("keep") and not noted:
            (home / "notes").unlink()
        (home / "keep/sums").unlink(missing_ok=True)  # as if the provider had handed it so

    byte.__name__ = f"byte {at} of {name}"
    return byte


def text(home, folder, replies):
    edit(min((home / "asked").iterdir()), ", 13, ", ", 13, 20, ")


def seal(home, folder, replies):
    (path := home / "kit/proof.seal").write_bytes(bytes(32) + path.read_bytes()[32:])


def nonce(home, folder, replies):
    edit(min((home / "asked").iterdir()), ask.lines(min((home / "asked").iterdir()))[0]["mine"], "0" * 64)


def heat(home, folder, replies):
    edit(min((home / "asked").iterdir()), '"temperature": 0', '"temperature": 256')


def weights(home, folder, replies):
    edit(home / "pins", pins[0], "0" * 64)


def safeguard(home, folder, replies):
    edit(home / "pins", pins[1], "0" * 64)


def token(home, folder, replies):
    replies[0]["reply"][5] = 20


def score(home, folder, replies):
    replies[1]["proofs"][0]["score"] = [0, 0, 0]


def swap(home, folder, replies):
    replies[0]["proofs"] = replies[1]["proofs"]


def lent(home, folder, replies):
    replies[0]["proofs"][0]["opening"] = replies[1]["proofs"][0]["opening"]


def bits(home, folder, replies):
    replies[0]["proofs"][0]["bits"] ^= 1


def shut(home, folder, replies):
    del replies[0]["proofs"][0]["opening"]


def share(home, folder, replies):
    replies[0]["share"] = replies[1]["share"]


def long(home, folder, replies):
    replies[0]["reply"] += [0]


def climb(home, folder, replies):
    replies[0]["proofs"][0]["batch"] = "../batches/a"


def other(home, folder, replies):
    replies[3]["reply"][0] = 20


def gone(home, folder, replies):
    (folder / "batches/a/proof").unlink()


def short(home, folder, replies):
    del replies[1:]


def waits(home, folder, replies):
    replies[1:] = replies[1] | {"proofs": [], "pending": True}, {}, {}, {}


def stray(home, folder, replies):
    (folder / "batches/a/layout").write_bytes(b"\1" * 99)


def kit(home, folder, replies):
    edit(home / "kit/ranges.bound", "\n", "0\n")


def unlinked(home, folder, replies):
    (folder / "batches/b/keep/weights.link").unlink()


def link(home, folder, replies):
    (folder / "batches/a").rename(folder / "elsewhere")
    (folder / "batches/a").symlink_to("../elsewhere")


if not out.exists():
    provide()
[*map(take, lean)]
assert all(
    call("run/ask", out / f"stranger{os.getpid()}.{n}", "--open", site / "public", *pins[:n], "0" * 64).returncode
    for n in (2, 3)
)
assert [
    call("check", out / "home", *words).returncode
    for words in (["--once", "--toy"], ["--once"], ["--toy", "--hours", "0"])
] == [0, 3, 2]
rest = " missing missing missing"
home, said = expect(2, "yes yes yes missing missing", only="ab")
assert said.count("; bits: ") == 3 and "pattern_0_prompt" * real in said
notes = (home / "notes").read_text()
expect(2, "yes yes yes missing missing", change=short, home=home)
assert notes == (home / "notes").read_text() and len(os.listdir(home / "checked")) == 2
expect(2, "yes yes yes yes missing", only="c", home=shutil.copytree(home, Path(f"{home}.2")))
expect(1, "yes yes yes no missing", change=other, only="c", home=home)
expect(1, "yes yes yes no missing", only="c", home=home)
light, _ = expect(2, "yes yes" + rest, "--lean", "off")
assert expect(2, "yes yes" + rest, "--lean", "off", change=gone, home=light)[1].count("; bits: ") == 2
for x in (x / tagged(thin.read_bytes()) for x in lean):
    expect(3, "unchecked unchecked" + rest, change=gone, home=light)
    assert "batches alone" not in expect(2, "yes yes" + rest, home=light)[1]
    take((bare := shutil.copytree(x, light.with_name(x.name), ignore=shutil.ignore_patterns("held.*", "proved*"))).parent)
    for name in *ask.STACKS, *["twin", "root"] * ("root" in ids):  # The tool's yes is noted, so only Lean meets the change.
        assert (
            "Lean refuses"
            in expect(1, "no no" + rest, "--lean", bare.parent, change=flip(f"keep/{name}.proof", -1, True))[1]
        )
    for file in *x.glob("held.*"), *x.glob("twin"):
        subprocess.run(
            [sys.executable, ROOT / "run/lean.py", "take", private / "kit", file, digest(file)],
            env=os.environ | {"XDG_CACHE_HOME": str(bare), "KL": str(x)},
            check=True,
        )
    take(taken := bare / "proved-inference/lean")
    assert (
        "on trust, with Lean's tool for toys,"
        in expect(2, "yes yes yes missing missing", "--lean", taken, only="ab")[1]
    )
    one, two = x.glob("held.*")  # Each is given under the other's name.
    for name, file in (one, two), (two, one):
        subprocess.run(
            [
                sys.executable,
                ROOT / "run/lean.py",
                "take",
                private / "kit",
                shutil.copy(file, bare / name.name),
                digest(file),
            ],
            env=os.environ | {"XDG_CACHE_HOME": str(bare), "KL": str(x)},
            check=True,
        )
    expect(3, "unchecked unchecked" + rest, "--lean", taken)
    [batch] = out.glob("honest/*/batches/a")
    words = [
        f"{g}{key}={site}/public/keep/{stack}.{end}"
        for g, stack in zip(("", "g"), ask.STACKS)
        for key, end in (("weights", "proof"), ("names", "names"))
    ]
    words += [
        f"{g}id={(site / f'public/keep/{stack}.id').read_bytes().hex()}" for g, stack in zip(("", "g"), ask.STACKS)
    ]
    words += [
        f"kept={json.loads((x / 'own.json').read_text())['kept']}",
        f"batch={bare}/proof",
        f"receipts={out}/a/told",
        f"requests={out}/a/told",
        *[f"packed={batch}/layout"] * (batches.Shape(thin).spans > 1),
    ]
    for at, bit in (0, 0), (1, 1), (10**5, 1), (-1, 1):
        (proof := bytearray((batch / "proof").read_bytes()))[at] ^= bit
        (bare / "proof").write_bytes(proof)
        assert subprocess.run([x / "klt", "pair", x / "kept", *words], capture_output=True).returncode in (
            (1,) if bit else (4, 5)
        )
batches.Shape(thin).spans > 1 or expect(2, "yes yes" + rest, change=stray)
expect(3, "", "--lean", "needed")
assert (
    not (shutil.which("node") and (ROOT / "client/road.wasm").exists())
    or b"alone"
    in subprocess.run(
        ["node", ROOT / "tests/page.mjs", light, light / "pins", out / "honest"], capture_output=True
    ).stdout
)
(out / "more").write_text("six\n")
later = call(
    "run/ask", twice := expect(2, "yes missing" + rest, change=short)[0], out / "more", twice.with_name("inbox")
).stdout.strip()
(answer := twice.with_name(later)).mkdir()
first = twice.with_name(*os.listdir(out / "honest"))
assert [
    call("check", twice, x, "--toy", *["--lean", *lean] * bool(lean), *words).returncode
    for x, *words in ([answer], [first, "--close"], [first], [answer])
] == [2, 2, 3, 3]
expect(2, "yes yes" + rest, home=expect(5, "yes pending pending pending pending", "--show", change=waits)[0])
expect(2, "yes missing" + rest, "--hours", "-1", change=waits)
expect(
    2, "yes yes" + rest, change=lambda home, folder, replies: replies[3].update(pending=True), home=light
)  # What was missing stays so.
assert ("isn't listed" if REFUSED else "toy's") in call("check", light, next((out / "honest").iterdir())).stdout
probed, earlier = call("run/ask", light, "--probe", out / "probes"), out / f"later{os.getpid()}"
assert probed.returncode and not call(
    "run/ask", earlier, "--open", site / "public", *pins, "--earlier", home, "--remake", site
).returncode * (not real)
assert [r["state"] for r in ask.lines(next((earlier / "checked").iterdir()))] == "yes yes yes no missing".split()
assert call("check", earlier, next((out / "honest").iterdir()), "--toy").returncode == 3
for line in (
    '"temperature": 1.0',
    '"limit": 5.5',
    '"limit": -3',
    '"limit": "5"',
    '"raw": "false"',
    '"system": 5',
    '"system": "\\ud800"',
    '"after": "x"',
    '"more": 1',
    '"limit": ',
    '"file": "more"',
):
    (out / "odd").write_text('{ "text": "a", %s}' % line)
    assert call("run/ask", earlier, out / "odd", out / "inbox.odd", "--hands", seeds.hand(site, 1)).returncode
for name, code in ("../pins", 1), (f"{earlier}/pins", 1), ("x", 0):
    (out / "odd").write_text(json.dumps({"text": "a", "file": name}))
    (earlier / "text/x").write_text("b")
    assert (
        call(
            "run/ask",
            earlier,
            out / "odd",
            out / "inbox.odd",
            "--hands",
            seeds.hand(site, 1),
            "--files",
            earlier / "text",
        ).returncode
        == code
    )


def groups(*asks, word="--close", more=()):
    """Each ask has typed findings, and is closed after its check."""
    home, first, said = (
        shutil.copytree(
            light,
            Path(tempfile.mkdtemp(dir=out), "home"),
            ignore=lambda at, names: names * at.endswith(("asked", "checked")),
        ),
        ask.lines(max((light / "checked").iterdir()))[0],
        [],
    )
    take(home)
    for k, rows in enumerate(asks):
        usual = {
            "temperature": 0,
            "limit": 500,
            "reply": [3] * 99 + [7],
            "ending": "finished",
            "cut": False,
            "state": "yes",
            "score": [900, 0, 1],
            "build": first["build"],
            "told": [x | {"proved": None} for x in first["told"]],
        }
        rows = [usual | {"prompt": [5, k, i], "seed": f"{k:032}{i:032}"} | r for i, r in enumerate(rows)]
        ask.add(home / f"asked/{k:06}.t.a{k}", rows)
        ask.add(home / f"checked/a{k}.000000", rows)
        (given := home.with_name(f"a{k}")).mkdir()
        said.append(call("check", home, given, "--toy", word, *more))
    return [x.returncode for x in said], said[-1].stdout


for odd in (
    {"temperature": 128},
    {"exact": True},
    {"score": None, "pieces": 2},
    {"reply": [7], "score": [2816, 1, 0]},
    {"probe": "greedy"},
):
    codes, said = groups([odd], [{}] * 40)
    assert codes == [2, 0] and "not every closed group" in said and "honestly scaled" in said, said
assert groups([{"score": [14000, 0, 1]}] * 40, [{}] * 40)[0] == [2, 2] and groups(
    [{"state": "no", "score": None}], [{}] * 40
)[0] == [1, 1]
assert [groups([{"build": ""} | x], [{}] * 40)[0] for x in ({}, {"sent": 1})] == [
    [3, 3],
    [3, 0],
] and "scale" not in groups([{"score": [0, 0, 1]}])[1]
assert groups([{}, {"temperature": 256}] * 18, [{}] * 40, word="--brief")[0] == [2, 0]
assert groups(*[[{"score": [281600, 100, 1]}]] * 30, [{}] * 110, word="--brief")[0][-2:] == [4, 4] and groups(
    [{}] * 20, [{"temperature": 256}] * 12
)[0] == [6, 6]
assert (
    "closed as ALARM"
    in groups([{"score": [281600, 100, 1]}] * 30 + [{"state": "no", "why": "too short", "score": None}])[1]
)
assert groups([{"by": "earlier"}] * 900, [{"score": [14000, 0, 1]}] * 40, [{}] * 40)[0] == [3, 2, 2]
(idle := out / "idle" / tagged(thin.read_bytes())).mkdir(parents=True)  # So large a group doesn't reach Lean's program.
(idle / "klt").touch()
(idle / "own.json").write_text(json.dumps({"klv": digest(idle / "klt")}))
take(idle.parent)
codes, said = groups([{"lean": (x := digest(idle / "klt")), "told": [{"piece": 1, "hits": "clear", "lean": x}]}] * 2001, word="--brief", more=("--lean", idle.parent))
assert codes == [0] and "the rule by Rust alone" in said.splitlines()[-1], said


def longer(home, folder, replies):
    edit(home / "kit/facts", '"most": ', '"most": 999')
    edit(home / "pins", pins[2], folder_sum(home / "kit"))


usual, (light, said) = light, expect(2, "yes yes" + rest, change=longer)
assert said.count("booked so long") == 2, said
expect(2, "yes yes" + rest, "--lean", "off", home=light)
assert groups([{}] * 40)[0] == [2] and groups([{"score": [0, 0, 1]}] * 40)[0] == [0]
light = usual
assert groups([{"unlisted": True}] * 40)[0] == [0]
twice = [{}] * 28 + [{"prompt": [5, 0, 0]}] * 2
assert groups(twice)[0] == [2] and "alone are too few" in groups(twice + [{"temperature": 256}] * 30, word="--brief")[1]
far = {"score": [14000, 0, 1]}
band = lambda k, n, **more: [{"prompt": [5, k, i] + [9] * 1100} | more for i in range(n)]
for asks, codes in (
    ([[{}] * 40 + band(0, 5)], [6]),
    ([[{}] * 40 + band(0, 5, score=[0, 0, 1])], [0]),
    ([[{}] * 40 + band(0, 5, cut=True)[:1]], [2]),
    ([[{}] * 40 + band(0, 30)], [0]),
    ([band(0, 1, by="earlier"), [{}] * 40], [3, 0]),
    ([band(0, 40, **far) + band(0, 40, temperature=256) + band(1, 900, temperature=256)], [2]),
    ([[{}] * 40 + band(0, 30), [{}] * 2500 + band(0, 24, **far)], [0, 2]),
    ([band(0, 30, build="", sent=1), [{}] * 40 + band(1, 1)], [3, 6]),
    ([band(0, 30, build="", sent=1, **far), [{}] * 2500 + band(1, 1)], [3, 2]),
    ([band(0, 29, by="earlier", **far), [{}] * 2500 + band(1, 29, **far)], [3, 2]),
    ([[{}] * 99 + band(0, 29, temperature=256)], [6]),
    ([[{"temperature": 256}] * 99 + band(0, 30) + band(1, 29, temperature=256)], [6]),
    ([[{}] * 40 + band(0, 30)] + [[{}] * 40 + band(1, 12)] * 4, [0, 0, 0, 0, 6]),
    ([[{}] * 40 + band(k, 10) for k in range(3)], [6, 6, 0]),
    ([band(0, 300), [{}] * 2500 + band(1, 25, score=[14000, 0, 1])], [0, 2]),
    ([[{}] * 40 + band(0, 30) + band(1, 1, temperature=128), [{}] * 40 + band(2, 5)], [2, 0]),
    ([[{}] * 40 + band(0, 5) + band(1, 1, state="pending", score=None)], [5]),
):
    assert (found := groups(*asks, word="--close" if codes != [5] else "--brief"))[0] == codes, found
both = [{"prompt": [6, i]} | x for i in range(40) for x in (far, {"temperature": 256})] + [{"temperature": 256}] * 100
assert "a0, greedy: not passed" in (found := groups(both, [{}] * 900, word="--brief"))[1] and found[0] == [2, 2], found
assert groups(both[1::2], *(both[k : k + 40 : 2] + both[80:] for k in (0, 40)), both[80:])[0] == [0, 0, 2, 2]
assert groups(both[1:80:2], [{"prompt": x["prompt"]} for x in both[:80:2]])[0] == [0, 0]
brief = [{"prompt": x["prompt"], "reply": [3] * 40 + [7], "score": [9, 0, 1]} for x in both[:80:2]]
assert groups(both[1:80:2], brief[:20] + both[80:], brief[20:] + both[80:])[0] == [0, 0, 2]
pool, jobs = ThreadPoolExecutor(4), []
start = lambda *words, **keys: jobs.append(pool.submit(expect, *words, **keys))
for change in (
    text,
    nonce,
    heat,
    token,
    swap,
    score,
    bits,
    lent,
    weights,
    safeguard,
    flip("a/proof", 1),
    flip("a/proof", 10**5),
    flip("a/proof", -1),
    *[flip("a/layout", 4)] * (batches.Shape(thin).spans > 1),
    *(flip(f"keep/{stack}.{end}", -1) for stack in ask.STACKS for end in ("proof", "names")),
):
    start(1, "no no" + rest, change=change)
for change in flip("b/keep/weights.link", -1), flip("b/keep/safeguard.names", 9), unlinked:
    start(1, "missing missing no missing missing", change=change, only="b")
start(2, "yes yes" + rest, change=lambda home, folder, replies: (folder / "halt").write_text("why"))
start(1, "yes yes" + rest, change=lambda home, folder, replies: (folder / "halt").write_text("NO: the board's why"))
for change in share, long, climb, shut:
    start(1, "no yes" + rest, change=change)
start(2, "missing missing" + rest, change=gone)
start(2, "yes missing" + rest, change=short)
start(2, "yes missing" + rest, change=lambda home, folder, replies: replies[1].pop("proofs"))
start(1, "no no" + rest, change=link)
start(3, "", change=kit)
start(3, "", change=seal)
start(
    1,
    "no no" + rest,
    change=lambda home, folder, replies: (token(home, folder, replies), (home / "keep/sums").write_text("rooms 0\n")),
)
start(3, "", change=lambda home, folder, replies: edit(home / "pins", pins[3], "0" * 64))
start(
    3,
    "unchecked unchecked" + rest,
    change=lambda home, folder, replies: ((home / "keep/weights.names").write_bytes(bytes(64)), (home / "notes").unlink()),
)
[job.result() for job in jobs]
print("all as expected")
