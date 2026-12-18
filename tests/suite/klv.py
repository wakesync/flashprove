# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lean's verifier takes honest files, refuses changed ones, and draws each challenge from all that was sent ahead.

    python3 tests/suite/klv.py DIR VK COMMITMENTS FOLDER LEAN [PART ...]

VK, COMMITMENTS and FOLDER are as for check.py, with whole lines in FOLDER/receipts; or HOME/kit, HOME/pins and a batch's folder in an answer. LEAN is a prover key of one program, which is then kept here, or a folder as for check.py --lean.
KL names Lean's programs; a toy's key goes to klt, which runs klv's steps at any error. PART is keep, seal, commit, batch, lines, twin or bond (the texts of a twin). EACH sets the changes for each kind of bytes (2), SEED their places, MOST the bits of a work that is done anew (16), JOBS the calls at a time.
"""

import json
import os
import random
import re
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import accumulate, count
from multiprocessing import get_context
from pathlib import Path

sys.path[:0] = str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[2])
import own
from functions.ends.shape import Shape
from plan.moves import kernel
from run.seeds import seed
from walk import P, Walk, name_of, plain, string

len(sys.argv) > 5 and os.environ.get("KL") or own.usage(__doc__)
(work, kit, ids, given, lean), parts = (Path(x).resolve() for x in sys.argv[1:6]), sys.argv[6:]
KL, (EACH, MOST, JOBS) = Path(os.environ["KL"]), (int(os.environ.get(*x)) for x in dict(EACH=2, MOST=16, JOBS=4).items())
own.begun(work)
draw, pool, names, tally, wrong = random.Random(os.environ.get("SEED", 0)), ThreadPoolExecutor(JOBS), count(), defaultdict(Counter), []
room = (given / "room").read_text().strip() + "." if (given / "room").exists() else min(kit.glob("*proof.thin")).name[:-10]
batch = kit / f"{room}{'total' if (given / 'total').exists() else 'proof'}.thin"
toy = json.loads(next(batch.open()))["toy"]
tool = "klt" if toy else "klv"
digest = lambda path: plain(path.read_bytes()).hex()
LAST = "another last nonce, which leaves the proof true"
pinned = lambda *words, by="klt": subprocess.check_output([KL / by, "pin", *words], text=True).split()[-1]
wanted = lambda part: part in (parts or [part])


def ask(program, *words, **keys):
    """Bytes are laid in files, and None names a new one; the word [key] stands for such a file. Gives the verdict, what was printed, and the challenges of each proof."""
    laid = {key: work / f"{key}.{os.getpid()}.{next(names)}" for key, x in keys.items() if type(x) in (bytes, type(None))}
    [path.write_bytes(keys[key]) for key, path in laid.items() if keys[key] is not None]
    words = [laid[x[0]] if type(x) is list else x for x in words] + [f"{key}={x}" for key, x in (keys | laid).items() if [key] not in words]
    threads = {"LEAN_NUM_THREADS": str(-(-len(os.sched_getaffinity(0)) // JOBS)), "LEAN_ABORT_ON_PANIC": "1"}
    done = subprocess.run([KL / program, *words, "-v"], env=os.environ | threads, capture_output=True, text=True)
    [path.unlink(missing_ok=True) for path in laid.values()]
    last = done.stdout.strip().rpartition("\n")[2].removeprefix("TOY ")
    said = "yes" if done.returncode in (0, 2, 4, 5) else "no" if done.returncode == 1 and re.match("NO|0 YES", last) else "none"
    return said, "".join(re.findall(r"(?m)^.*: (?:yes|no)\n", done.stderr)) + done.stdout, [re.findall(r"(?m)^draw .*", x) for x in re.split(r"(?m)^(?=draw 0 )", done.stderr)[1:]]


def note(part, kind, want, said, why=""):
    tally[part, kind][said] += 1
    if said != want or why:
        wrong.append(f"{'false accept' if said == 'yes' != want else 'FAILS'}: {part}, {kind}: {said} {why}")


def made(part, program, *words, **keys):
    """An honest call that writes the file of this name."""
    said, printed, _ = ask(program, *words, **keys)
    note(part, "honest", "yes", said)
    said == "yes" or sys.exit(f"FAILS: {part} refuses honest files\n{printed[-400:]}")
    return work / part, digest(work / part)


def flipped(x, at=None, bit=0):
    return x[: (at := draw.randrange(len(x)) if at is None else at)] + bytes([x[at] ^ (bit or 1 << draw.randrange(8))]) + x[at + 1 :]


def refused(part, cases):
    """cases has kind, program, words and keys."""
    for (kind, *_), (said, *_) in zip(cases, pool.map(lambda x: ask(x[1], *x[2], **x[3]), cases)):
        note(part, kind, "no", said)


def rewritten(part, read, call, **keys):
    """One digit or bit of a text is changed, under a new pin. What proofs hash first must name schedules and tapes."""

    def one(x):
        subprocess.run(["cp", "-rs", lean, copy := work / f"plan.{next(names)}"], check=True)
        (path := copy / x.relative_to(lean)).unlink()
        path.write_bytes(flipped(x.read_bytes(), places[x], 1))
        said, printed, _ = ask(*call(copy), **keys)
        free = x.suffix not in (".laid", ".spec") and "schedule: " in printed  # The kernel comes behind that test.
        note(part, "tape" if "tapes" in x.parts else x.name, "no", said, "not bound" * bool(free))

    read = [*read, *(y for x in read for y in x.parent.glob(f"{x.name}.*") if y.suffix in (".ends", ".guard", ".index", ".keyed", ".tie") and y.stat().st_size > 2 and ".real" not in y.name)]
    places = {}
    for x, old in zip(read, map(Path.read_bytes, read)):  # Layouts are bound as read, and have words without force.
        at = old.index(b"+ leaf") if x.suffix == ".laid" else draw.randrange(len(old) * 3 // 4)
        places[x] = at + ("tapes" not in x.parts and re.search(rb"(?<![_a-z])[0-9]|[0-9]{2}", old[at:]).start())
    [*pool.map(one, read)]


def fits(line, seed):
    counts, coins = map(json.loads, re.findall(r"\[.*?\]", line))
    return coins == [2 + (n and string(seed, end - n)) % (P - 2) for n, end in zip(counts, accumulate(counts))]


def tried(part, walk, key, place, program, *words, **keys):
    """The proof goes in as key, and is the call's proof number place."""
    said, _, drawn = ask(program, *words, **keys, **{key: walk.proof})
    honest = drawn[place]
    alike = len(honest) == len(walk.seeds) and all(map(fits, honest, walk.seeds)) and not fits(honest[0], walk.seeds[1])
    note(part, "honest", "yes", said, "the challenges aren't the walk's" * (not alike))
    tally[part, "honest"]["challenges"] += len(honest)
    kinds = defaultdict(list)
    for i, step in enumerate(walk.steps):
        step[1] and kinds[step[1]].append(i)
        0 < step[4] <= MOST and kinds[LAST if step[3] == len(walk.proof) else "another nonce"].append(i)
    cases = [
        (kind, i, draw.randrange(*walk.steps[i][2:4]), 0 if kind.startswith("another") else 1 if kind in ("option", "attempt") and not turn else 1 << draw.randrange(8))
        for kind, all in kinds.items()
        for turn, i in enumerate([all[0], all[-1], *draw.choices(all, k=EACH)][: 1 if kind == LAST else EACH])
    ]
    global one

    def one(case):
        kind, i, at, bit = case
        proof, seeds = walk.changed(i, at, bit, MOST)
        said, _, drawn = ask(program, *words, **keys, **{key: proof})
        now, ahead = drawn[place] if drawn[place:] else [], walk.steps[i][7]
        same = sum(x == y and "[]" not in x for x, y in zip(now[ahead:], honest[ahead:]))
        moved = now[:ahead] == honest[:ahead] and len(now[ahead:]) >= len(seeds) and all(map(fits, now[ahead:], seeds))
        stays = same and kind != "head, to be sent again"  # It must equal a message.
        return kind, said, f"byte {at}: " * bool(stays or not moved) + "challenges stay " * bool(stays) + "not the walk's" * (not moved), len(seeds)

    with get_context("fork").Pool(JOBS) as forks:
        for kind, said, why, n in forks.map(one, cases, 1):
            note(part, kind, "yes" if kind == LAST else "no", said, why)
            tally[part, kind]["challenges"] += n
    cut = {"empty": b"", "short": walk.proof[:-1], "long": walk.proof + bytes(16), "half": walk.proof[: len(walk.proof) // 2]}
    refused(part, [(kind, program, words, keys | {key: x}) for kind, x in cut.items()])
    return honest


def answered():
    """Whole lines from a home's asks and the replies to them."""
    for replies in given.parent.parent.rglob("replies"):
        for asked in kit.parent.glob(f"asked/*.{replies.parent.name}"):
            for x, y in zip(map(json.loads, asked.open()), map(json.loads, replies.open())):
                if [z["batch"] for z in y.get("proofs", [])] == [given.name]:
                    yield x | y["proofs"][0] | dict(reply=y["reply"], seed=seed(ids.get("root", id), x, y["share"], x["prompt"]))


file = lambda name: next(filter(Path.exists, (given / "keep" / name, kit.parent / "keep" / name)), None)
frames = json.loads(next((kit / "ranges.thin").open()))["model"].encode()
ids = {dict(model="weights", safeguards="safeguard").get(key, key): x for key, x in json.loads(ids.read_text()).items()}
id, gid = ids.get("weights", name_of(frames, file("weights.proof").read_bytes()).hex()), ids["safeguard"]
other = lambda name: flipped(bytes.fromhex(name)).hex()
spec = kit / f"{room}spec"

if (lean / "proof.jsonl.moves").exists():
    text, *texts = kernel.words(lean)
    texts += [f"proofs={KL}/certificates", f"pin={(pin := pinned(text, *texts))}"] * (not toy)
    bare, sum_ = made("keep", tool, "keep", text, work / "keep", *texts)
    seals = dict(seal=batch.with_suffix(".seal"), oseal=kit / "ranges.seal", gseal=kit / "guard.seal")
    words = lambda out: ("seal", bare, ["seal"], out, f"kept={sum_}")
    seals = {key: x.read_bytes() for key, x in seals.items()}
    kept = made("seal", tool, *words(work / "seal"), **seals)
    if wanted("seal"):
        places = lambda x: dict(root=(0, 32), sample=(32, 64), answers=(64, len(x)))
        cases = [(f"{key} {kind}", {key: flipped(x, draw.randrange(*at))}) for key, x in seals.items() for kind, at in places(x).items() for _ in range(EACH)]
        cases += [("crossed", dict(oseal=seals["gseal"], gseal=seals["oseal"])), ("short", dict(seal=seals["seal"][:-16]))]
        refused("seal", [(kind, tool, words(["out"]), seals | x | {"out": None}) for kind, x in cases])
    if wanted("keep") and not toy:
        refused("keep", [("another pin", tool, ("keep", text, ["out"], *texts[:-1]), dict(out=None, pin=other(pin)))])
        again = lambda text, *more: (tool, "keep", text, ["out"], *more, texts[-2], f"pin={pinned(text, *more)}")
        rewritten("keep", [*filter(Path.is_file, kernel.texts(lean).values())], lambda copy: again(*kernel.words(copy)), out=None)
    twin = None

    def keeping(plan, out):
        (text, *texts), (bond, *more) = kernel.words(plan), kernel.apart(plan)["twin"]
        pins = f"pin={pinned(text, *texts)}", f"b.pin={pinned('twin', bond, *texts, *more, by='klo')}", *(f"{x}proofs={KL}/certificates" for x in ("", "b."))
        return "klo", "toy" if toy else "keep", "twin", text, bond, out, *texts, *more, *pins * (not toy)

    if (wanted("twin") or wanted("bond")) and file("twin.proof"):
        twin = made("keep twin", *keeping(lean, work / "keep twin"))
        read = [*map(kernel.texts(lean).get, ("once", "link", "tape3")), *(Path(str(x).rpartition("=")[2]) for x in kernel.apart(lean)["twin"])]
        toy or wanted("bond") and rewritten("keep twin", read, lambda copy: keeping(copy, ["out"]), out=None)
        twin = made("seal twin", "klo", "seal", twin[0], kit / "ranges.seal", work / "seal twin", kept=twin[1])
else:
    facts = json.loads((kit / f"{room}facts").read_text())
    home = lean / facts["program" if batch.name.endswith("proof.thin") else "total"]
    kept = (home / "kept").exists() and (home / "kept", digest(home / "kept"))
    twin = next(((x, digest(x)) for x in lean.glob("*/twin*") if x.name in ("twin", "twin.small")), None)
if kept:
    part = made("split", tool, "split", kept[0], work / "base", work / "split", kept=kept[1])
    base = work / "base"
else:
    part, base = (home / "own", digest(home / "own")), next(x for x in lean.glob("*/*") if x.name in ("base", "small"))
on = base, f"kept={digest(base)}"

heads, once = {}, {}
for stack, g, name, first, later in ("weights", "", id, "ranges", "link"), ("safeguard", "g", gid, "guard", "guard-link"):
    proof, told, link = (x and x.read_bytes() for x in map(file, (f"{stack}.proof", f"{stack}.names", f"{stack}.link")))
    heads[stack] = link or proof, told
    files = {"weights": proof, "names": told} | ({"linked": link} if link else {})
    once |= {g + key: x for key, x in files.items()}
    if wanted("commit"):
        keys = files | {g + "id": name, "hold": None}
        for place, (key, program) in enumerate([("weights", first), ("linked", later)][: len(files) - 1]):
            tried(f"{stack} {program}", Walk(kit / f"{program}.thin", files[key]), key, place, tool, "commit", *on, **{k: x for k, x in keys.items() if k != key})
        cases = [("commitment", {g + "id": other(name)}), ("copy's number", {"names": flipped(told, 0)}), ("copy's root", {"names": flipped(told, 20)})]
        cases += [("names' length", {"names": x}) for x in (told[:-1], told + bytes(1))]
        cases += [("proof as link", {"linked": proof}), *[("link as proof", {"weights": link})] * bool(link)]
        refused(f"{stack} {first}", [(kind, tool, ("commit", *on), keys | x) for kind, x in cases])
crossed = {("g" + key).removeprefix("gg"): x for key, x in once.items()}
wanted("commit") and refused("both", [("crossed", tool, ("pair", *on), crossed | dict(id=gid, gid=id, hold=None))])

if (given / "proof").exists() and (wanted("batch") or wanted("lines")):
    held = made("hold", tool, "pair", *on, id=id, gid=gid, hold=work / "hold", **once)
    held = made("join", tool, "join", part[0], held[0], work / "join", own=part[1], held=held[1], id=id, gid=gid)
    layout = {"packed": x.read_bytes() for x in given.glob("layout") if x.stat().st_size}
    call = "pair", held[0], f"held={held[1]}", f"id={id}", f"gid={gid}", *[f"spec={spec}"] * spec.exists()
    lines = sorted(map(json.loads, (given / "receipts").open()) if (given / "receipts").exists() else answered(), key=lambda r: len(r["prompt"] + r["reply"]))
    joined = lambda rows: "".join(json.dumps(r) + "\n" for r in rows).encode()
    sides = dict(receipts=("number", "score", "receipt", "bits", "opening"), requests=("number", "prompt", "reply", "seed", "temperature"))
    both = lambda rows: {side: joined({key: r[key] for key in keys} for r in rows) for side, keys in sides.items()}
if (given / "proof").exists() and wanted("batch"):
    honest = tried("batch", Walk(batch, (given / "proof").read_bytes(), heads, *layout.values()), "batch", 0, tool, *call, **layout, **both(lines[:1]))
    for x in layout.values():  # Spans that stand alone fit any layout.
        entries, spans = memoryview(x).cast("I").tolist(), Shape(batch).spans
        at = max(j for j, y in enumerate(entries) if j % spans == spans - 1 and (y != spans - 1 or entries[j - 1] != y))
        entries[at] = spans - 1 if entries[at] != spans - 1 else entries[at - 1]
        said, _, drawn = ask(tool, *call, batch=given / "proof", packed=b"".join(y.to_bytes(4, "little") for y in entries), **both(lines[:1]))
        note("batch", "another layout", "no", said, "challenges stay" * (drawn[0][0] == honest[0]))


def changes(r, next_):
    prompt, reply, m = r["prompt"], r["reply"], len(r["reply"])
    bent = lambda x, at: x[:at] + [x[at] ^ 1] + x[at + 1 :]
    scores = {(min(2816 * m, (m + 128) * a), b, e) for a in (0, 4, 8, 16, 32, 64, 2816) for b in (0, 1 + m // 1024, m) for e in (0, 1)}
    cases = [("score", {"score": x}) for x in scores - {tuple(r["score"])}]
    cases += [(key, {key: bent(r[key], at)}) for key in ("prompt", "reply") for at in {0, len(r[key]) - 1, draw.randrange(len(r[key]))}]
    cases += [("length", {key: x}) for key in ("prompt", "reply") for x in (r[key][:-1], r[key][1:], r[key] + [0], r[key] + r[key][-1:])]
    cases += [("reply's start", dict(prompt=prompt + reply[:1], reply=reply[1:])), ("reply's start", dict(prompt=prompt[:-1], reply=prompt[-1:] + reply))]
    cases += [("token + 2^32", {key: r[key][:-1] + [r[key][-1] + 2**32]}) for key in ("prompt", "reply")]
    cases += [("temperature", {"temperature": x}) for x in {0, 1, 255, 256, 320, r["temperature"] + 2**32} - {r["temperature"]}]
    cases += [("bits", {"bits": r["bits"] ^ 1 << i}) for i in range(20)] + [("bits", {"bits": r["bits"] + P})]
    for key in "seed", "receipt", "opening":
        x = bytes.fromhex(r[key])
        cases += [(key, {key: flipped(x, at).hex()}) for at in range(len(x)) if at < 5 or draw.randrange(16) < EACH]
        cases += [(key, {key: y.hex()}) for y in (x[:-1], x + bytes(1)) if key != "seed"]
    cases.append(("number", {"number": r["number"] + 2**16}))
    if next_ != r:
        cases += [("another's " + keys[0], {key: next_[key] for key in keys}) for keys in (("receipt",), ("opening", "bits"), ("receipt", "opening", "bits"))]
    return cases


if (given / "proof").exists() and wanted("lines"):  # A call changes each of its lines, whose numbers must differ.
    some = lines[:8]
    seen = [Counter() for _ in some]
    own_ = [[x for x in changes(r, some[i - 1]) if seen[i].update(x[:1]) or seen[i][x[0]] % len(some) == i] for i, r in enumerate(some)]
    calls = [[("honest", r) for r in some]] + [[(x[k][0], r | x[k][1]) for r, x in zip(some, own_) if k < len(x)] for k in range(max(map(len, own_)))]
    for rows, printed in zip(calls, pool.map(lambda y: ask(tool, *call, batch=given / "proof", **layout, **both([r for _, r in y]))[1], calls)):
        said = re.findall(r"(?m)^(?:TOY )?(?:slot|request on line) \d+: (YES|NO)", printed)
        for (kind, _), x in zip(rows, said + ["none"] * len(rows)):
            note("lines", kind, "yes" if kind == "honest" else "no", x.lower())
    cases = changes(r := lines[0], r)
    slot = {"number": int.from_bytes(bytes.fromhex(r["opening"][:8]), "little"), "bits": r["bits"], "opening": r["opening"]}
    alone = lambda x: dict(batch=given / "proof", committed=joined([slot | x])) | layout
    note("without texts", "honest", "yes", ask(tool, *call, **alone({}))[0])
    cases = [(kind, x) for kind, x in cases if kind in ("bits", "opening")]
    cases = draw.sample(cases, 4 * EACH) + [("slot", {"number": slot["number"] ^ 1}), ("commitment", {"commitment": other(r["opening"][8:72])})]
    refused("without texts", [(kind, tool, call, alone(x)) for kind, x in cases])

if wanted("twin") and twin and file("twin.proof"):
    files = dict(weights="weights.proof", names="twin.names", gweights="root.proof", gnames="root.names", glinked="root.link", batch="twin.proof", receipts="twin.receipt")
    files = {key: file(x).read_bytes() for key, x in files.items() if file(x)}
    keys, call = files | dict(root=ids["root"], own=id), ("kept", twin[0], f"kept={twin[1]}")
    heads = dict(weights=(files["weights"], files["names"]), safeguard=(files.get("glinked", files["gweights"]), files["gnames"]))
    for place, (key, program) in enumerate(x for x in dict(gweights="root", glinked="root-link", batch="twin").items() if x[0] in files):
        tried(program, Walk(kit / f"{program}.thin", files[key], heads), key, place + 1, "klo", *call, **{k: x for k, x in keys.items() if k != key})
    line = json.loads(files["receipts"])
    cases = [(key, {key: other(keys[key])}) for key in ("root", "own")] + [(key, {key: flipped(files[key])}) for key in ("weights", "names", "gnames")]
    cases += [(key, {"receipts": json.dumps(line | {key: flipped(bytes.fromhex(line[key])).hex()}).encode()}) for key in ("receipt", "opening", "seed") * EACH]
    refused("twin", [(kind, "klo", call, keys | x) for kind, x in cases])

for (part, kind), x in tally.items():
    print(f"{part}, {kind}:", *(f"{n} {word}" for word, n in x.items() if n))
whole = lambda honest: sum((x for key, x in tally.items() if (key[1] in ("honest", LAST)) == honest), Counter())
a, b = whole(True), whole(False)
print(*wrong, sep="\n")
print(f"{tool}: true {a['yes']} accepted, {a['no'] + a['none']} not; changed {b['no']} refused, {b['yes']} accepted, {b['none']} without a verdict; challenges compared {a['challenges']} and, behind changes, {b['challenges']}")
sys.exit(4 if b["yes"] else 1 if wrong else print("ok"))
