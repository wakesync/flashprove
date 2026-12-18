# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""What keys say of their texts (spec/LANGUAGES.md, section 4). Texts are canonical, and go by their files' names: model, prove, constraints, par."""

import json
import re
import sys
from functools import cache
from pathlib import Path

from functions.ends.shape import Shape
from functions.versions import GENERATOR, VERSIONS
from own import handed, loads
from statement import guards, spec, specified
from statement.spec import Error, changed, digest, get, hashed
from statement.specified import FAULTS, ROOT


def judges(texts):
    """Those with keys of their own. Such a key has the one item alone."""
    return spec.of_kind(own, "Judge") if texts and len((own := spec.read(texts["constraints"])).items) > 1 else {}


def served(texts):
    """The constraints that batches prove."""
    return spec.canonical(spec.served(spec.read(texts["constraints"]))) if judges(texts) else texts["constraints"]


def named_keys(par):
    return {"" if (name := get(x, "name")) == "none" else name[1]: x for x in get(par, "keys")[1]}


def showing(par, *words, on=False):
    own = {*get(par, "shown")[1]} - {*words} | {*words * on}
    return changed(par, shown=("list", tuple(x for x in spec.SHOWN if x in own)))


def linked(par, most="none"):
    """With the proofs that a copy serves beside a twin, or without links."""
    return spec.canonical(changed(showing(spec.read(par), "roots", on=most != "none"), linked=most))


def key_file(texts, name):
    """What a key's programs name. Links move none."""
    par = spec.read(linked(texts["par"]))
    return "spec 3\n" + whole(texts) + spec.canonical(changed(par, keys=("list", (changed(named_keys(par)[name], name="none"),))))


def of_judge(texts, name, model):
    """The texts of this judge's key."""
    par = showing(spec.read(linked(texts["par"])), "places", "lengths", "program", "pairs")
    own = changed(get(par, "commitment"), **({} if model == texts["model"] else dict(circuit="search")))  # The sizes are for the served model.
    par = changed(showing(par, "places", on=True), commitment=own, keys=("list", (get(par, "judge_key"),)), judge_key="none", batching="whole")
    return {"model": model, "constraints": spec.canonical(spec.of_judge(spec.read(texts["constraints"]), name)), "par": spec.canonical(par)}


def commitment(texts):
    return f"commitment {digest(spec.shown(get(spec.read(texts['par']), 'commitment')))}, generator {GENERATOR}"


def states(texts, key=None):
    """For a program's first line."""
    own = dict(
        model=f"model, {commitment(texts)}, states {digest(texts['model'])}",
        safeguard=f"constraints, for {digest(texts['model'])}, {commitment(texts)}, states {digest(served(texts))}",
    )
    if key is not None:
        own |= {"reads": int(x) for x in re.findall(r"^  \w+ = Judge\(.*, max_input = (\d+)", served(texts), re.M)}
        own["states"] = hashed(key_file(texts, key).encode())
    return own


def whole(texts):
    return "".join(x for name, x in texts.items() if name != "par")


def digests(texts):
    """For the facts."""
    return dict(spec=[hashed(f"spec 3 whole\n{whole(texts)}".encode()), digest(texts["par"])], blocks={name: digest(x) for name, x in texts.items() if name != "par"})


def files(texts):
    """The digests of those that batches and commit programs rest on."""
    return sorted({*re.findall(r"(?<!model = )file\(0x(\w{64})\)", re.sub(r'"([^"\\]|\\.)*"', "", texts["model"] + served(texts)))})


def names(folder, of=""):
    return ["model", *["prove"] * Path(folder, f"{of}prove").exists(), "constraints", "par"]


def beside(folder, *more):
    """By digest, the files that the texts in this folder name."""
    return specified.named_files(map(folder.joinpath, names(folder)), more)


def inputs(folder, of=""):
    """The texts from which a plan or verifier key was made. A plan may have got its links since."""
    home = folder / ("record/" * (not (folder / "facts").exists()))
    found = {name: x.decode("latin1") for name in names(home, of) if (x := handed(home, of + name, spec.LARGEST)) is not None}
    if found and [*found] != names(home, of):
        raise Error(f"{folder} lacks some of its texts")
    if found and (folder / "0/twin.jsonl").exists() and "\n  linked = " not in found["par"]:
        from kit import serves

        own = get(spec.read(found["par"]), "commitment")
        found["par"] = linked(found["par"], min(get(own, "proofs"), serves(folder) // 100 * 100 if get(own, "toy") == "false" else 2**40))
    return found


def read(texts):
    """Spec and parameters."""
    *own, (par, _) = (x for text in texts.values() for x in spec.blocks(text))
    if specified.texts(s := spec.paired(*own), par) != texts:
        raise Error("the key's texts aren't canonical")
    return s, par


def queried(program):
    """The least work ahead of an opening."""
    bits, found = 0, set()
    for x in map(loads, filter(re.compile(r"work|open|commit|\\u").search, program.open())):
        op = x.get("op")
        found |= {bits} if op in ("open", "bitopen") else set()
        if op in ("work", "commit", "bitcommit", "foldcommit") or op != "buf" and "work" in x and x.get("n") != 0:
            bits = x.get("bits" if op == "work" else "work", 0)
    return min(found, default=0)


def header_of(program):
    return loads(program.open().readline(2**26))


def names_texts(program, texts, key=None):
    """A batch has both frames, and other programs have that of their stack."""
    own, header = states(texts, key), header_of(program)
    due = ("model", "safeguard") if key is not None else ["safeguard" if "guard" in program.name else "model"]
    laid = all(re.fullmatch(re.escape(own[x]) + ", laid as [0-9a-f]{64}", header.get(x, "")) for x in due)
    return laid and all(header.get(x) == own.get(x) for x in ("states", "reads"))


def programs(folder):
    """By key, its batch programs and the file that they name. The folder is a plan, or a verifier key with facts."""
    if facts := loads(handed(folder, "facts", 2**20) or "{}"):
        if odd := [x.name for x in folder.iterdir() if x.is_symlink() or not (x.is_file() and re.fullmatch(r"[\w.-]+", x.name, re.A)) or x.stat().st_size >> 31]:
            raise Error(f"a verifier key has plain files alone, and not {ascii(odd[0])}")
        for name in facts.get("rooms") or [""]:
            if not re.fullmatch(r"[\w-]*", name):
                raise Error(f"a key is named {ascii(name)}")
            totals = filter(Path.is_file, {folder / f"{(ahead := f'{name}.' * bool(name))}total.thin", folder / "total.thin"})
            yield from ((name, x, folder / f"{ahead}spec") for x in (folder / f"{ahead}proof.thin", *totals))
    else:
        from plan.moves import kernel

        for name in kernel.batches(folder):
            if not (name.isdigit() or name == "own"):
                own = folder / name / "proof.jsonl"
                yield re.sub(r"/?other$|-total$", "", name), kernel.shown(own), Path(f"{own}.spec")


def takes(program, s, par, key):
    """Whether the program takes the requests of this key."""
    shape, header, model, own = Shape(program), header_of(program), s.families[0].fields, get(par, "commitment")
    yield "cards", int(header["cards"]), get(own, "cards")
    yield "toy", str(header["toy"] is True).lower(), get(own, "toy")
    yield "work", queried(program), get(par, "work")
    yield "batching", "shared" if shape.spans > 1 else "whole", get(par, "batching")
    yield "length", shape.length() - header.get("shut", 0), get(key, "length")
    yield "slots", shape.slots, get(key, "slots")
    yield "vocab", shape.vocabulary, get(model, "vocab")
    yield "start_token", "any" if shape.start is None else shape.start, spec.start(s)
    yield "listed scores", header["listed"], spec.listed(s.blocks)
    if shape.judge:
        own = guards.judging(*s.blocks)
        yield "the judge", re.findall(r", (?:question|clear|judge) (\d+)", header["guards"]), [str(own[x]) for x in ("question", "clear", "judge")]
    else:
        yield "bits", shape.bits, guards.revealed(s)
        yield "rows of question and prompt", [shape.extra, shape.ahead], guards.lengths(s)


def held(folder, texts):
    """Spec and parameters, if the first lines of all programs name these texts. Only deriving again or Lean's keep shows what the programs prove."""
    if not texts:
        raise Error("these keys weren't made from a spec")
    (s, par), found = read(texts), [*programs(folder)]
    if {name for name, *_ in found} != (keys := named_keys(par)).keys():
        raise Error("the parameters have other keys")
    for name, program, file in found:
        if handed(file.parent, file.name, 4 * spec.LARGEST) != key_file(texts, name).encode() or not names_texts(program, texts, name):
            raise Error(f"{program} names other texts")
        if odd := [x for x in takes(program, s, par, keys[name]) if x[1] != x[2]]:
            raise Error("{}: {!a:.99}, where the texts have {!a:.99}".format(*odd[0]))
    once = (x for at in ("*", "0/") for name in ("ranges", "link", "guard", "guard-link") for end in ("thin", "jsonl") for x in folder.glob(f"{at}{name}.{end}"))
    once = [x for x in once if not re.search("judge-|root", x.name)]
    headers = [header_of(x) for x in (*(x[1] for x in found), *once)]
    if not all(names_texts(x, texts) for x in once) or any(len({x.get(key) or None for x in headers} - {None}) > 1 for key in ("model", "safeguard", "form")):
        raise Error("the keys are for different commitments")
    return s, par


def bound(folder):
    """The same for a client, whose tree must have these rules."""
    from functions.ends import facts

    s, par = held(folder := Path(folder), texts := inputs(folder))
    for name, program, _ in programs(folder):
        header = header_of(program)
        versions = re.findall(r"([a-z]+) (\d+)", " ".join(re.findall(r", rules ([a-z\d ]+)", f"{header['form']},{header.get('guards')}")))
        if ", rules " not in header["form"] or any(VERSIONS.get(x) != int(n) for x, n in [*versions, ("score", header["score"])]):
            raise Error("the key has other rules than this tree")
        if (folder / "facts").exists():
            told = loads(handed(folder, f"{(ahead := f'{name}.' * bool(name))}facts", 2**20))
            if odd := [key for key, x in facts.derived(folder, ahead, texts).items() if told.get(key) != x]:
                raise Error(f"{ahead}facts doesn't follow from the program and its texts: {odd}")
            if ("rooted" in told) != (get(par, "linked") != "none"):
                raise Error("the parameters say otherwise whether the key has links")
    return s, par


def write(texts, plan, folder):
    """Lays the files that programs name beside them, and ends unless they do. Links come later."""
    try:
        for name, _, file in programs(plan):
            file.write_text(key_file(texts, name))
        (home := plan / "0/tapes").mkdir(parents=True, exist_ok=True)
        for name in files(texts):
            if hashed(file := handed(folder, name, 2**28) or b"") != name:
                raise Error(f"the file {name} is missing in {folder}, or has another digest")
            (home / name).write_bytes(file)
        held(plan, texts)
    except FAULTS as why:
        sys.exit(f"No keys: {spec.said(why)}")


@cache
def filed(plan):
    """What a verifier key holds, by name: the texts from which the plan was made."""
    try:
        if own := inputs(plan):
            held(plan, own)
        else:
            print("The prover key has no spec.")
        return own
    except FAULTS as why:
        sys.exit(f"No key: {spec.said(why)}")


def derived(plan):
    """Whether the plan's record follows from its texts."""
    from kit import shown
    from record import CLASS, read_model
    from run.published import meant

    model, own = read_model(plan / "record"), lambda record: [x for x in meant(record) if x[0] not in ("moves", "plans")]
    laid = {name: x for key, name in dict(frame="class.json", settings="record/settings.json").items() if type(x := model.get(key)) is dict}
    told = shown(model | {"frame": CLASS if "frame" in model else None}, plan)
    return own(told) == own((plan / "record/record.json").read_text()) and all(loads(handed(plan, name)) == loads(json.dumps(x)) for name, x in laid.items())


def holds(folder, *paths, beside=()):
    """Spec and parameters of the plan or key, with the files beside these texts. It ends unless it has them."""
    try:
        s, par = bound(folder := Path(folder))
        known, (own, given) = specified.texts(s, par), specified.given(*paths, whole=False, beside=[*beside, folder / "record"])
        given = specified.texts(own, given)
        if odd := [x for x in given if given[x] != known.get(x)]:
            raise Error(f"the key has another text as its {min(odd)} (fp spec prints it)")
        if (folder / "record").exists() and spec.setting(par, "toy") != "true" and not derived(folder):
            raise Error("the key's record doesn't follow from its texts")
        home = folder / ("record/" * (not (folder / "facts").exists()))
        more = specified.named_files(map(home.joinpath, known), [*beside, *(Path(x).absolute().parent for x in paths)])
        return specified.with_files(s._replace(files=own.files), more), par
    except FAULTS as why:
        sys.exit(f"NO: {spec.said(why)}")


def is_listed(folder):
    from run.rooms import kit_sum

    return kit_sum(folder) in (ROOT / "client/kits.txt").read_text().split()


def kept(folder):
    """Whether Lean has kept the programs here. A verifier key must be made here too."""
    from run.lean import CACHE, made, rooms, unkept

    if not (folder / "facts").exists():
        return not unkept(folder, "bare")
    notes = [CACHE / "lean" / hashed(x.read_bytes()) / "own.json" for x in folder.glob("*proof.thin")]
    told = [loads(x.read_text()) if x.exists() else {} for x in notes]
    return (made() / rooms.kit_sum(folder)).exists() and all("kept" in x and "take" not in x and x.get("text") is not False for x in told)


def standing(folder, strict=False):
    """Whether clients know this key."""
    listed = (whole := handed(folder := Path(folder), "facts", 2**20)) and is_listed(folder)
    if strict and not (listed or kept(folder)):
        raise Error("the key names the spec, but Lean hasn't kept its programs with it (run/lean.py keep)")
    if not whole:
        return "This is a prover key, and no verifier key."
    return "client/kits.txt lists this key." if listed else "client/kits.txt doesn't list this key, so only Lean's keep shows what its programs prove, and security is only its maker's target."


def told(folder, beside):
    own, home = specified.texts(*bound(folder)), folder / ("record/" * (not (folder / "facts").exists()))
    s = specified.load(home / "model", beside=[*beside, folder.resolve().parent, ROOT / "examples"])
    s.written and print("# With its constants:", *spec.full(s).splitlines(), sep="\n# ")
    [print(f"# The file 0x{x} is missing; --files names its folder, such as PUBLIC/record.") for x in spec.files_in(s) - s.files.keys()]
    print(*own.values(), *(f"# {name} {digest(x)}" for name, x in own.items()), f"# spec {digests(own)['spec'][0]}", f"# {standing(folder)}", sep="\n")
