# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""Model, constraints and protocol parameters as input (spec/LANGUAGES.md).

python3 -m statement.specified check FILE ... [--key KEY] [--unkept]    whether a model, constraints and parameters, or some of these, can be proved, and whether the key names them
python3 -m statement.specified print|digest FILE ...          their canonical forms or digests
python3 -m statement.specified full MODEL [DIR]               the model with its constants put in; DIR gets long arrays as files
python3 -m statement.specified fits MEMBER MODEL              whether the first model is a member of the second
python3 -m statement.specified spec KEY                       the texts of a verifier or prover key
python3 -m statement.specified lower FILE ... OUT             writes the spec for a source, which may have real numbers
    [--numerics NAME] [--context N] [--like CLASS] [--settings DIR] [--variant 1|2]    see spec/MODELS.md, section 6
python3 -m statement.specified record FILE ...                the planner's record
Files that a text names lie beside it, or in the folder behind --files.
"""

import json
import subprocess
import sys
from itertools import chain
from pathlib import Path
from tempfile import TemporaryDirectory

from own import No, begun, handed, sheltered, usage
from statement import constants, schemes, spec
from statement.spec import Error, get, kind, of_kind

ROOT = Path(__file__).resolve().parent.parent


def blocks(path, loose=False):
    (path := Path(path).absolute()).is_file() or usage(f"{path} is no file")
    return spec.blocks(handed(path.parent.resolve(), path.name, spec.LARGEST).decode("latin1"), loose)


def load(path, names=False, member=False, beside=()):
    """A model, with its files. A member may be a source."""
    if (found := blocks(path, member))[0][1].name != "model":
        raise Error(f"{path} is no model")
    own = spec.paired(*found)._replace(blocks=())
    own = with_files(own, named_files([path], beside))
    return (own, found[0][1].families) if names else own


def given(*paths, whole=True, loose=False, beside=()):
    """The Spec with its variant, constraints and files, and the parameters. Constraints alone come in a Spec without families."""
    found = [x for path in paths for x in blocks(path, loose)]
    models, pars = ([x for x in found if x[1].name == name] for name in ("model", "par"))
    rules = [x for x in found if x[1].name == "constraints"]
    if models[1:] or rules[1:] or pars[1:] or whole and not (models and rules and pars):
        raise Error("one model, one block of constraints and one of protocol parameters are due")
    rest = [x for x in found if x[1].name in ("prove", "constraints")]
    if rest != rules and not models:
        raise Error("the line prove is read beside its model")
    s = spec.paired(*models, *rest) if models else spec.Spec([], False, blocks=tuple(x for x, _ in rules))
    models and (pars or rest) and spec.proved(s)
    return with_files(s, named_files(paths, beside)), pars[0][0] if pars else None


def named_files(paths, beside=()):
    """By digest, the files that the texts name, as far as they lie beside them, in files/ there or in further folders. A judge's model gets its canonical form."""
    found = {}
    for path in (Path(x).absolute() for x in paths):
        own = blocks(path, True)
        judges = {get(x, "model")[1] for x in of_kind([x for x, told in own if told.name == "constraints"], "Judge").values()}
        for digest, name in own[0][1].files.items():
            places = ((Path(x).resolve(), y) for x in (path.parent, *beside) for y in (name, digest, f"files/{digest}"))
            loose = ((x.parent, x.name) for y in beside for x in Path(y).resolve().glob("*constants") if spec.hashed(handed(x.parent, x.name, 2**28)) == digest)
            if at := next((x for x in chain(places, loose) if Path(*x).is_file()), None):
                found[digest] = file = handed(*at, 2**28)
                if digest in judges:
                    found |= named_files([Path(*at)], [path.parent, *beside]) | {digest: spec.canonical(own := spec.read(file.decode("latin1"))).encode()}
                if (type(own) is spec.Spec and spec.digest(own) if digest in judges else spec.hashed(file)) != digest:
                    raise Error(f"the file {name} has another digest than the text names")
                if own.families[0].variants if digest in judges else file[:6] == b"spec 3":
                    raise Error(f"the file {name} isn't offered: a judge has no variants, and a tokenizer doesn't start like a spec")
    return found


def with_files(s, files):
    """Arrays are read, a tokenizer stays in bytes, and a judge's model is a Spec."""
    names = lambda *some: {y[1] for x in some for y in spec.parts(x) if kind(y) == "file"} & files.keys()
    tables = {*map(constants.named, s.families)}
    found = {x: (constants.read if x in tables else spec.unfiled)(files[x]) for x in names(*(y for m in s.families for y in (m.fields, *m.once.values())))}
    found |= {x: files[x] for x in names(*(g.tokenizer for g in s.blocks))}
    found |= {x: with_files(spec.read(files[x].decode()), files) for x in names(*of_kind(s.blocks, "Judge").values())}
    return spec.filled(s._replace(files=s.files | found))


def texts(s, *par):
    return spec.texts(s) | {"par": spec.canonical(x) for x in par if x}


def complete(s):
    if missing := schemes.missing(s):
        usage(f"MISSING: the file 0x{missing[0]}; --files names its folder, such as PUBLIC/record, or DIR/spec of ./fp convert.")


def read_by_lean(s, par, files):
    """As index does, if Lean's programs are built."""
    from run.lean import BUILT

    with TemporaryDirectory() as folder:
        own = texts(s, par)
        [Path(folder, name).write_bytes(x) for name, x in (files | {key: x.encode() for key, x in own.items()}).items()]
        paths = [Path(folder, x) for x in own]
        for words in (("check", *paths), ("walk", *paths[:-1])) * (BUILT / "kld").exists():
            if (said := subprocess.run([BUILT / "kld", *words], capture_output=True, text=True)).returncode:
                raise Error(f"Lean's reader says {ascii(said.stdout + said.stderr)}")


def checked(paths, key, strict=True, beside=()):
    from statement import derive, keys, limits

    s, par = keys.holds(key, *paths, beside=beside) if key else given(*paths, whole=False, beside=beside)
    toy = par and spec.setting(par, "toy") == "true"
    key and print(keys.standing(key, strict and not toy))
    [*map(print, schemes.check(s, toy, lenient=True))]
    if not s.families:
        limits.meet(limits.formed(s))
        return print("yes: well formed. Ranges are checked beside a model.")
    complete(s)
    variants = len(s.families[0].variants) * (not s.prove)
    for own in [spec.picked(s, i + 1) for i in range(variants)] or [s]:
        limits.meet(limits.sized(own, limits.road(own))) if variants else limits.on_text(own, par)
        toy and derive.is_framed(s) or (derive.derive(own, par) if par else limits.check(derive.model(own)[0]))
    par and s.blocks and strict and not (toy or key or variants) and read_by_lean(s, par, named_files(paths, beside))
    [*map(print, () if toy else limits.notes(own, par))]
    print("yes" + ": a toy, which hides and proves nothing" * bool(toy) + ", and the key names it" * bool(key))


FAULTS = Error, No, OSError, ValueError, KeyError, TypeError, AttributeError, IndexError, StopIteration, RecursionError, AssertionError, ArithmeticError

if __name__ == "__main__":
    words = [x for x in sys.argv[1:] if x != "--unkept"]
    more = {x[2:]: y for x, y in zip(words, words[1:]) if x[:2] == "--"}
    words = [x for x, y in zip(words, ["", *words]) if "--" not in (x[:2], y[:2])]
    key, beside = more.pop("key", None), [*filter(None, [more.pop("files", None)])]
    try:
        match words:
            case "check", _, *_ if not more:
                checked(words[1:], key, "--unkept" not in sys.argv, beside)
            case "lower", _, *_, out if not key:
                from statement.sources import lower

                lower(words[1:-1], out, beside, **more)
            case _ if key or more:
                usage(__doc__)
            case "print", _, *_:
                print(*texts(*given(*words[1:], whole=False)).values(), sep="\n", end="")
            case "full", own, *out if not out[1:]:
                complete(s := load(own, beside=beside))
                [(begun(sheltered(x)) / name).write_bytes(y) for x in out for name, y in spec.arrays_in(s, s).items()]
                print(spec.full(s), end="")
            case "digest", _, *_:
                s, par = given(*words[1:], whole=False)
                print(*(f"{name} {spec.digest(x)}" for name, x in texts(s, par).items()), *[f"spec {spec.whole_digest(s)}"] * bool(s.families), sep="\n")
            case "fits", own, other:
                from statement.members import told

                told(own, other, beside)
            case "spec", folder:
                from statement.keys import told

                told(Path(folder), beside)
            case "record", _, *_:
                from statement.derive import derive

                print(json.dumps(derive(*given(*words[1:], beside=beside))))
            case _:
                usage(__doc__)
    except FAULTS as why:
        sys.exit(f"NO: {spec.said(why)}")
