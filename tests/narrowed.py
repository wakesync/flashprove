# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A toy class that a spec narrows (spec/COMPILER.md).

    python3 tests/narrowed.py rooms|plan|made SPEC|public MODEL ... ['{"folder": ...}']

    python3 tests/narrowed.py outside FOLDER/MODEL     behind rooms or plan
    python3 tests/narrowed.py text SPEC CLASS          prints the whole text

It runs tests/menu.py with TINY=1 and three layers. The models must be members of the spec. "public" is the text of the one model with all its numbers.
"""

import json
import os
import re
import sys
from pathlib import Path

os.environ.setdefault("TINY", "1")
sys.path[:0] = str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parent.parent)
import menu
from functions.menu.crowd import least_line
from functions.menu.held import Held
from functions.menu.host import cut
from functions.menu.member import written
from functions.menu.narrowed import small_weights
from statement import spec
from statement.derive import narrowing, walked
from statement.specified import with_files
from statement.values import BLOCKS, choice
from statement.views import views


def widest(v, variables):
    """The frame's own words, with the least sizes."""
    own = lambda x: widest(x, variables)
    match v:
        case "count", unit, *_:
            return unit
        case "free", idle, *_:
            return idle
        case "once", home, x:
            variables[home] = own(x)
            return "var", home
        case "cases", pairs:
            return choice(x) if (x := [*dict.fromkeys(own(y) for _, y in pairs)])[1:] else x[0]
        case "stack", pairs:
            return own(pairs[0][1])
        case "node", name, fields:
            return "node", name, tuple((key, own(x)) for key, x in fields)
        case "list", inner:
            return "list", tuple(map(own, inner))
    return v


def framed(text, c):
    """With the frame's fields, its blocks as own_NAME, and the variables that these read."""

    def model(found):
        fields, rest = dict(widest(views(c)[found[1]], variables := {})[2]), found[2]
        blocks = {x[1]: x for x in reversed([*spec.parts(fields.pop("layers"), BLOCKS)]) if x[1] in BLOCKS}
        blocks |= {key: spec.get(blocks["MoE"], key) for key in ("expert", "shared") if "MoE" in blocks}
        lines = [f"{key} = {spec.shown(x)}" for key, x in fields.items() if key not in ("used_tokens", "d_model")]
        for name, x in ((name, x) for name, x in blocks.items() if f"own_{name}," in rest):
            set_again = re.findall(r"(\w+) =", re.search(f"own_{name},.*", rest)[0])
            lines.append(f"own_{name} = {spec.shown(spec.changed(x, **{key: 'none' for key in ('pos', 'temperature') if key in set_again}))}")
        read = lambda name: re.search(rf"[=|] {name}\b", " ".join(lines) + rest) and f"private {name}" not in rest
        first = [f"private {name}" + f" = {spec.shown(x)}" * (x != "private") for name, x in variables.items() if read(name)]
        return "\n".join(first + lines) + rest

    return spec.canonical(spec.read(re.sub(r"^  frame (\w+)(.*?^})", model, text, flags=re.M | re.S)))


def noted(c, model, program, **options):
    """Later tests plan again with these settings."""
    program.with_name("class.json").write_text(json.dumps([c, options]))
    return Ranges(c, model, program, **options)


menu.Ranges, Ranges = noted, menu.Ranges


def outside(out):
    """The audit refuses the words of a model that is deeper than the spec admits."""
    c, options = json.loads((out := Path(out)).joinpath("class.json").read_text())
    c["pattern"] = re.sub(r"<= 3\n", "<= 2\n", c["pattern"])
    options["tiles"] = tuple(map(tuple, options["tiles"]))
    (F := Ranges(c, json.loads((out / "model.json").read_text()), out / "program", **options).F).finish(out / "outside")
    assert "the words fail their own tests" in F.report()
    print("ok")


def main(task, *more):
    if task == "plain":  # tests/menu.py's own words
        return menu.main(*more)
    if task == "spec":  # the same behind a spec
        return main(more[1], more[0], *more[2:])
    if task == "outside":
        return outside(*more)
    path, *more = more
    if task == "text":
        return print(framed(Path(path).read_text(), menu.classes.listed(*more)), end="")

    def write(c, name, out, write=menu.write):
        if path != "public":
            c["pattern"] = framed(Path(path).read_text(), c)
        model = write(c, name, out)
        if path == "public":
            text, files = written(c, model, out)
            c |= narrowing(with_files(spec.read(text), {spec.hashed(x): x for x in files.values()}))
            (out / "model.json").write_text(json.dumps(model := model | {"small": small_weights(c, out)}))
        c |= cut(c, *walked(spec.read(c["pattern"])._replace(files=c.get("files", {})))[1:])
        Held(c, model, out)
        assert least_line(c)
        return model

    menu.write = write
    asked = {"layers": 3, "fixed": 8} | json.loads(next((x for x in more if x[0] == "{"), "{}"))
    menu.main(task, *(x for x in more if x[0] != "{"), json.dumps(asked))


if __name__ == "__main__":
    main(*sys.argv[1:])
