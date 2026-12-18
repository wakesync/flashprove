# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Converts a released checkpoint on the GPUs, or a small one on the CPUs.

    python3 run/convert.py ten|super CHECKPOINT OUT         the type llama4_text for public settings, or nemotron_h; it reads no text
    python3 run/convert.py twelve CHECKPOINT OUT [CLASS]    the type llama4_text for classes, padded to the width that suits CLASS best
    python3 run/convert.py other CHECKPOINT OUT FRAME TEXT [SAMPLES]   another model, for a class; it needs transformers
    python3 run/convert.py for CHECKPOINT OUT [MODEL [SAMPLES]]  the one of these that suits a spec's model text, or else a public one
    python3 run/convert.py sum OUT                               one SHA-256 for the files, as each call prints it last

Behind ten, OUT/spec has the model's text and its files of numbers (statement/fitted.py). Behind OUT, super takes a CLASS too, or functions/super/convert.py's words. A second call goes on where the first broke off. TEXT is run/text.py's folder, which is made if it is missing. Sample texts steer the units and the rounding: SAMPLES is run/samples.py's OWN.
"""

import json
import os
import re
import sys
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from functools import partial
from hashlib import file_digest, sha256
from importlib import import_module
from multiprocessing import get_context
from pathlib import Path
from traceback import extract_tb

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from faults import busy
from functions.ints import shapes
from functions.ints.known import Misfit, words_of
from own import marked, sheltered, take
from functions.menu import classes, look
from record import digest
from statement.values import Error
import torch

# Of the revisions in guide/model.md, on H100s with the torch of requirements.txt
LISTED = {
    "be869eb91e6ea15c4022f9ca1cb8c791dbcb670525d3acc7fa2581f58af3d671": "ten",
    "0a7ea458abc616ee08318dd1f9a3ab8b28bc62d39612bb0130d6a30bb5a390a0": "twelve",
    "74ee9811f0e01df4a7e1e6017f272673d5971447a6d9ebbbd58e488aa9fc7ed0": "super",
}


def ints(recipe, checkpoint, out, shape, first, end):
    from functions.ints import convert

    if torch.cuda.is_available():
        convert.ThreadPoolExecutor = partial(
            ThreadPoolExecutor, initializer=torch.cuda.set_device, initargs=[torch.cuda.current_device()]
        )
    convert.main(
        [
            checkpoint,
            out,
            "--recipe",
            recipe,
            "--measured",
            f"{out}/moments",
            "--shape",
            json.dumps(shape),
            "--layers",
            str(first),
            str(end),
            "--resume",
        ]
    )
    Path(out, "bent").exists() and sys.exit("These weights would get no commit proof.")


def on_gpu(gpu, work, *words):
    torch.cuda.is_available() and torch.cuda.set_device(gpu)
    work(*words)


def measure(kind, checkpoint, out):
    if not (done := Path(out, "moments/done")).exists():
        import_module("functions.ints.measure").main(checkpoint, done.parent, kind == "twelve")
        done.touch()


def chosen(checkpoint, out, name=None, *samples):
    """The call for this model text. In a class the kind follows from the family that the checkpoint fits."""
    from run.member import KINDS, outside
    from statement import derive, specified

    if not name:
        return "super" if words_of(checkpoint)["model_type"] == "nemotron_h" else "ten", checkpoint, out
    if derive.folds(s := specified.load(Path(name))):
        own = shapes.public(words_of(checkpoint))
        names = "hidden_size num_attention_heads num_key_value_heads intermediate_size_mlp intermediate_size num_local_experts".split()
        if why := outside(checkpoint, name, **dict(zip(names, (own | {"queries": own["queries"] * own["key_heads"]}).values()))):
            raise Misfit(why)
        return "ten", checkpoint, out
    if not derive.is_framed(s):
        look.check_kind("hybrid", checkpoint)
        sys.exit(f"It doesn't fit: {why}" if (why := outside(checkpoint, name)) else print("bf16 reads the checkpoint's own files."))
    kind = KINDS[look.look(classes.listed(name), checkpoint)[0]]
    return kind, checkpoint, out, name, *[f"{out}/text", *samples] * (kind == "other")


def controls(checkpoint):
    """The first token and the stops, as the chat template has them."""
    from run.text import Unfit, formed

    try:
        chat = formed(Path(checkpoint), None, None, "No", 0)[1]
    except Unfit as reason:
        raise Misfit(reason)
    return {"start": chat["own_start"], "stops": chat["stops"]}


def other(checkpoint, out, name, text, samples=None):
    from functions.ints import families, frame, known
    from run.samples import read, rows
    from run.text import Chat, make

    if not (path := Path(out, "steered")).exists():
        Path(text).exists() or make(checkpoint, sheltered(text), None)
        public = (
            frame.listed(name)
            if name in [x.stem for x in frame.FRAMES.glob("*.json")]
            else look.look(classes.listed(name), checkpoint)[1]
        )
        path.write_text(json.dumps([public, *rows(Chat(text), read(samples))]))
    public, tokens, *_ = json.loads(path.read_text())
    positions = classes.context(classes.listed(name)) if "spare" in public else 1024
    families.write(known.loaded(checkpoint, positions), torch.tensor(tokens), public, out, resume=True)


def source(kind, checkpoint, *more):
    """What a folder is converted from."""
    files = [
        (x.name, x.stat().st_size, x.stat().st_mtime_ns)
        for x in sorted(Path(checkpoint).iterdir())
        if x.suffix in (".json", ".safetensors", ".jinja")
    ]
    return json.dumps([kind, torch.cuda.is_available(), str(Path(checkpoint).resolve()), files, *more[: None if kind == "super" else 1], *(digest(Path(x)) for x in more[2:] * (kind == "other"))])


def unusual(out):
    """The files of sizes that tell something else than their lack does."""
    from functions.super.branch import START
    from functions.super.rules import EPSILON, LOGIT, SUPER, kinds_of, own

    def meant(c):
        alike = dict(downs=kinds_of(c["pattern"], c["downs"]), ends={"start": START} | c["ends"], points=None)  # Only scores read the points.
        return dict(epsilon=EPSILON, logit=LOGIT) | c | alike

    return [out / "reach.json"] * bool(shapes.told(out)) + [out / "sizes.json"] * (meant(own(out)) != meant(SUPER))


def summed(out):
    """Of the lines that sha256sum prints for weights, settings and unusual sizes, in the order of their names."""

    def line(path):
        with open(path, "rb") as file:
            return f"{file_digest(file, 'sha256').hexdigest()}  {path.relative_to(out)}\n"

    files = [x for names in ("layer*/*", "embedding/*", "head/*") for x in out.glob(names) if not x.suffix] + [
        *out.glob("settings.json"),
        *unusual(out),
    ]
    found = sha256("".join(ThreadPoolExecutor().map(line, sorted(files, key=str))).encode()).hexdigest()
    return f"{found}: " + (f"the listed files of {LISTED[found]}" if found in LISTED else "no listed files")


def shape_for(kind, checkpoint, name=None):
    if not name:
        return shapes.padded(words_of(checkpoint), 512, 4, 32, 2**13) if kind == "twelve" else shapes.public(words_of(checkpoint))
    if (found := look.look(classes.listed(name), checkpoint))[0] != "ints":
        raise Misfit(f"{name} has no family in int_transformer")
    return found[1]["shape"]


def main(kind, checkpoint, out, *more):
    if kind == "for":
        return main(*chosen(checkpoint, out, *more))
    look.check_kind(kind, checkpoint)
    if kind in ("ten", "twelve"):
        more = [shape := shape_for(kind, checkpoint, *more)]
    if kind == "super" and more and not re.fullmatch(r"\w+=[\w*]+", more[0]):
        own = look.look(classes.listed(*more), checkpoint)[1]["shape"]
        more = [f"{word}={own[key]}" for word, key in dict(kinds="downs", latent="latent", logit="logit").items() if own.get(key)]
    (folder := sheltered(out)).mkdir(mode=0o700, parents=True, exist_ok=True)
    any(folder.glob("[!.]*")) or (folder / "source").write_text(source(kind, checkpoint, *more))
    if not (folder / "source").exists() or (folder / "source").read_text() != source(kind, checkpoint, *more):
        sys.exit(f"{out} has other files than a conversion of {checkpoint} by this call.")
    marked(folder.resolve()) or take(folder)
    if torch.cuda.is_available() and busy(torch.cuda.device_count()):
        sys.exit("Another program uses the GPUs.")
    if kind == "other":
        return other(checkpoint, out, *more)
    if kind == "super":
        return import_module("functions.super.convert").main(checkpoint, out, *more, ends=controls(checkpoint))
    layers, reach = (words := words_of(checkpoint))["num_hidden_layers"], shapes.reach(words)
    Path(out, "reach.json").write_text(json.dumps(reach))
    gpus = min(max(torch.cuda.device_count(), 1), layers)
    parts = [(i, ints, kind, checkpoint, out, shape, layers * i // gpus, layers * (i + 1) // gpus) for i in range(gpus)]
    first, last = [(0, measure, kind, checkpoint, out)], [
        (0, ints, kind, checkpoint, out, shape, layers, layers)
    ]  # The last call gathers the settings.
    for jobs in first, parts, last:
        with ProcessPoolExecutor(gpus, get_context("spawn")) as pool:
            for job in [pool.submit(on_gpu, *job) for job in jobs]:
                job.result()
    if kind == "ten":
        from functions.ints.cells import served
        from statement import derive, fitted, limits, specified

        path, steps = Path(out, "settings.json"), ["joined"] * reach["joined"]
        path.write_text(json.dumps(served(json.loads(path.read_text()), "unsigned", "longer", *steps)))
        fitted.write(Path(out, "spec"), *fitted.written(out, reach["context"]))
        limits.on_text(s := specified.load(Path(out, "spec/model")))
        limits.check(derive.model(s)[0])


if __name__ == "__main__":
    if "-h" in sys.argv or not sys.argv[1:]:
        sys.exit(print(__doc__) or 3 * ("-h" not in sys.argv))
    if sys.argv[1] == "sum":
        sys.exit(print(summed(Path(sys.argv[2]))))
    words = dict(super=range(2, 9), **{"for": ()}).get(sys.argv[1], [2])
    sys.argv[2:] = [x if i in words and not os.path.exists(x) else os.path.abspath(x) for i, x in enumerate(sys.argv[2:])]
    os.umask(0o77), os.chdir(sys.path[0])  # Python's workers import from the folder that they start in.
    try:
        main(*sys.argv[1:])
    except (Misfit, Error) as reason:
        sys.exit(f"It doesn't fit: {reason}")
    except AssertionError as reason:
        at = extract_tb(reason.__traceback__)[-1]
        sys.exit(
            f"It doesn't fit: {str(reason) or 'its values leave the format'} ({Path(at.filename).name}, line {at.lineno})"
        )
    print(summed(Path(sys.argv[3])))
    Path(sys.argv[3], "done").touch()
