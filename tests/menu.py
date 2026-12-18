# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Made-up models of both families in one class (functions/menu).

    python3 tests/menu.py check|open|plan|rooms|thin|unique|forced [MODEL ...] ['{"packed": true, "engine": {...}}']

check tests the rules on the Python model. open proves and verifies each model's open program. rooms plans with rooms, proves the
model's programs, and asks for one class program for batches and one for the weights, which must accept all proofs. thin does so under a
tape (the kernel's, with KLT and the setting moves). unique and forced look for second settings.
With CELLS=1 exp is laid in cells. With LONG=1 the class is a long one, best with TINY=1; with LONG=0 it has only the long forms. With FAR=n a request has n chunks, on CARDS cards. With FEW=1 the budgets serve just the named models. With DEALT=1 members hold the draws' weights by card.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from functools import cache
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
import broad
import gained
import ints
from forced import BY_HAND, FREE
import super as quick
from functions.ends import safeguard
from functions.ends.layout import batch, layout_bytes
from functions.ints.cells import with_cells
from functions.menu import classes, model
from functions.menu.fill import described, fill
from functions.menu.rules import Menu, engine, far_pages_for, pages_for, tiles_for
from functions.menu.ranges import Ranges
from plan import program, rooms, taped, thin
from plan.audit import of_class
from plan.blind import compare_class
from plan.check import Trace

ROOMS = dict(
    width=512,
    bytes=3,
    queries=8,
    key_heads=8,
    dense=1024,
    neurons=512,
    experts=16,
    groups=4,
    members=4,
    picks=4,
    latent=128,
    shared=512,
)
CLASS = dict(
    cards=2,
    slots=4,
    positions=128,
    layers=4,
    channels=256,
    rooms=ROOMS,
    at_once=1,
    words=2**20,
    safeguard={"question": 3, "clear": 9},
    usual={"all": ROOMS, "ints": ROOMS, "super": ROOMS},
    ends=dict(vocabulary=2048, lines=2048, start=2047),
)
INTS = {
    "llama": (dict(width=512, queries=2, key_heads=4, dense=512, neurons=256, experts=16), 4),
    "narrow": (dict(width=256, queries=3, key_heads=4, dense=768, neurons=384, experts=8), 3),
}
MEDIUM = {"medium": (ints.SIZES["medium"][0] | {"neurons": 768}, 2)}  # for the kernels, with LARGER and "medium-super"
LARGER = dict(positions=256, channels=512, rooms=classes.ROOMS | {"latent": 256}, usual=classes.USUAL)
MEDIUM_SUPER = {
    "pattern": "MEM*EME",
    "downs": "FEE",
    "width": 1024,
    "heads": 16,
    "queries": 16,
    "latent": 256,
    "experts": 16,
    "neurons": 384,
    "shared": 512,
}
SUPERS = {
    "super": {"pattern": "MEM*EME", "downs": "FEE"},
    "uneven": {
        "pattern": "M*EME",
        "downs": "FE",
        "width": 512,
        "heads": 12,
        "groups": 3,
        "queries": 4,
        "key_heads": 1,
        "experts": 8,
        "chosen": 1,
        "neurons": 384,
        "shared": 512,
    },
}
if os.environ.get("TINY"):  # for tests/rehearse.py
    ROOMS |= dict(dense=512, groups=2, picks=2)
    CLASS |= dict(positions=64, words=2**18, at_once=2, columns=256, hashes_totals=False)
    INTS = {
        "llama": (dict(width=256, queries=1, key_heads=4, dense=128, neurons=128, experts=8), 4),
        "narrow": (dict(width=256, queries=1, key_heads=4, dense=256, neurons=128, experts=8), 4),
        "first": (dict(width=256, queries=1, key_heads=4, dense=128, neurons=128, experts=8), 4),  # as sample 0
        "fuller": (dict(width=512, queries=2, key_heads=4, dense=256, neurons=256, experts=16), 4),
    }
    SUPERS = {
        "uneven": {
            "pattern": "M*EME",
            "downs": "FE",
            "width": 256,
            "heads": 2,
            "groups": 1,
            "queries": 4,
            "key_heads": 1,
            "experts": 2,
            "chosen": 1,
            "neurons": 256,
            "shared": 256,
        }
    }
    SUPERS["short"] = SUPERS["uneven"] | {"pattern": "M*", "downs": ""}
if os.environ.get("LONG"):
    CLASS |= dict(finer=3, long=True) | (dict(positions=2048, slots=2, at_once=1, words=2**21) if os.environ["LONG"] == "1" else {})
if FAR := int(os.environ.get("FAR", 0)):  # a request has so many chunks
    os.environ["CELLS"] = "1"
    CLASS |= dict(
        cards=max(FAR // 2, 2), slots=2, chunks=FAR, join=dict(live=22, finer=5, parts=1, lower=1, scan=4) | json.loads(os.environ.get("JOIN", "{}")), group=2, warmest=2764, finer=3
    )
    CLASS["cards"] = int(os.environ.get("CARDS", CLASS["cards"]))
    for shape in ROOMS, *(shape for shape, _ in INTS.values()), *SUPERS.values():  # Each card holds as many experts.
        shape["experts"] = shape.get("experts", quick.SMALL["experts"]) * CLASS["cards"] // 2
    BY_HAND += r"|.*/tops\.(hot|dead|over)|.*/(heads|attend/words)\.top"  # functions/planes/WHOLE.md, One outcome
    ROOMS["groups"] = LARGER["rooms"]["groups"] = CLASS["cards"]
    MEDIUM_SUPER |= {"heads": 8 * CLASS["cards"], "groups": CLASS["cards"]}
    for x in SUPERS.values():  # Mamba goes by groups, one a card.
        x |= {"heads": x.get("heads", 4) // x.get("groups", 2) * CLASS["cards"], "groups": CLASS["cards"]}
    SUPERS["mixers"] = SUPERS["uneven"] | {"pattern": "MEME", "downs": "FE"}


def dims_of(arrays, planned=program.dims_of):
    """Lines leave out axes of one entry. In a class, another axis must then have the mask."""
    dead = [int(n) for n in program.sizes_of(arrays).values() if rooms.is_roomy(n) and not rooms.alive(n)]
    assert max(dead, default=0) != 1, f"an axis of one entry would lose its mask: {arrays}"
    return planned(arrays)


program.dims_of = dims_of


@cache
def settings_of(name):
    shape, layers = (INTS | MEDIUM)[name]
    own = ints.refine(ints.made_up_settings(shape, 2))
    if FAR:  # One member's far layers are those with experts, and another's those without.
        own["layers"][0] |= {"rotary": False, "far": True} if name == "narrow" else {}
        own["layers"][1] |= {"far": name not in ("narrow", "first")}
        own = classes.with_heat(CLASS, {"settings": own})["settings"]
        for layer in own["layers"]:  # A steeper curve, so that segments' tops lie far apart.
            layer["exp"] = layer["exp"] | {"low": layer["exp"]["low"] - 6}
    for layer in own["layers"]:  # What the class fixes is the same for all widths.
        layer["q"]["shift"], layer["k"]["shift"], layer["router"] = 21, 21, layer["router"] and ROUTER
        for key in "inner", "outer":
            layer[key]["target"] = TARGETS[key] * (4 if name in MEDIUM else 1)
        for key in "qk":
            layer[key]["scale"] = [x << 7 * (not layer["rotary"]) for x in layer[key]["scale"]]
            layer[key].pop("reach", None)
    own = with_cells(own, bent=True) if os.environ.get("CELLS") else own
    return own | {
        "layers": [own["layers"][i % 2 or name == "first"] for i in range(min(layers, CLASS["layers"]))],
        "start": own["start"] | {"target": TARGETS["start"] * (4 if name in MEDIUM else 1)},
    }


FIRST = ints.refine(ints.made_up_settings(INTS["narrow"][0], 2))
ROUTER, TARGETS = FIRST["layers"][1]["router"], {
    "start": FIRST["start"]["target"],
    "inner": FIRST["layers"][1]["inner"]["target"],
    "outer": FIRST["layers"][0]["outer"]["target"],
}


def write(c, name, out):
    """Returns the model."""
    draw, own, slots = np.random.default_rng(1), out / "own", c["cards"] * c["slots"]
    out.mkdir(parents=True, exist_ok=True)
    if name in INTS | MEDIUM:
        ints.write_weights(own, settings := settings_of(name), slots, c["positions"])
        family, config, (width, layers), lines = (
            "ints",
            None,
            (settings["shape"]["width"], len(settings["layers"])),
            1280,
        )
    elif name in broad.MODELS:
        settings = broad.write(name, own, c)
        family, config, (width, layers), lines = (
            "wide",
            None,
            (settings["shape"]["width"], len(settings["layers"])),
            1280,
        )
    elif name in gained.MODELS:
        config = gained.convert(gained.MadeUp(**gained.MODELS[name]), c, own)
        family, width, layers, lines = "gained", config["width"], len(config["layers"]), config["ends"]["lines"]
    else:
        config = (
            quick.SMALL | SUPERS.get(name, MEDIUM_SUPER) | {"ends": {"vocabulary": 1024, "lines": 1024, "stops": [7]}}
        )
        quick.convert.convert(quick.MadeUp(config), own)
        family, width, layers, lines = "super", config["width"], len(quick.layers_of(config["pattern"])), 1024
    safeguard.write(
        own, draw.integers(-(2**14), 2**14, (layers + 1, 1, width)), [0], [1], [5, 6, 7], safeguard.made_up(lines)
    )
    texts = draw.integers(1024, size=(slots * 4, c["positions"] * (n := c.get("chunks", 1)) - 5)).tolist()
    requests = [
        {"seed": draw.bytes(32).hex(), "temperature": 256, "prompt": [c["ends"]["start"], *x[:9]], "reply": x[9:]}
        for x in texts
    ]
    if c.get("packed"):
        short = [r | {"reply": r["reply"][: [12, 40, 70, 23][i % 4] * (1 + 20 * (c["positions"] > 1024))]} for i, r in enumerate(requests)]
        requests = sorted(batch(short, slots, c["positions"] // 32, 3)[:-1], key=lambda r: r["number"])
    if n > 1:  # The last is full, and the others end early.
        slots //= n
        requests = [r | {"reply": r["reply"][: len(r["reply"]) * (i + 1) // slots]} for i, r in enumerate(requests)]
    (out / "layout").unlink(missing_ok=True)
    (out / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests[: None if c.get("packed") else slots]))
    return fill(c, family, own, out, config)


def accepted(program, out, *more, proof="batch"):
    files = [
        "--keep",
        out / "out/keep",
        "--receipts",
        out / "out/receipts",
        *["--openings", out / "out/openings"] * (out / "out/openings").exists(),
        *(["--layout", out / "layout"] if (out / "layout").exists() else []),
    ]
    return not subprocess.call(
        [
            ROOT / "verifier/target/release/verifier",
            program,
            out / f"out/{proof}.proof",
            "--toy",
            *files[: None if proof == "batch" else 2],
            *more,
        ]
    )


def with_rooms(c, lengths, every, without=()):
    """'lengths' has slots and tokens. With FAR, requests that are longer than the class's positions take several slots."""
    rounded, rooms, chunk = lambda most: [n + -n % 8 or 8 for n in most], {}, c["positions"] if FAR else 2**40
    c = classes.in_one_slot(c)
    for slots, n in lengths:
        room = dict(slots=slots, positions=min(n, chunk)) | (dict(at_once=c["at_once"], packed=n <= chunk) if FAR else {})
        room |= dict(length=n, chunks=n // chunk) | ({"without": without} if without else {}) if n > chunk else {}
        room["pages"] = [rounded(most) for _, *most in pages_for(c | room, *every)]
        rooms[str(n)] = room | ({"far_pages": [*map(rounded, far_pages_for(c | room, *every))]} if n > chunk else {})
    return c | {"lengths": rooms}


def main(task, *more):
    names, asked = [x for x in more if x[0] != "{"] or [*INTS, *SUPERS], json.loads(
        next((x for x in more if x[0] == "{"), "{}")
    )
    options, ends = engine(toy=True) | asked.pop("engine", {}), {"ends": {"used": 1248, "stops": [7]}}
    folder, lengths = Path(asked.pop("folder", ROOT / "out/menu")), asked.pop("lengths", ())  # slots and positions of rooms
    CLASS["layers"] = asked.get("layers", CLASS["layers"])
    for x in SUPERS.values():  # With fewer layers, the last ones.
        kinds = "".join(quick.layers_of(quick.kinds_of(x["pattern"], x["downs"]))[-CLASS["layers"] :])
        x |= {"pattern": kinds.replace("F", "E").replace("N", "M"), "downs": "".join(filter("EF".__contains__, kinds))}
    ranged = task == "rooms" and asked.pop("once", True)
    larger = names[0].startswith("medium")
    c, digests = (
        classes.made(
            CLASS | (LARGER if larger else {}) | asked,
            *({"family": "ints", "settings": classes.finer(CLASS, settings_of(name))} | ends for name in (MEDIUM if larger else INTS)),
        ),
        set(),
    )
    if any(name in gained.MODELS for name in names):
        c = c | {
            "rooms": c["rooms"] | {"parts": 4},
            "usual": c["usual"] | {"gained": c["usual"]["ints"] | {"parts": 2}},
        }
    if (without := c.pop("without", None)) or any(name in broad.MODELS for name in names):
        later = {"without": without, "chunks": c.pop("chunks")} if without and FAR else {"without": without} if without else {}
        c = later | broad.with_family(
            c | ({"rooms": c["rooms"] | dict(heads=128, ranked=256, ranks=8)} if larger else {}),
            [x for x in broad.MODELS if x.startswith("medium") == larger],
            folder,
        )
    planned = []
    models = {name: write(c, name, folder / name) for name in names}
    if task in ("plan", "rooms", "thin", "made"):
        options |= (
            small := {"block": 512, "weight_running": 2**18, "running_width": 128, "tiles": ((7, None), (4, None))}
        )
        every = [{"family": "ints", "settings": classes.finer(CLASS, settings_of(name))} | ends for name in INTS] + [
            described(c, quick.SMALL | x) | ends for x in SUPERS.values()
        ]
        every = (
            list(models.values())
            if "gained" in c["usual"] and task != "plan" or "families" in c or os.environ.get("FEW")
            else [*every, *models.values(), *classes.samples(c)]
        )
        c |= {"pages": [[along, *(n + -n % 8 or 8 for n in most)] for along, *most in pages_for(classes.uncut(c), *every)]}
        if FAR:
            c |= {"far_pages": [[n + -n % 8 or 8 for n in x] for x in far_pages_for(classes.uncut(c), *every)]}
        if lengths:
            c = classes.in_room(with_rooms(c, lengths, every))
        c |= {"tiles": tiles_for(classes.uncut(c), options | {"toy": True}, *every)}
    if task == "made":  # for tests/row.py
        return folder.with_suffix(".json").write_text(json.dumps({key: x for key, x in c.items() if key != "length"} | {"engine": small}))
    if task == "plan" and not os.environ.get("FEW"):
        models |= {f"sample{i}": own for i, own in enumerate(classes.samples(c))}
    for name, own in models.items():
        (out := folder / name).mkdir(exist_ok=True)
        if task == "close":
            gained.close(c, own, name, out)
        elif task == "check":
            private = json.loads((out / "private.json").read_text())["config"]
            model.hybrid.function = None
            made, requests = Menu(c, own, True, plan=False), list(map(json.loads, open(out / "requests")))
            trace = Trace(made.F, {})
            if made.layout:
                first = np.frombuffer(
                    layout_bytes(requests, c["cards"], c["slots"], c["positions"] // 32), "<u4"
                ).reshape(c["cards"], -1)
                trace.buffer(made.layout.first)[:], trace.buffer(made.layout.depth)[:] = (
                    first,
                    np.arange(first.shape[1]) % (c["positions"] // 32) - first,
                )
            trace.run(model.call, out, made.F.program.header["config"] | private | {"request_lines": requests})
            assert not (faults := list(trace.faults())), "\n".join(faults)
            print("All rules hold.")
        elif task == "calls":  # for cpu/diff.py
            F = Menu(c, own, True, plan=False).F
            F.program.keep(*(a for *_, writes in F.calls for a in writes.values() if a.buffer not in F.program.coded))
            F.program.write(out / "calls")
            (out / "replay").mkdir(exist_ok=True)
            subprocess.run(
                [
                    ROOT / "cpu/prove",
                    out / "calls",
                    out / "proof",
                    "--test-keys",
                    "--weights",
                    out,
                    "--requests",
                    out / "requests",
                    "--trace",
                    out / "cpu.trace",
                    "--replay",
                    out / "replay",
                    "--model",
                    model.__file__,
                    *["--layout", out / "layout"] * bool(c.get("packed")),
                ],
                check=True,
            )
        elif task in ("unique", "forced"):
            from plan import forced, unique

            F = Menu(c, own, True, blind=True, plan=False).F
            F.tables = [
                t for t in F.tables if task == "forced" or not t.name.endswith("/marks")
            ]  # as in tests/super.py
            written = [a.buffer for *_, writes in F.calls for a in writes.values()]
            F.tables.sort(key=lambda t: written.index(t.planes.buffer))  # The search goes in the function's order.
            if task == "unique":
                print(name, unique.check_tables(F))
            for left in forced.Forcing(F).unforced(BY_HAND) if task == "forced" else ():
                assert re.fullmatch(
                    f"{BY_HAND}|{FREE}", left
                ), f"{left}, or a word that it waits for, may have two values"
        else:
            if task == "thin" and "tape" not in options:
                Menu(c, own, False, toy=True, tape=taped.ROOMY, **options).F.finish(out / "program")
                options["tape"] = taped.fitting(
                    next(iter(taped.all_compiled(out / "program", [out / "tape"]))),
                    json.loads(next(open(out / "program"))),
                )
            F = Menu(c, own, task == "open", toy=True, **options).F
            F.finish(out / "program", setup=out / "setup")
            (out / "once").unlink(missing_ok=True)
            thin.compile_all(out / "program", [out], [out / "setup"])
            words = ["--words", out / "program.words"] * (task == "rooms")
            if task != "open":
                if ranged:
                    Ranges(c, own, out / "program", toy=True, **options).F.finish(out / "once")
                    shutil.copy(out / "once.words", words[1])
                print(*(f"{n} x {what}" for what, n in F.program.showing.items()), sep="\n")
                planned.append((out / "program", F))
                print(compare_class(out / "program", out / "program.words"))
                digests.add(
                    hashlib.blake2b(
                        b"".join((out / x).read_bytes() for x in ("program.class", "once.class")[: 1 + ranged]),
                        digest_size=8,
                    ).hexdigest()
                )
                (out / "words").mkdir(exist_ok=True)
                shutil.copy(out / "program.words", out / "words/all")
            if task != "plan":
                layout = ["--layout", out / "layout"] * bool(c.get("packed"))
                subprocess.run(
                    [
                        sys.executable,
                        ROOT / "tests/prove.py",
                        out,
                        out / "out",
                        ROOT / "cpu/prove",
                        "--model",
                        model.__file__,
                        *layout,
                    ],
                    check=True,
                )
                assert (
                    accepted(out / "program.thin", out)
                    if task == "thin"
                    else task == "rooms" or accepted(out / "program", out)
                )
            if task == "rooms":
                assert accepted(out / "program.class", out, *words) and (
                    not ranged or accepted(out / "once.class", out, *words, proof="weights")
                )
    print(of_class(planned) if digests else "")
    assert len(digests) <= 1, "the class's program depends on the model"


if __name__ == "__main__":
    main(*sys.argv[1:])
