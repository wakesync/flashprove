# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The numbers of a class, as the planner has them, and the text of a small one."""

import re
from dataclasses import asdict, is_dataclass
from fractions import Fraction
from functools import partial
from pathlib import Path
from types import SimpleNamespace

import numpy as np

from functions.ints import frame, settings as integers, wide
from functions.ints.joined import WARMTH_BITS
from functions.ints.rules import Llama
from functions.menu import angles, broad, classes, far_super, hybrid, integer, ranges, rules
from functions.super import format as quick, gadgets
from functions.super.attention import Falling
from statement import spec

SIZES = "layers channels grain columns rooms most_picks fixed finer".split()


classes.uncut = lambda c: c  # A small class of one family keeps its own ticks.


def plain(x):
    """Reals are written as text, cut short, so that all machines agree."""
    if isinstance(x, (integers.Code, gadgets.Code)):
        return x.args | ({"slope": plain(x.slope)} if isinstance(x, gadgets.Code) else {"across": plain(x.across), "strays": x.strays})
    if isinstance(x, gadgets.Doubling):
        return asdict(x) | {"steps": x.steps}
    if isinstance(x, gadgets.Braid):
        return plain(x.spare)
    if is_dataclass(x):
        return asdict(x)
    if isinstance(x, dict):
        return {str(key): plain(y) for key, y in x.items()}
    if isinstance(x, (list, tuple, range, np.ndarray)):
        return [plain(y) for y in x]
    if isinstance(x, (float, Fraction)):
        return f"{x:.9g}" if isinstance(x, float) else str(x)
    return int(x) if isinstance(x, np.integer) else x


def numbers(file, names):
    return {name: plain(getattr(file, name)) for name in names.split()}


def framed(own):
    """The one kind of layer, without the places of fitted numbers."""
    fitted = {"scale", "counts", "groups", "eps", "gain", "floor", "keep", "weight", "rotary"}
    bare = lambda x: {key: bare(y) for key, y in x.items() if key not in fitted} if type(x) is dict else [*map(bare, x)] if type(x) is list else x
    [layer] = bare(own["layers"])
    places = SimpleNamespace(by_heads=bool, place_cells=partial(Llama.place_cells, None))
    *_, top, most = Llama.place_exp(places, layer["exp"], own["limits"]["score"])
    found = {key: bare(own.get(key)) for key in ("sum", "start", "code", "bits", "limits")}
    return found | {"layer": layer, "amplitude": own["rotary"]["amplitude"], "exp_top": top, "exp_most": most}


def hybrid_numbers(settings):
    found = numbers(quick, " ".join(name for _, name, _ in quick.NUMBERS if name not in "EPSILON TOP_GRADE LOGIT LINK CHAINED LONGEST".split()) + " FEATURES")
    found |= numbers(hybrid, "POINTS MOST_EPSILON") | {"codes": plain({"stream": quick.CODE} | quick.LATENT_CODES)}
    found |= {"curves": {key: x for key, x in plain(quick.CURVES).items() if key != "doubling"}}
    fall, n = Falling(), quick.FALL_READ
    found["curves"]["fall"] |= {"within": plain(fall.form(quick.FALL["fine"], fall.within(1 + (np.arange(2**n) << quick.FALL_STEP - n))))}
    found |= {"weights": {key: [x.digits, x.kind, x.bound, bool(x.coded)] for key, x in quick.WEIGHTS.items() if key not in ("embedding", "head", "unused")}}
    if "join" in settings:
        lower = {name: gadgets.Lower(getattr(quick, name)) for name in ("DECAY", "WEIGHT")}
        found |= {"lower": {name: numbers(x, "short factors means") for name, x in lower.items()}}
        found |= {"segment_weights": far_super.joined(settings["join"])["weights"]}
    return found


def constants(c):
    """Of a class's name, or its settings."""
    c = classes.listed(c) if isinstance(c, str) else c
    served = [family for family in c["usual"] if family != "all" and classes.serves(c, family)]
    found = {key: c[key] for key in SIZES if key in c} | {
        "families": served,
        "longest": classes.longest(c),
        "ends": {key: c["ends"][key] for key in ("vocabulary", "lines")}
        | dict(unit=classes.UNIT, margin=rules.WIDTH, embedding=ranges.EMBEDDING, most_logit=ranges.MOST_LOGIT),
        "numbers": numbers(integers, "HEAD GROUP GATE_SCALES CARRY_BITS CARRY_SHIFT ONES ROOT_BITS FACTOR_BITS")
        | numbers(integers, "SHARE_BITS SHARE_SHIFT NEAR WEIGHT_BITS")
        | numbers(frame, "REACH SLACK")
        | numbers(wide, "FINER ROOT_TWO LIFT")
        | numbers(broad, "ANGLES")
        | numbers(angles, "TURN SPAN LEAST")
        | numbers(classes, "LEAST_M"),
        "codes": plain(integers.CODES),
        "word_bits": {"other": 22} | frame.BITS | integer.BITS | angles.BITS,
        "budgets": {"cards": c["cards"]},
    }
    if "join" in c:
        found["join"] = c["join"] | dict(group=c["group"], warmest=c["warmest"], warmth=classes.WARMTH, warmth_bits=WARMTH_BITS)
    found |= {family: framed(c[family]) for family in ("ints", "wide") if family in served} | {"super": hybrid_numbers(c)}
    return plain(found)


def small(c, *changes):
    """The listed class with these formats, in the rooms of c."""
    n, join = classes.longest(c), c.get("join")
    text = Path(__file__).parent.joinpath(f"full/hidden{'-128K' if join else '-8K' * ('finer' in c)}.model").read_text()
    for a, b in {
        r"(vocab = )\d+": c["ends"]["vocabulary"],
        r"(context = )\d+": n * (16 if join else 1),
        r"(depth <= )\d+": c["layers"],
        r"(d_model <= ).*": f"8192 step {c['channels']}",
        r"(experts <= \d+).*": "",
        r"(latent = )\d+": c["rooms"]["latent"],
        r"(chunk = |chunked\(|period = |floor = )\d+": n,
        r"(block = )\d+": join and n // (2 * join["parts"]),
        r"(groups = )\d+": c["cards"],
        r"(layer\(group = )\d+": c.get("group"),
        r"(pair_mixing = private, )(mask = [^,]*, )?": f"mask = causal | window(private {min(c['fixed'], n)} <= {n}), ",
    }.items():
        text = re.sub(a, lambda x: x[1] + str(b), text)
    for a, b in changes:
        text = text.replace(a, b) if a in text else 1 / 0
    return spec.read(text)
