# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The form of a provider's settings.json: its keys, and the lengths of its lists. settings.py limits the numbers."""

import re

from functions.ends.rules import VOCABULARY
from functions.ints.cells import exp_cells, wider
from functions.ints.settings import BY_STEP, CODES, HEAD


def fits(x, form, path="settings"):
    """A form is a type, a test, a list's (length or None, form), or a dict of forms. A key that ends in ? may be missing."""
    if isinstance(form, dict):
        forms = {key.rstrip("?"): own for keys, own in form.items() for key in keys.split()}
        wanted = {key for keys in form for key in keys.split() if key[-1] != "?"}
        good = (
            type(x) is dict
            and wanted <= x.keys() <= forms.keys()
            and all(fits(x[key], forms[key], f"{path}.{key}") for key in x)
        )
    elif isinstance(form, tuple):
        good = type(x) is list and form[0] in (None, len(x)) and all(fits(y, form[1], path) for y in x)
    else:
        good = type(x) is form if isinstance(form, type) else form(x)
    if not good:
        raise ValueError(f"{path} doesn't have the form that functions/ints/schema.py gives")
    return True


def planes(fields):
    return lambda x: type(x) is dict and all(
        re.fullmatch(rf"one|({fields}|gates)(0|[1-9]\d*)", name) and type(c) is int for name, c in x.items()
    )


def curve(forms):
    return {"low offset": int, "gates": (None, own := planes("low|above|below|over|under")), "forms": (forms, own)}


def exp(x, listed):
    if "cells" not in x:
        return curve(2)
    n, own = len(x.get("lengths", ())), planes("gap|code|top")
    if not listed:
        return {
            "pins cell": int,
            "cells": (None, (3, int)),
            "lengths": (n, int),
            "rule": (n + x.get("pins", 0), (n, int)),
            "gates": (None, own),
            "forms": (2, own),
        }
    return lambda x: type(x.get("cell")) is int and x in [
        exp_cells(x["cell"] + 1, *own) for own in ((), (True,), (False, wider))
    ]


def half(x):
    fits(x, {"stages": (None, (2, int)), "groups": (None, dict), "shift weight loud? sum? gate_sum? column?": int})
    group = {
        "gate cut": int,
        "line": lambda line: fits(line, (None, int)) and 2 <= len(line) <= 8,
        " ".join(BY_STEP): (1 + sum(bits for bits, _ in x["stages"]), int),
    }
    return x["groups"] and fits(x["groups"], (None, group | ({"spread": (2, int)} if "spread" in x["groups"][0] else {})), "group")


NORM, CODE = {"eps target shift top extra? unsigned?": int}, {"code?": lambda x: type(x) is str and x in CODES}
OUTER = NORM | {"gain carry?": int}


def layer_form(layer, shape, listed):
    keys, routed = shape["key_heads"], bool(layer.get("router"))
    side = lambda n: {"scale": (n * HEAD // 2, int), "shift": int} | (
        {"reach": (n, int)} if "reach" in layer.get("q", ()) else {}
    )
    return {
        "rotary": bool,
        "q": side(shape["queries"] * keys) | {"boost?": int},
        "k": side(keys),
        "v": {"shift bits top finer?": int},
        "exp": exp(layer.get("exp", {}), listed),
        "o": {"scale": (shape["queries"] * keys, int), "shift weight bits? column? down?": int},
        "inner": NORM | CODE,
        "outer": OUTER,
        "keep": int,
        "join?": {"live finer keys?": int, "weights?": (None, int)},
        "bits?": {"o? down?": int},
        "router": {"bits": int, "sigmoid": curve(1)} if routed else type(None),
        "halves": (1 + routed, half),
    }


def check(settings, listed, more={}, layer_form=layer_form):
    fits(
        settings,
        CODE
        | {
            "shape": {"width queries key_heads dense neurons experts": int},
            "sum logit unit chunk?": int,
            "warmth?": (None, int),
            "start": OUTER,
            "layers": (None, dict),
            "rotary": {"theta": lambda x: type(x) in (int, float), "amplitude": int},
            "bits?": {"o? down? router? embedding? head?": int},
            "words?": {
                "vocabulary? lines? used?": int,
                "start?": lambda x: x is None or type(x) is int,
                "stops?": (None, int),
            },
        }
        | more,
    )
    shape, words = settings["shape"], settings.get("words", {})
    if words.get("used", 0) > words.get("vocabulary", VOCABULARY):
        raise ValueError("more tokens are used than the vocabulary has")
    if max(len(settings["layers"]), shape["queries"] * shape["key_heads"], shape["experts"] // 4) > 256:
        raise ValueError("too many layers, heads or experts")
    for i, layer in enumerate(settings["layers"]):
        fits(layer, layer_form(layer, shape, listed), f"layer {i}")
    if ("chunk" in settings) != ("warmth" in settings):
        raise ValueError("chunk and warmth come together")
