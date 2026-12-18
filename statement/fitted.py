# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""From a converter's numbers to a model text with its files, and back (spec/MODELS.md).

    python3 -m statement.fitted CONVERTED OUT [CONTEXT]    writes OUT/model and the files that it names, from settings.json
"""

import json
import re
import sys
from decimal import Decimal
from itertools import count
from pathlib import Path
from textwrap import wrap

from functions.ends.rules import VOCABULARY, lines_for
from functions.ints import joined, schema, shapes
from functions.ints.cells import exp_cells, wider
from functions.ints.curves import SIGMOIDS, listed_sigmoid as sigmoid
from functions.ints.settings import BY_STEP, CODES, GROUP, HEAD, fine_head, logit_bits, weight_bits
from plan.program import round_up
from statement.arrays import placed
from statement.spec import start
from statement.syntax import shown
from statement.turns import whole_factors
from statement.values import FORMATS, LANGUAGES, Error, digest, get, kind, parts, real, set_fields

CODE_WORDS = dict(zip(CODES, ("code10x2", "code9x3", "code11x2", "code11x3")))
PLANES = "one low above below over under code top gates".split()
EXPS = dict(exp16=(True,), exp18=(False, wider))
STILL = dict(theta=10000.0, amplitude=512)  # if no layer turns
LABELS = {"MoE.shared": "shared", "MoE.expert": "expert"} | dict(Attention="attention", Mamba2="mamba", MoE="moe", MLP="mlp", TiledMLP="tiled", RoPE="rope")
SAID = "head_dim top_k weight length floor state conv latent pos router normalize softmax act tile chunk block first_kv table scan".split()  # These stay in the text.
OWN = {"none", "private"}  # Lists by layer don't have these.
OPEN = {*"private implied any commit_proof var upto or product times piecewise_bits range".split()}
UNSAID = "extra carry finer down bits sum gate_sum column spread floor counts".split()


def items(x):
    return ("list", tuple(map(items, x))) if type(x) is list else x


def bare(x):
    return [*map(bare, x[1])] if kind(x) == "list" else x


def node(name, **given):
    return "node", name, tuple((key, items(given.get(key, f.default))) for key, f in LANGUAGES["int_transformer"].nodes[name].items())


def decimal(x):
    return real(f"{Decimal(repr(x)):f}")


def warmth(n, even):
    return whole_factors(0.1, 1 if even else n, joined.WARMTH_BITS) * (n if even else 1)


def halving(bits):
    return [1 << e for e in range(bits, -1, -1)]


def repeats(items):
    """The list as a sum of runs."""
    runs, at = [], 0
    while at < len(items):
        times = lambda n: next(k for k in count(1) if items[at + k * n : at + k * n + n] != items[at : at + n])
        n = max(range(1, 13), key=lambda n: (n * times(n) * (times(n) > 1), -n))
        if (k := times(n)) == 1 and runs and runs[-1][0] == 1:
            runs[-1][1].append(items[at])
        else:
            runs.append((k, items[at : at + n]))
        at += k * n
    return " + ".join(f"{k} * " * (k > 1) + f"[{', '.join(x)}]" for k, x in runs) or "[]"


def is_call(x):
    return kind(x) == "node" and x[1] not in FORMATS


class Text:
    """Of a closed model. What a text may leave out goes to the file of constants."""

    def __init__(self, model):
        layers, ends = [x[1] for x in get(model, "layers")[1]], [get(model, key) for key in ("embedding", "head")]
        self.nodes, self.n, self.names, self.columns, self.constants = LANGUAGES[get(model, "numerics")].nodes, len(layers), {}, {}, {}
        for i, x in (*((None, x) for x in ends), *((i, x) for i, layer in enumerate(layers) for x in layer)):
            self.note(x, x[1], i)
        self.fields = {key: shown(x) for key, x in set_fields(model) if key not in ("embedding", "head", "layers")}
        self.fields |= {x[1].lower(): own for x in ends if (own := self.call(x, x[1])) != x[1]}
        self.fields["layers"] = repeats([f"[{', '.join(self.call(x, x[1]) for x in layer)}]" for layer in layers])

    def note(self, x, path, i):
        for key, y in x[2]:
            self.note(y, f"{path}.{key}", i) if is_call(y) else self.columns.setdefault(f"{path}.{key}", {}).update({i: y})

    def value(self, x, path, f, is_needed):
        """Its text, if it is written."""
        column, calls = self.columns.get(path, {}), [y for y in f.types if y in self.nodes and y[0].isupper() | (y not in ("int", "range"))]
        if is_call(x):
            return shown(x) if path.endswith("expert.up") else own if (own := self.call(x, path)) != x[1] or f.types != [x[1]] else None
        if {"size", "size0", "|", "flag", "real", "fmts"} & {*f.types} or kind(x) == "var" or x == "private" or calls[1:] or path.rpartition(".")[2] in SAID and kind(x) != "list":
            return None if x == f.default else f"{Decimal(shown(x)):f}" if kind(x) == "real" else shown(x)
        if len(alike := {*column.values()}) > 1 and (x in OWN or f.default == "none" and OWN & alike):
            return None if x == f.default else shown(x)
        if not is_needed:
            listed = repeats([shown(column.get(i, "none")) for i in range(self.n)])
            return f"by_layer({listed})" if len(alike) > 1 else None if x == f.default else shown(x)
        plain = lambda y: [] if y in OWN and len(alike) > 1 else shown(y) if kind(y) == "node" else bare(y)
        self.constants |= {path: plain(x)} if len(alike) == 1 else {path + "[]": [plain(column.get(i, "none")) for i in range(self.n)]}

    def call(self, x, path):
        needed = lambda key, f: f.default is None or f.default == "none" and "none." not in f.types and get(x, key) != "none"
        own = ((key, f, self.value(get(x, key), f"{path}.{key}", f, needed(key, f))) for key, f in self.nodes[x[1]].items())
        words = [key if f.types == ["flag"] else f"{key} = " * (not f.first) + y for key, f, y in own if y]
        if not words or not (label := LABELS.get(path) or LABELS.get(x[1])):
            return x[1] + f"({', '.join(words)})" * bool(words)
        free = (y for y in (label + str(n) * (n > 1) for n in count(1)) if y not in self.names.values())
        return self.names.get(text := f"{x[1]}({', '.join(words)})") or self.names.setdefault(text, next(free))


def printed(model, name, variables={}, requires=()):
    """Text and files."""
    t = Text(model)
    file = json.dumps(t.constants, sort_keys=True, separators=(",", ":")).encode()
    lines = [f"private {key}" + f" = {shown(x)}" * (x != "private") for key, x in variables.items()]
    lines += (f"{key} = {x}" for x, key in t.names.items())
    fields = {"used_tokens": "all"} | t.fields if variables else t.fields
    first, *more = (f"{key} = {fields[key]}" for key, _ in model[2] if key in fields)
    own = [first, f'constants = file("constants", 0x{digest(file)})']
    own += [*more[:-1], *lines, more[-1], *requires]
    return f"model {name} {{\n" + "".join(wrapped("  " + x) for x in own) + "}\n", {"constants": file}


def wrapped(line):
    """Lines end between fields."""
    lines = wrap(re.sub(r"(?<!,) |(?<=,) (?!\w+ =)", "~", line), 120, subsequent_indent=" " * 6, break_long_words=False)
    return "\n".join(lines).replace("~", " ") + "\n"


def rows(x, n):
    return [x[i : i + n] for i in range(0, len(x), n)]


def curve(x, out_bits=None):
    if "cells" in x:
        for word, how in EXPS.items():
            if x == exp_cells(x["cell"] + 1, *how):
                return node(word, shift=x["cell"])
    elif (word := f"sigmoid{out_bits}") in SIGMOIDS and x == sigmoid(word, x["low"]):
        return node(word, shift=x["low"])
    plane = lambda name: [PLANES.index(name.rstrip("0123456789").replace("gap", "low")), int(re.sub(r"\D", "", name) or 0)]
    forms = {key: [sorted(plane(y) + [c] for y, c in form.items() if c) for form in x[key]] for key in ("gates", "forms")}
    cells = {key: x[key] for key in x.keys() & {"cells", "pins", "lengths", "rule"}}
    return node("bit_curve", shift=x.get("low", x.get("cell")), offset=x.get("offset", 0), out_bits=out_bits or "none", **cells, **forms)


def unsaid(x, path):
    """The settings that have no word."""
    if type(x) is dict:
        for key, y in x.items():
            if key in UNSAID and f"{path}.{key}" not in ("layers.bits", "bits.down", "v.bits", "router.bits", "join.finer") or (key, y != 1) == ("boost", True):
                raise Error(f"the setting {path}.{key} has no word in a model with public numbers")
            unsaid(y, key)
    for y in x if type(x) is list else ():
        unsaid(y, path)


def public(s, context=None):
    """The model in int_transformer that has these settings as public numbers."""
    unsaid(s["layers"], "layers"), unsaid(s["start"], "start")
    try:
        schema.check(s, False)
    except ValueError as why:
        raise Error(str(why))
    shape, chunk, words = s["shape"], s.get("chunk"), {"vocabulary": VOCABULARY, "start": None} | s.get("words", {})
    if words.get("lines") not in (None, round_up(words["vocabulary"], 256), lines_for(words["vocabulary"])):
        raise Error("the setting words.lines doesn't follow from the vocabulary")
    coded = lambda most: node("CodedLinear", weights=node("int", width=8), max_sum=most, nonlinearity_bound="standard")
    weights = lambda key, layer={}: node("int", width=weight_bits(key, s, layer))
    rope = node("RoPE", theta=decimal(s["rotary"]["theta"]), amplitude=s["rotary"]["amplitude"], table="nearest", period=chunk or "none")

    def norm(x, code=s.get("code", "TWO")):
        if x["target"] % 2 ** x["shift"]:
            raise Error("a norm's target is no multiple of 2^shift")
        out = node("clamped", bits=CODES[code].bits + 3, saturating_bits=x["top"], flag="symmetric" if x.get("unsigned") else "signed")
        own = dict(eps=x["eps"], target_norm=x["target"] >> x["shift"], shift=x["shift"], residual_gain=x.get("gain", "none"))
        return node("RMSNorm", **own, out=out, code=CODE_WORDS[code])

    def attention(layer):
        softmax, place = curve(layer["exp"]), {"pos": rope if layer["rotary"] else "none"}
        if chunk:
            join = layer.get("join", dict(live=0, finer=0))
            own = dict(rescale_factors=join.get("weights", halving(join["live"])), rescale_bits=join["live"], guard_bits=join["finer"])
            softmax = node("blockwise", curve=softmax, chunk=chunk, block=join.get("keys", chunk), own_chunk="blocks", **own)
            late = "none" if even else node("log_position", scale=real("0.1"), floor=chunk)
            place |= {"mask": node("chunked", length=chunk)} if layer["rotary"] else {"temperature": late}
        return node(
            "Attention",
            heads=shape["queries"] * shape["key_heads"],
            kv_heads=shape["key_heads"],
            head_dim=HEAD,
            qkv=coded(s["sum"]),
            first_kv=weights("first_k"),
            **place,
            **{f"{x}_scale": rows(layer[x]["scale"], HEAD // 2) for x in "qk"},
            **{f"{x}_shift": layer[x]["shift"] for x in "qkv"},
            **{f"{x}_spectral_bound": layer[x].get("reach", "none") for x in "qk"},
            v=node("clamped", bits=layer["v"]["bits"], saturating_bits=layer["v"]["top"], flag="signed"),
            softmax=softmax,
            pv_scale=layer["o"]["scale"],
            pv_shift=layer["o"]["shift"],
            out=node("Linear", weights=weights("o", layer)),
            out_scale=layer["o"]["weight"],
            norm=norm(layer["inner"], layer["inner"].get("code", "THREE")),
        )

    def mlp(layer, half, **more):
        groups = half["groups"]
        return node(
            "MLP",
            hidden=GROUP * len(groups),
            gated=True,
            gate_up=coded(s["sum"]),
            gate_scale=[g["gate"] for g in groups],
            act=node("piecewise", steps=half["stages"], curves=[[g[x] for x in ("cut", "line", *BY_STEP)] for g in groups]),
            shift=half["shift"],
            down=node("Linear", weights=weights("down", layer)),
            down_scale=[half["weight"]] * (len(groups) - 1) + [half["weight"] * half.get("loud", 1)],
            **more,
        )

    def neurons(layer):
        end = dict(residual_scale=layer["keep"], norm=norm(layer["outer"]))
        if not (router := layer["router"]):
            return mlp(layer, *layer["halves"], **end)
        own = dict(router=node("Linear", weights=weights("router", layer)), gate=curve(router["sigmoid"], router["bits"]))
        own |= {key: mlp(layer, half) for key, half in zip(("shared", "expert"), layer["halves"])}
        return node("MoE", experts=shape["experts"], top_k=1, weight="on_input", **own, **end)

    if chunk and s["warmth"] != warmth(len(s["warmth"]), even := len({*s["warmth"]}) == 1):
        raise Error("the setting warmth isn't that of log_position")
    proj = dict(proj=node("Linear", weights=weights("head")), max_logit=s["logit"]) if fine_head(s) else dict(proj=coded(s["logit"]))
    return node(
        "model",
        numerics="int_transformer",
        range_check="keygen",
        vocab=words["vocabulary"],
        used_tokens=words["used"] if words.get("used", words["vocabulary"]) < words["vocabulary"] else "all",
        d_model=shape["width"],
        context=context or (chunk * (len(s["warmth"]) - 1) if chunk else joined.CHUNK - 1),
        embedding=node("Embedding", weights=weights("embedding"), norm=norm(s["start"])),
        head=node("Head", **proj, scale=1, shift=s["unit"] - 10, mask_bits=logit_bits(s) - 1),
        layers=[[attention(x), neurons(x)] for x in s["layers"]],
    )


def written(settings, context=None, name="Converted"):
    """Its text, and its files by name. It takes settings, or their folder."""
    own = settings if type(settings) is dict else json.loads(Path(settings, "settings.json").read_text())
    if own is not settings and (most := shapes.told(settings).get("context", context)) != context:
        if context and context > most:
            raise Error(f"context = {context}: the model's attention changes or ends past {most} positions")
        context = context or most
    return printed(public(own, context), name)


def seen(x):
    """In dicts and lists. A constructor's name is under the key 0. A layer that sees one segment reads no weights."""
    if kind(x) != "node":
        return float(shown(x)) if kind(x) == "real" else x
    x = {0: x[1]} | {key: seen(y) for key, y in x[2]}
    if x.get("mask", "causal") != "causal" and x["softmax"].get("block") == x["mask"]["length"]:
        x["softmax"] |= dict(rescale_factors=[1], rescale_bits=0, guard_bits=0)
    return x


def layered(fields, s):
    layers = [[seen(placed(y, i, s)) for y in x[1]] for i, x in enumerate(get(fields, "layers")[1])]
    return {0: "model"} | {key: seen(placed(x, None, s)) for key, x in fields[2] if key != "layers"} | {"layers": layers}


def unlike(x, y):
    """The first field in which they differ."""
    if type(x) is list and type(x[0]) in (list, dict):
        return next(filter(None, map(unlike, x, y)), None)
    for key in x if type(x) is dict else ():
        if x[key] != y.get(key):
            inner = type(x[key]) is type(y.get(key)) and (type(x[key]) is dict or key == "layers") and unlike(x[key], y[key])
            return inner or key and x[0] not in FORMATS and f"{x[0]}.{key}"


def curve_of(x):
    if x[0] != "bit_curve":
        return exp_cells(x["shift"] + 1, *EXPS[x[0]]) if x[0] in EXPS else sigmoid(x[0], x["shift"])
    names = PLANES if x["cells"] == "none" else ["one", "gap", *PLANES[2:]]
    forms = {key: [{names[k] + str(i) * (k > 0): c for k, i, c in form} for form in x[key]] for key in ("gates", "forms")}
    if x["cells"] == "none":
        return {"low": x["shift"], "offset": x["offset"]} | forms
    forms["forms"][-1] = dict.fromkeys(["one", "top0", *(f"gates{i}" for i in range(len(x["gates"])))], 0) | forms["forms"][-1]
    return {key: x[key] for key in ("pins", "cells", "lengths", "rule")} | {"cell": x["shift"]} | forms


def settings(s, toy=False):
    """Those of a model with range_check = keygen, which the planner reads. It refuses a text that they wouldn't give back."""
    for x, key, y in ((x, *field) for x in parts(s.families[0].fields) if kind(x) == "node" for field in x[2]):
        if s.union or {y, kind(y), y[1] if kind(y) == "node" else key == "theta" and y == "none" and "any"} & OPEN:
            raise Error(f"{x[1]}.{key} = {shown(y)[:40]} isn't offered with range_check = keygen")
    own, codes = layered(s.families[0].fields, s), {word: code for code, word in CODE_WORDS.items()}
    bits = lambda a, n: {"o": a["out"]["weights"]["width"], "down": n.get("shared", n)["down"]["weights"]["width"]}
    one = lambda values, other: next(iter(values), other)

    def norm(x):
        more = {"code": codes[x["code"]]} if x["residual_gain"] == "none" else {"gain": x["residual_gain"]}
        return (
            {"eps": x["eps"], "target": x["target_norm"] << x["shift"], "shift": x["shift"], "top": x["out"]["saturating_bits"]}
            | more
            | ({"unsigned": 1} if x["out"]["flag"] == "symmetric" else {})
        )

    def half(x):
        groups = [dict(zip(("gate", "cut", "line", *BY_STEP), (gate, *row))) for gate, row in zip(x["gate_scale"], x["act"]["curves"], strict=True)]
        weight, *_, last = x["down_scale"] * 2
        return dict(stages=x["act"]["steps"], groups=groups, shift=x["shift"], weight=weight, loud=max(last // max(weight, 1), 1))

    def join(x, turns):
        listed = {} if x["rescale_factors"] == halving(x["rescale_bits"]) else {"weights": x["rescale_factors"]}
        keys = {} if x["block"] == x["chunk"] else {"keys": x["block"]}
        return {"join": {"live": x["rescale_bits"], "finer": x["guard_bits"]} | keys | listed} if keys or not turns else {}

    def layer(a, n):
        side = lambda x: {"scale": sum(a[x + "_scale"], []), "shift": a[x + "_shift"]} | ({} if a[x + "_spectral_bound"] == "none" else {"reach": a[x + "_spectral_bound"]})
        gate, long = n.get("gate"), a["softmax"][0] == "blockwise"
        return (
            {"rotary": a["pos"] != "none", "q": side("q"), "k": side("k")}
            | {"v": {"shift": a["v_shift"], "bits": a["v"]["bits"], "top": a["v"]["saturating_bits"]}}
            | {"exp": curve_of(a["softmax"]["curve"] if long else a["softmax"])}
            | {"o": {"scale": a["pv_scale"], "shift": a["pv_shift"], "weight": a["out_scale"]}, "inner": norm(a["norm"])}
            | {"router": gate and {"bits": gate.get("out_bits") or int(gate[0][-2:]), "sigmoid": curve_of(gate)}}
            | {"halves": [half(n["shared"]), half(n["expert"])] if gate else [half(n)]}
            | ({} if bits(a, n) == usual else {"bits": bits(a, n)})
            | {"keep": n["residual_scale"], "outer": norm(n["norm"])}
            | (join(a["softmax"], a["pos"] != "none") if long else {})
        )

    (a, n), head, usual = own["layers"][0], own["head"], bits(*own["layers"][-1])
    dense, routed = ([n for _, n in own["layers"] if n[0] == name] for name in ("MLP", "MoE"))
    rope, fine = one((a["pos"] for a, _ in own["layers"] if a["pos"] != "none"), STILL), head["proj"][0] == "Linear"
    words = dict(vocabulary=own["vocab"], lines=round_up(own["vocab"], 256) if toy else lines_for(own["vocab"]), start=start(s))
    found = {
        "shape": dict(width=own["d_model"], queries=a["heads"] // a["kv_heads"], key_heads=a["kv_heads"])
        | dict(dense=one((x["hidden"] for x in dense), GROUP), neurons=one((x["expert"]["hidden"] for x in routed), GROUP))
        | dict(experts=one((x["experts"] for x in routed), 8)),
        "sum": a["qkv"]["max_sum"],
        "logit": head["max_logit"] if fine else head["proj"]["max_sum"],
        "start": norm(own["embedding"]["norm"]),
        "unit": head["shift"] + 10,
        "layers": [layer(*x) for x in own["layers"]],
        "rotary": {key: rope[key] for key in STILL},
        "code": codes[own["embedding"]["norm"]["code"]],
        "bits": usual
        | dict(router=one((x["router"]["weights"]["width"] for x in routed), 15), embedding=own["embedding"]["weights"]["width"])
        | ({"head": head["proj"]["weights"]["width"]} if fine else {}),
        "words": words | ({} if own["used_tokens"] == "all" else {"used": own["used_tokens"]}),
    }
    if chunk := a["softmax"].get("chunk"):
        found |= {"chunk": chunk, "warmth": warmth(max(1 - -own["context"] // chunk, (joined.CHUNKS + 1) * (chunk == joined.CHUNK)), any(a["pos"] == a["temperature"] for a, _ in own["layers"]))}
    if own != (due := layered(public(found, own["context"]), s)):
        raise Error(f"{unlike(own, due)}: this value isn't offered with range_check = keygen, or not beside the model's others")
    return found


def read(text, files):
    """What written gives, as a Spec."""
    from statement.specified import spec, with_files

    return with_files(spec.read(text), {digest(x): x for x in files.values()})


def write(out, text, files):
    Path(out).mkdir(parents=True, exist_ok=True)
    for name, data in (files | {"model": text.encode()}).items():
        Path(out, name).write_bytes(data)


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__)
    write(sys.argv[2], *written(sys.argv[1], *map(int, sys.argv[3:])))
