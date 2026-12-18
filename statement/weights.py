# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Whether a model's files have the sizes, kinds of layers and angles that a member's text gives (spec/MODELS.md, Membership).

python3 -m statement.weights MEMBER MODEL FOLDER    FOLDER has converted weights, or in bf16 a checkpoint
"""

import json
import sys
from pathlib import Path

from statement.budgets import up
from statement.spec import Error, get, kind, nodes

HYBRID = dict(  # as a checkpoint of Nemotron's kind names them
    zip(
        "queries key_heads experts neurons heads groups chosen latent shared gain epsilon width pattern".split(),
        "num_attention_heads num_key_value_heads n_routed_experts moe_intermediate_size mamba_num_heads n_groups num_experts_per_tok moe_latent_size "
        "moe_shared_expert_intermediate_size routed_scaling_factor layer_norm_epsilon hidden_size hybrid_override_pattern".split(),
    )
)
KINDS = dict(int_transformer="ints", int_hybrid="super", int_general="wide", bf16="exact")


def real(x):
    return float("{1}e{2}".format(*x))


def one(what, values):
    if len(found := [*{repr(x): x for x in values}.values()]) > 1:
        raise Error(f"the files have room for one {what}")
    return found[0] if found else {}


def frequencies(head):
    from functions.exact.families import rotation

    if kind(turn := get(head, "pos")) != "node":
        return []
    told = {"rope_theta": real(get(turn, "theta")), "rope_type": "default"}
    if (scaling := get(turn, "scaling")) != "none":
        told |= {key: real(x) for key, x in scaling[2][:3]} | {"rope_type": "llama3", "original_max_position_embeddings": get(scaling, "original_context")}
    return rotation(told, get(head, "head_dim"))[0]


def settings(family, own):
    """What a member's text says of the files for this family, in the keys of their settings. Numbers that a spec has in other units aren't compared."""
    layers = [{x[1]: x for x in layer[1]} for layer in get(own, "layers")[1]]
    each = lambda name: [layer[name] for layer in layers if name in layer]
    heads, routed, width = each("Attention"), each("MoE"), get(own, "d_model")
    words = {} if (n := get(own, "used_tokens")) == "private" else {"vocabulary": get(own, "vocab") if n == "all" else n}
    if family == "wide":
        return {"layers": [{"router": "MoE" in layer} if "TiledMLP" not in layer else {} for layer in layers], "words": words}
    size = lambda x, key: get(get(x, key), "hidden")
    sizes = one("shape of heads", [dict(queries=get(x, "heads"), key_heads=get(x, "kv_heads")) for x in heads])
    sizes |= one("shape of experts", [dict(experts=get(x, "experts"), neurons=size(x, "expert")) for x in routed])
    reals = lambda **given: {key: real(x) for key, x in given.items() if kind(x) == "real"}
    epsilon = reals(epsilon=dict(dict(own[2]).get("norm", own)[2]).get("eps"))
    if family in ("super", "hybrid"):
        sizes |= one("state space", [dict(heads=get(x, "heads"), groups=get(x, "groups")) for x in each("Mamba2")])
        sizes |= one("router", [dict(chosen=get(x, "top_k"), latent=get(x, "latent"), shared=size(x, "shared")) for x in routed])
        pattern = "".join(dict(Mamba2="M", Attention="*", MoE="E", MLP="-")[name] for layer in layers for name in layer)
        sizes |= epsilon | reals(gain=one("gain", [dict(x[2]).get("gain") for x in routed])) if family == "hybrid" else {}
        return sizes | {"width": width, "pattern": pattern, "ends": words}
    turns = [get(x, "pos") != "none" for x in heads]
    turn = one("rotation", [get(x, "pos") for x in heads if get(x, "pos") != "none"])
    if family == "exact":
        found = dict(width=width, rotary=turns, routed=[i for i, layer in enumerate(layers) if "MoE" in layer])
        found |= {"frequencies": (max(map(frequencies, heads)) + [0] * 64)[:64]}
        found = {key: x for key, x in found.items() if turn != "private" or key in ("width", "routed")}
        return found | words | epsilon | {key: sizes[key] for key in ("queries", "key_heads")}
    sizes |= {"width": width, "queries": sizes["queries"] // sizes["key_heads"]} | one("size of dense layers", [{"dense": get(x, "hidden")} for x in each("MLP")])
    return {
        "shape": sizes,
        "rotary": reals(theta=kind(turn) == "node" and get(turn, "theta")),
        "words": words,
        "layers": [{"rotary": x, "router": "MoE" in layer} for x, layer in zip(turns, layers)],
    }


def differences(said, own, path=""):
    if isinstance(said, dict) or isinstance(said, list) and len(said) == len(own):
        pairs = [(key, x, own.get(key)) for key, x in said.items()] if isinstance(said, dict) else zip(range(len(own)), said, own)
        return [line for key, x, y in pairs for line in differences(x, y, f"{path}/{key}")]
    return [f"{path}: the text has {said}, the files {own}"[:200]] * (said != (bool(own) if type(said) is bool else own))


def own_settings(family, folder):
    """What the files say of themselves."""
    from functions.ends.rules import VOCABULARY
    from functions.exact.families import Model
    from functions.super.rules import own as told

    if family == "super":
        return told(folder)
    own = json.loads((folder / ("settings.json" if family in ("ints", "wide") else "config.json")).read_text())
    if family == "hybrid":
        return {key: own.get(name) for key, name in HYBRID.items()} | {"ends": {"vocabulary": own.get("vocab_size")}}
    if family != "exact":
        return own | {"words": {"vocabulary": (words := own.get("words", {})).get("used", words.get("vocabulary", VOCABULARY))}}
    model, names = Model(None, own), dict(epsilon="rms_norm_eps", queries="num_attention_heads", key_heads="num_key_value_heads")
    return model.about | {"routed": [*model.routed]} | {key: model.config[name] for key, name in names.items()}


def by_layer(own, c):
    """The text and the files, for the form of spec/WEIGHTS.md, section 3."""
    from functions.exact.families import rotation
    from statement.floats import sort_of

    layers, n = [(*x[1], None)[:2] for x in get(own, "layers")[1]], c["num_hidden_layers"]
    said = dict(hidden_size=get(own, "d_model"), vocab_size={"all": get(own, "vocab")}.get(x := get(own, "used_tokens"), x), layers=[])
    said |= {"rms_norm_eps": real(x) for x in [dict(dict(own[2]).get("norm", own)[2]).get("eps")] if kind(x) == "real"}
    names = {"*": "heads queries kv_heads key_heads", "M": "heads heads groups groups", "E": "experts experts", "G": "experts num_local_experts"}
    for layer in layers:
        said["layers"].append(row := {"blocks": "".join(map(sort_of, layer))})
        for x in layer:
            words = names.get(sort := sort_of(x), "").split()
            row |= {HYBRID.get(key, key): get(x, field) for field, key in zip(words[::2], words[1::2])}
            row |= {"E": lambda: {"top_k": get(x, "top_k")}, "G": lambda: {"unit": get(x, "normalize") == "unit"}}.get(sort, dict)()
            if sort == "*" and get(x, "pos") != "private":
                row |= dict(frequencies=frequencies(x), late=get(x, "temperature") != "none")
    blocks = c.get("blocks_by_layer") or ["*" + "DG"[i in c["moe_layers"]] for i in range(n)]
    told = zip(blocks, c["rope_by_layer"], c["late_by_layer"], c.get("picks_by_layer", [0] * n), strict=True)
    files = [c | dict(blocks=a, frequencies=rotation(b, 128)[0] if b else [], late=late, top_k=k, unit=i in c["unshared_layers"]) for i, (a, b, late, k) in enumerate(told)]
    if len(files) != len(layers):
        raise Error(f"the text has {len(layers)} layers, the files {n}")
    return {key: x for key, x in said.items() if x != "private"}, c | {"layers": files}


def padded(family, x):
    """Neurons that give 0 fill a step, in a text or in files."""
    if family == "ints":
        return x | {"shape": x["shape"] | {key: up(n, step := 128 * up(n, 8192)) * step for key in ("dense", "neurons") if (n := x["shape"].get(key))}}
    return x | {key: up(x[key], 256) * 256 for key in x.keys() & {"neurons", "shared"} if family == "super"}


def held(numerics, own, folder):
    family = "hybrid" if numerics == "bf16" and any(x[1] == "Mamba2" or get(x, "latent") != "none" for x in nodes(own, "Mamba2", "MoE")) else KINDS[numerics]
    try:
        if numerics == "bf16" and (c := json.loads(Path(folder, "config.json").read_text())).keys() & {"rope_by_layer", HYBRID["pattern"]} == {"rope_by_layer"}:
            if found := differences(*by_layer(own, c)):
                raise Error(*found)
            return
        files = own_settings(family, Path(folder))
    except FileNotFoundError as why:
        raise Error(f"the files aren't of this model's kind ({numerics}): {why.filename} is missing")
    if found := differences(*(padded(family, x) for x in (settings(family, own), files))):
        raise Error(*found)


if __name__ == "__main__":
    from statement import members, specified

    len(sys.argv) == 4 or sys.exit(__doc__)
    try:
        own, s = specified.load(sys.argv[1], member=True), specified.load(sys.argv[2])
        held(get(members.converted(own, s)[0].families[0].fields, "numerics"), own.families[0].fields, sys.argv[3])
    except specified.FAULTS as why:
        sys.exit("\n- ".join(["refused:", *(str(Error(x)) for x in why.args or ["the files aren't of this model's kind"])]))
