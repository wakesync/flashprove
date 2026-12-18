# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Whether a checkpoint's sizes and words let it join a class. It reads no weights.

    python3 -m functions.menu.look CLASS CHECKPOINT

CHECKPOINT needs only its config.json. The exit code is 0 if the sizes fit and 1 if not. Values can still rule a model out (member.py).
"""

import re
import sys
from itertools import product
from pathlib import Path

from functions.ints import shapes
from functions.ints.known import ASIDE, IDLE, PARTS, Misfit, agreed, hollow, renamed, tensors_of, words_of
from functions.ints.settings import GROUP, HEAD
from functions.ints.takes import DEEPEST
from functions.ints.wide import FINER, usual
from functions.menu import classes, required
from functions.menu.broad import ANGLES
from functions.menu.rules import Menu, engine, tiles_for
from functions.menu.hybrid import LOGIT, MOST_EPSILON
from functions.menu.takes import WIDEST, unserved
from plan.program import ceil_div, round_up
from plan.rooms import Mask
from statement import source

MIXED = re.compile(
    r"""backbone\.layers\.\d+\.(norm\.weight|mixer\.((experts\.\d+\.|shared_experts\.)(up|down)_proj\.weight|(fc[12]_latent|in|out|[qkvo])_proj\.weight|(norm|gate|conv1d)\.weight
                         |gate\.e_score_correction_bias|conv1d\.bias|A_log|D|dt_bias))|backbone\.(embeddings|norm_f)\.weight|lm_head\.weight""",
    re.X,
)
TENSORS = {"ints": (re.compile(r"(language_model|model|lm_head)\..*(weight|proj)"), ["BF16"]), "super": (MIXED, ["BF16", "F32"])}
SPREAD = 5120, 4096, 2560, 2048, 1024


def check_hybrid(words):
    """What int_hybrid takes in no class."""
    source.text(words)
    pattern, get, n = words["hybrid_override_pattern"], words.get, 1 / words["layer_norm_epsilon"]
    asked = {
        "layers of attention or experts, each with a Mamba2 block ahead or not": re.fullmatch(r"(M?[E*])+", pattern),
        "a head that isn't tied to the embedding": not get("tie_word_embeddings"),
        f"eps up to 1 / {MOST_EPSILON}": n >= MOST_EPSILON,
    }
    if "M" in pattern:
        members, odd = divmod(get("mamba_num_heads"), get("n_groups"))
        asked |= {
            "Mamba2 with head_dim 64, state 128 and conv 4": [*map(get, ("mamba_head_dim", "ssm_state_size", "conv_kernel"))] == [64, 128, 4],
            "Mamba2 with up to 8 groups of an even number of heads up to 16": get("n_groups") <= 8 and members in range(2, 17, 2) and not odd,
            "eps times the heads of a group from 2^-18 on": n <= members << 18,
        }
    if "*" in pattern:
        asked |= {"head_dim 128": get("head_dim") == HEAD, "as many heads for each key": get("num_attention_heads") % get("num_key_value_heads") == 0}
    if "E" in pattern:
        asked |= {"experts with latent up to 1024 and normalize = chosen": get("norm_topk_prob") and 0 < (get("moe_latent_size") or 0) <= 1024}
    if missed := [what for what, met in asked.items() if not met]:
        raise Misfit(f"int_hybrid takes only {missed[0]}")


def hybrid_member(settings, words):
    """Without its numbers."""
    from functions.menu.fill import described
    from functions.super.released import shape

    if (n := words["vocab_size"]) > (room := settings["ends"]["vocabulary"]):
        raise Misfit(f"the model needs {n} tokens, and the class has {room}")
    own = described(settings, shape(words, settings["rooms"]["latent"])) | classes.NO_ENDS
    return as_written(settings, own) if "pattern" in settings else own


def as_written(settings, model):
    """With the kinds of blocks and the logits' scale that the class's text fixes. What it leaves open stays."""
    from functions.menu.crowd import Mask, line
    from functions.menu.least import solved

    line(settings, model)
    layers, masks = classes.sizes(settings, model)["kinds"], {name: x.live for name, x in Mask.made.items() if not x.unit}
    solve = lambda given: next(solved(settings, "super", len(layers), {}, given), None)
    if not (found := solve(masks)):
        given, kinds = {name: x for name, x in masks.items() if not re.search(r"\d/(super/)?(narrow|wide|\w*bytes)$", name)}, ""
        if not solve(given):
            raise Misfit(OUTSIDE)
        for i, kind in ((i, kind) for i, layer in enumerate(layers) for kind in layer):
            key, other = dict(M=("wide", "N"), N=("narrow", "M"), E=("two_bytes", "F"), F=("three_bytes", "E")).get(kind, ("layer", ""))
            given[key] = int(bool(solve(given | {(key := f"mask/layer{i}/super/{key}"): 1})))
            kinds += kind if given[key] else other
        found, model = solve(given), model | {"config": model["config"] | {"downs": kinds}}
    gain = found.get("pin/model/gain", [[2 ** (classes.UNIT - LOGIT)]])[-1][-1]
    return model | {"config": model["config"] | {"logit": classes.UNIT + 1 - int(gain).bit_length()}}


def family_of(settings, words):
    """Refuses what the plainest sizes already rule out."""
    kind = words["model_type"]
    family = {"nemotron_h": "super", "gemma4_text": "gained"}.get(kind, "wide")
    if not shapes.unread(words | {"quantization_config": None}) and "ints" in settings.get("families", settings["usual"]):
        family = "ints"
    if family not in settings["usual"]:
        raise Misfit(f"the class has no family {family}, which a model of type {kind} needs")
    if family != "wide" and words.get("quantization_config"):
        raise Misfit("quantized weights aren't read: take the release in bf16")
    if family == "super":
        return check_hybrid(words) or family
    for what, key, more, room in (
        ("layers", "num_hidden_layers", 0, settings["layers"]),
        ("channels", "hidden_size", 32 * (family == "wide"), settings["rooms"]["width"]),
        ("tokens", "vocab_size", -64 * (family == "gained"), settings["ends"]["vocabulary"]),
    ):
        if (n := words.get(key, 0) + more) > room:
            raise Misfit(f"the model needs {n} {what}, and the class has {room}")
    return family


class Counted(Menu):
    def count_pages(self, *groups):
        self.pages = {}
        super().count_pages(*groups)
        late, fewer = len(self.ticks) - 1 - self.settings["layers"], self.settings.get("last_pages")
        for i, (along, rooms) in enumerate(zip(sorted(self.roomier, reverse=True), self.settings["pages"])):
            prescribed, hashed = rooms[-2:]
            prescribed = min(prescribed, fewer[min(late, len(fewer) - 1)][i]) if late >= 0 and fewer else prescribed
            for kind, [need], room in zip(
                ("prescribed", "hashed"), (x or [0] for x in self.pages.get(along, ([], []))), (prescribed, hashed)
            ):
                if need > room:
                    raise Misfit(
                        f"the model needs {need} {kind} pages of {along} places in a tick, and the class has {room}"
                    )

    def far_ticks(self, kept):
        super().far_ticks(kept)
        for pages, rooms in zip(self.far_pages.values(), self.settings.get("far_pages", ())):
            for along, room in zip(self.roomier, rooms):
                if (need := pages[along]) > room:
                    raise Misfit(f"the model needs {need} pages of {along} places in a far tick, and the class has {room}")

    @property
    def roomier(self):
        return (tokens := self.settings["slots"] * self.settings["positions"]), tokens // 32


def check_kernels(settings, model):
    """The GPU prover takes fewer sizes than the rooms do."""
    if why := unserved(settings, model):
        raise Misfit(why)


def check_budgets(settings, model):
    """A spec's class has room for all members that keep its require lines."""
    check_kernels(settings, model)
    if "host" not in settings:
        return count_budgets(settings, model)
    Mask.made.clear()
    Menu(classes.in_room(classes.uncut(settings)), model, trial=True, plan=False, steps=False)
    if why := next(required.passed(settings), None):
        raise Misfit(why)


def count_budgets(settings, model):
    """A tick has so many pages, and a tree of weights so many rows of tiles."""
    for length in settings.get("lengths", [None]):
        room = classes.in_room(settings, length)
        room |= {"families": ["ints", model["family"]]} if classes.shut_out(room, model) else {}  # Its labels must fit too.
        Counted(room, model, trial=True, plan=False)
    options = (
        engine(False)
        | settings.get("engine", {})
        | {"tiles": tuple((bits, None) for bits, _ in settings["tiles"]["tree01"])}
    )
    for tree, needs in tiles_for(settings, options, model).items():
        for bits, need in needs:
            if need > (room := dict(settings["tiles"][tree]).get(bits, need)):
                raise Misfit(
                    f"the model needs {need} rows of tiles of 2^{bits} places for two layers' weights, and the class has {room}"
                )


def sketch(settings, model, frame):
    """The member that broaden.py would make of this model, without its numbers."""
    from functions.ints.families import Reader

    read, rooms = Reader(model, None, frame), settings["rooms"]
    if read.slots > 2:
        raise Misfit(f"the model's heads have {read.head} channels, and the class has room for {2 * HEAD}")
    if any(norms.o for norms in read.norms):
        raise Misfit("the model has norms on the outputs of attention and neurons, which the class's bounds don't hold")
    heads, dense, neurons, experts = zip(*map(read.most, range(read.layers)))
    chosen = model.config.num_experts_per_tok if any(experts) else 1
    for what, n, key in (
        ("heads of 128", max(heads), "heads"),
        ("dense neurons", max(dense), "dense"),
        ("neurons an expert", max(neurons), "neurons"),
        ("experts", max(experts), "ranked"),
        ("chosen experts", chosen, "ranks"),
    ):
        if n > rooms[key]:
            raise Misfit(f"the model needs {n} {what}, and the class has {rooms[key]}")
    if len({tuple(read.turning(i)[0].tolist()) for i in range(read.layers)}) > ANGLES:
        raise Misfit(f"the model's layers turn in more than {ANGLES} ways")
    least = min(settings.get("fixed", 0), classes.longest(settings))
    if short := [n for n in map(read.window, range(read.layers)) if n and n < least]:
        raise Misfit(f"the model has a window of {short[0]} keys, and the class takes {least} or more")
    shape = dict(
        width=frame["shape"]["width"],
        queries=1,
        key_heads=round_up(max(heads), 4),
        dense=max(dense),
        neurons=max(neurons) or GROUP,
        experts=round_up(max(*experts, rooms["ranks"]), settings["cards"]),
    )
    columns, layers = settings.get("columns", rooms["dense"]) // GROUP, []
    for i, norms in enumerate(read.norms):
        heads = {
            x: {"eps": 0, "target": 1 << FINER} | ({"weights": [1] * shape["key_heads"] * HEAD} if norms.q else {})
            for x in "qk"
        }
        more = usual(shape) | {
            "norms": usual(shape)["norms"] | heads,
            "angles": -1,
            "second": {"o": norms.parallel, "down": False},
            "chosen": chosen,
            "joined": read.slots > 1,
        }
        own = shape | {"dense": GROUP * round_up(n := dense[i] // GROUP, ceil_div(n, columns))}
        plain, routed = (member := classes.unfitted(settings, own, [0, 1], "wide", more=more))["settings"]["layers"]
        layers.append(routed | {"halves": plain["halves"] + routed["halves"][1:]} if experts[i] else plain)
    return member | {"settings": member["settings"] | {"shape": shape, "layers": layers}}


def released(settings, checkpoint):
    """The family, as far as it shows without the library."""
    check_tensors(family := family_of(settings, words_of(checkpoint)), checkpoint)
    return family


def check_tensors(family, checkpoint):
    if family in TENSORS and any(Path(checkpoint).glob("*.safetensors")):
        names, types = TENSORS[family]
        if odd := [
            f"{name} in {x['dtype']}"
            for name, x in tensors_of(checkpoint).items()
            if not (ASIDE.fullmatch(name) or names.fullmatch(name) and x["dtype"] in types)
        ]:
            raise Misfit(f"the converter doesn't read {odd[0]}")
        agreed(checkpoint, shapes.tensors(words := words_of(checkpoint)), words.get("tie_word_embeddings"))


def check_public(words, kind):
    own = shapes.public(words) if kind == "ten" else shapes.padded(words)
    if kind == "ten" and words["rope_theta"] % 1:
        raise Misfit("rope_theta is no whole number")
    for what, n, least in ("positions of plain attention", shapes.reach(words)["context"], 1024), ("tokens", words["vocab_size"], 512 * (kind == "ten")):
        if n < least:
            raise Misfit(f"the model has {n} {what}, and int_transformer takes {least} or more")
    for what, n, most in (
        ("layers", words["num_hidden_layers"], DEEPEST if kind == "ten" else 256),
        ("channels", own["width"], WIDEST),
        ("heads", own["queries"] * own["key_heads"], 254),
        ("neurons", max(own["dense"], own["neurons"]), 2**15),
        ("experts", own["experts"], 1024),
        ("tokens", words["vocab_size"], 2**18),
    ):
        if n > most:
            raise Misfit(f"the model has {n} {what}, and int_transformer takes {most}")


def in_floats(kind, words):
    """What bf16 doesn't take of a model of Llama 4's or Nemotron's type."""
    mixed, late = words["model_type"] == "nemotron_h", {"is": "log_position", "scale": 0.1, "floor": 8192, "offset": 1}
    if mixed and kind != "hybrid":
        return "Mamba2 or latent experts under keys that don't name them"
    for i, layer in enumerate(source.model(source.text(words))["layers"]):
        for x in layer:
            match x["is"]:
                case "Attention" if x["bias"] or x["head_dim"] > HEAD or x["head_dim"] < HEAD and (mixed or kind == "long"):
                    return "bias, or this head_dim"
                case "Attention" if kind == "long" and not (
                    [x["pos"], x["mask"], x["temperature"]] == [None, "causal", late]
                    if i % 4 == 3
                    else x["pos"] and not x["pos"]["scaling"] and x["mask"] == {"is": "chunked", "length": 8192}
                ):
                    return f"layer {i}: each fourth layer has pos = none and log_position(0.1, 8192), the others plain RoPE and chunked(8192)"
                case "Mamba2" if [x["head_dim"], x["state"], x["conv"]] != [64, 128, 4]:
                    return "Mamba2 with other head_dim, state and conv than 64, 128 and 4"
                case "MLP" if x["act"] != "silu":
                    return f"MLP with act = {x['act']}"
                case "MoE" if not (x["latent"] and x["normalize"] if mixed else x["top_k"] == 1 and x["expert"]["act"] == "silu"):
                    return "MoE in another form than top_k = 1 with silu, or latent with normalize = chosen"


def check_floats(kind, checkpoint, positions):
    """Sizes are held to the keys' spec, by fits and the filler."""
    words = words_of(checkpoint)
    if words["model_type"] in ("llama4_text", "nemotron_h"):
        if why := in_floats(kind, words):
            raise Misfit(f"bf16 doesn't take {why}")
    elif (
        kind == "long"
        or words["model_type"] not in ("llama", "mistral", "phi3")
        or words.get("hidden_act") != "silu"
        or any("bias" in name for name, _ in hollow(checkpoint, positions).named_parameters())
    ):
        raise Misfit("bf16 takes the types llama4_text and nemotron_h and, in short requests, llama, mistral and phi3 with silu and without biases")
    if not any(Path(checkpoint).glob("*.safetensors*")):
        return
    given = {renamed(name): x["dtype"] for name, x in tensors_of(checkpoint).items() if not ASIDE.fullmatch(name)}
    names = MIXED if words["model_type"] == "nemotron_h" else PARTS
    if odd := [name for name, x in given.items() if not names.fullmatch(name) or x != "BF16" and not re.search("A_log|correction", name)]:
        raise Misfit(f"bf16 doesn't read {odd[0]} in {given[odd[0]]}")
    if bool(words.get("tie_word_embeddings")) == ("lm_head.weight" in given) or names is MIXED and words.get("tie_word_embeddings"):
        raise Misfit("bf16 takes a head in the files only if it isn't tied to the embedding")
    if words["model_type"] in ("llama4_text", "nemotron_h"):
        agreed(checkpoint, shapes.tensors(words), words.get("tie_word_embeddings"))


def check_kind(kind, checkpoint, positions=1024):
    """For the versions without a class. The kinds are those of run/convert.py, and exact, long and hybrid in bf16."""
    if kind in ("exact", "long", "hybrid"):
        return check_floats(kind, checkpoint, positions)
    if kind == "other":
        return
    words = words_of(checkpoint)
    if kind in ("ten", "twelve"):
        return check_public(words, kind), check_tensors("ints", checkpoint)
    if words["model_type"] != "nemotron_h":
        raise Misfit(f"{kind} takes only the type nemotron_h")
    released({"usual": [kind]}, checkpoint)


def tried(settings, family):
    """Those on which score.py tries a member. Past a chunk it takes the shortest room."""
    far = [int(n) for n, x in settings.get("lengths", {}).items() if "chunks" in x and family not in x.get("without", ())]
    return min(far, default=classes.context(settings))


def check_far(settings, family, words):
    if (n := words.get("max_position_embeddings", 0)) < (far := classes.farthest(settings)):
        raise Misfit(f"the model is made for {n} positions, and the class serves {far}")
    if family == "ints" and shapes.reach(words)["far"] is None:
        raise Misfit("past 8,192 positions layers with RoPE see their chunk of 8,192, and late queries are scaled by 0.1 from there on, or not at all")


OUTSIDE = "its sizes and layers aren't those of a member of the spec"


def padded(settings, words):
    """The members to which the model can be padded, without their numbers. The first have widths that the converter turns whole, and that suit the norms best."""
    own = shapes.padded(words, settings["channels"], 4, 4 * settings["cards"], settings.get("columns", 2**15))
    routed = [i in source.routed(words) for i in range(words["num_hidden_layers"])]
    for width in dict.fromkeys([*(n for n in SPREAD if own["width"] <= n <= settings["rooms"]["width"]), own["width"]]):
        member = classes.unfitted(settings, own | {"width": width}, routed)
        for layer, turns in zip(member["settings"]["layers"], source.rotary(words)):
            layer["rotary"] = turns
        yield classes.with_heat(settings, member, **shapes.reach(words)) if "join" in settings else member


def look(settings, checkpoint):
    """The family, and the frame that the converter takes."""
    from functions.menu.crowd import whole

    family = released(settings, checkpoint)
    if not classes.serves(settings, family):
        raise Misfit(f"this class's rooms don't serve the family {family}")
    classes.reach(settings, family) > classes.longest(settings) and check_far(settings, family, words_of(checkpoint))
    model = family in ("ints", "wide") and hollow(checkpoint, classes.context(settings))
    for own in padded(settings, words_of(checkpoint)) if family == "ints" else ():
        try:
            check_budgets(settings, own)
            if "pattern" in settings and not whole(settings, own):
                raise Misfit(OUTSIDE)
            return family, {"shape": own["settings"]["shape"], "member": own}
        except (Misfit, AssertionError) as reason:
            why = reason
    if family == "ints":
        if "wide" not in settings.get("families", settings["usual"]) or not classes.serves(settings, family := "wide"):
            raise Misfit(why)
    if family == "super":
        try:
            own = hybrid_member(settings, words_of(checkpoint))
            (check_kernels if "pattern" in settings else check_budgets)(settings, own)  # A text's class is sized for its members.
        except AssertionError as reason:
            raise Misfit(reason)
        if "pattern" in settings and not whole(settings, own):
            raise Misfit(OUTSIDE)
        return family, {"shape": own["config"], "member": own}
    if family != "wide":
        if "pattern" in settings and not whole(settings, next(x for x in classes.served(settings) if x["family"] == family)):
            raise Misfit(OUTSIDE)
        return family, None
    hidden = model.config.hidden_size
    why = f"the class has no width for {hidden} channels and 32 more"
    for width, spare in product(
        classes.widths(settings, hidden), (True, False)
    ):  # Spare neurons make the loudest finer, but aren't needed.
        try:
            check_budgets(
                settings,
                own := sketch(
                    settings,
                    model,
                    frame := classes.as_frame(settings, hidden, width) | {"spare": spare, "least_unit": classes.UNIT},
                ),
            )
            if "pattern" in settings and not whole(settings, own):
                raise Misfit(OUTSIDE)
            return family, frame
        except (Misfit, AssertionError) as reason:
            why = reason
    raise Misfit(why)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    try:
        print("The sizes fit, in the family", look(classes.listed(sys.argv[1]), sys.argv[2])[0])
    except Misfit as reason:
        sys.exit(f"It doesn't fit: {reason}")
