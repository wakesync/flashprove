# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Classes, and what a model says of itself. See FUNCTION.md.

    python3 -m functions.menu.classes FRAME
        prints classes/formats.json, with the widths of this frame of functions/ints and exp in cells

A class has cards, slots, positions, layers, rooms, the sizes that the planner's prices assume (usual), the grain of channels,
the ends, the safeguard, and under "ints" the integer function's settings without their fitted numbers, with limits.
A model is {"family": "ints", "settings", "ends"} or {"family": "super", "config", "ends"}, where ends has used and stops.
"""

import json
import sys
from functools import cache, cached_property
from hashlib import blake2b
from pathlib import Path

import numpy as np

from functions.gained import rules as gained
from functions.ints import cells, frame, settings as integers, wide
from functions.ints.cells import with_cells
from functions.ints.joined import CHUNKS, WARMTH_BITS
from functions.ints.settings import HEAD, fine_head
from functions.ints.wide import FINER, usual
from functions.menu import angles, broad, hybrid, integer
from functions.menu.broad import turning
from functions.menu.far_wide import chunk_turns
from functions.super import format as quick
from functions.super.rules import SUPER
from functions.super.format import CODES, CURVES, LOGIT, kinds_of, layers_of
from statement.turns import whole_factors

FOLDER = Path(__file__).with_name("classes")
UNIT = 21  # A nat is 2^UNIT in the logits.
ROOMS = dict(
    width=8192,
    bytes=3,
    queries=16,
    key_heads=32,
    dense=2**15,
    neurons=2**14,
    experts=512,
    groups=16,
    members=16,
    picks=32,
    latent=1024,
    shared=2**14,
)
USUAL = {
    "all": dict(width=5120, bytes=3),
    "ints": dict(queries=5, key_heads=8, dense=12288, neurons=8192, experts=128),
    "super": dict(
        bytes=3,
        queries=16,
        key_heads=2,
        neurons=2688,
        experts=512,
        groups=8,
        members=16,
        picks=22,
        latent=1024,
        shared=5376,
    ),
}
NO_ENDS = {"ends": {"used": 1, "stops": []}}
FRAME = dict(
    hashes_totals=False,
    cards=8,
    channels=512,
    columns=2**13,
    room=72,  # It leaves 6 GB of a card to the writer.
    packed=True,
    fixed=1024,
    safeguard={"question": 28},
)
WIDE = dict(heads=128, ranked=256, ranks=8)
LADDER = dict(
    width=2**12,
    bytes=3,
    queries=4,
    key_heads=8,
    heads=32,
    dense=2**14,
    neurons=2**11,
    experts=128,
    ranked=64,
    ranks=8,
    groups=8,
    members=16,
    picks=16,
    latent=2**10,
    shared=2**12,
)
LINES = [
    [False, [2646016, [[9, 132], [9, 132], [8, 240]], 249, 32, 23, 2, 10]],
    [False, [9420800, [[10, 268], [10, 268], [10, 268]], 123, 32, 24, 2, 11]],
]
LONGER = [
    [False, [26640384, [[10, 324], [11, 180], [11, 180]], 91, 64, 24, 2, 10]],
    [False, [28229632, [[10, 344], [11, 188], [11, 188]], 87, 64, 24, 2, 10]],
]
LARGER = [
    [False, [2097152, [[9, 228], [8, 416], [8, 416]], 143, 16, 23, 2, 11]],
    [False, [7479296, [[10, 196], [10, 196], [10, 196]], 167, 32, 24, 2, 10]],
    [False, [17776640, [[10, 232], [10, 232], [10, 232]], 141, 64, 24, 2, 10]],
    [False, [33554432, [[10, 460], [10, 460], [10, 460]], 143, 64, 25, 2, 11]],
]
LENGTHS = {  # slots, at_once, fewer, the price of a byte and the check matrices
    1024: (36, 16, 3, 74_000, LINES + LONGER),
    4096: (6, 4, 1, 56_000, [*LINES, LARGER[2], LONGER[0], LARGER[3]]),
    8192: (2, 1, 0, 52_000, LARGER),
}
ALONE = 70_000  # the price in a class of one length
BY_ROOM = "slots positions at_once fewer pages last_pages length chunks far_pages far_pieces".split()
# Past a chunk: a slot holds one chunk of a request, and so many layers share the ticks of earlier keys.
JOIN = dict(join=dict(live=22, finer=5, parts=2, own=4, lower=1, scan=4), group=4, warmest=2764)
WARMTH = whole_factors(0.1, CHUNKS, WARMTH_BITS)  # Llama 4's; a member has it, or none
FAR = {
    n << 13: dict(length=n << 13, chunks=n, at_once=2, far_pieces=pieces, engine=dict(work=11, closing_masks=4096) | engine)
    for n, pieces, engine in (
        (2, [2], {}),
        (4, [2, 2, 2], dict(byte_price=80_000)),
        (8, [3] * 4 + [2], dict(position_bits=109, byte_price=120_000)),
        (16, [3] * 9 + [1, 2], dict(position_bits=109, byte_price=200_000, work=12, lanes_work=18)),
    )
}
FAR_HEADS = 40  # so many see earlier chunks in a group of layers
KINDS = dict(
    all="identity",
    ints="block plain experts near far",
    super="layer state_space through narrow wide attention experts two_bytes three_bytes",
    wide="block plain experts q k o down",
)  # The setting cut names those that a layer lacks.
OF_PLAN = "slots packed at_once fewer room engine safeguard".split()
LEAST_M = 18  # on the flattest row of a long class
FINER_O = 3  # further bits of the multiplier that divides o
UNREAD = "FRAMES LIMITS NOT_NUMBERS VERY_LONGEST".split()  # constants that no rule of a class reads
ALIASES = dict(round="hidden", rooms="hidden-8K", far="hidden-128K")  # for tests and tools
ASIDE = "sizes", "written"  # what only tests of the text read


def listed(name):
    """The class in NAME.json, or that of a model's text, which is a file or has this name in examples/."""
    if type(name) is dict:
        return name
    if (path := Path(f"{name}.json")).is_file():
        return json.loads(path.read_text())
    own = FOLDER.parents[2] / f"examples/{ALIASES.get(str(name), name)}.model"
    if not (path := next(filter(Path.is_file, (Path(name), own)), None)):
        sys.exit(f"there is no class {name}")
    return json.loads(of_text(path))


@cache
def of_text(path):
    from statement import derive, specified

    try:
        return json.dumps(derive.frame(specified.load(path)))
    except specified.FAULTS as why:
        sys.exit(f"NO: {specified.spec.said(why)}")


def framed(context):
    """What all classes of this context share, with all lengths up to it."""
    slots, at_once, fewer, _, lines = LENGTHS[1024]
    rooms = ROOMS | dict(neurons=2**13, shared=2**13, groups=8, picks=24)
    own = with_wide(FRAME | {"rooms": rooms, "ints": json.loads((FOLDER / "formats.json").read_text())})
    own |= dict(positions=1024, slots=slots, at_once=at_once, fewer=fewer, words=3 * 2**23, engine=dict(byte_price=ALONE, index_lines=lines))
    if context <= own["positions"]:
        return own
    return with_far(lengthened(own), {n: x for n, x in FAR.items() if n <= context}) if context > max(LENGTHS) else lengthened(own)


def lengthened(own):
    """The same kinds in rooms for longer requests. The multiplier that divides o is finer, and a row's totals are wider."""
    keys = max(LENGTHS).bit_length() - own["positions"].bit_length()
    wider = {"heads/m": FINER_O, "heads/rest": keys, "heads/room": keys, "mix": 1}
    families = {
        family: finer({"finer": FINER_O}, own[family])
        | {"limits": {key: n + wider.get(key, 0) for key, n in own[family]["limits"].items()}}
        for family in ("ints", "wide")
    }
    rooms = {
        str(n): dict(
            slots=slots,
            positions=n,
            at_once=at_once,
            fewer=fewer,
            engine=dict(byte_price=price, index_lines=lines, index_list=[[x[0], *x[3:6]] for _, x in lines]),
        )
        for n, (slots, at_once, fewer, price, lines) in LENGTHS.items()
    }
    return in_room(own | families | dict(finer=FINER_O, words=2**25, lengths=rooms), max(LENGTHS))


def with_far(own, lengths):
    """Rooms whose requests take several slots. All keys of earlier slots count in far layers. The family wide has none, and isn't served there."""
    room = {key: own[key] for key in BY_ROOM if key in own} | {"packed": False, "without": ["wide"]}
    return own | JOIN | {"lengths": {str(n): room | more for n, more in lengths.items()}}


def serves(settings, family):
    """Whether any room does."""
    return not all(family in room.get("without", ()) for room in settings.get("lengths", {0: settings}).values())


def shut_out(settings, model):
    """Whether this room has words for the model, and no proof."""
    return model["family"] in settings.get("without", ())


def reach(settings, family):
    """The tokens of the longest request that it serves."""
    rooms = settings.get("lengths", {farthest(settings): settings})
    return max(int(n) for n, room in rooms.items() if family not in room.get("without", ()))


def in_one_slot(settings):
    """The room whose ticks say how weights are laid."""
    return {key: x for key, x in settings.items() if key not in ("chunks", "without", "far_pages", "far_pieces")}


def uncut(settings):
    """With all kinds in all layers. Past a chunk both families set the ticks."""
    own = {key: x for key, x in settings.items() if key != "cut"}
    if "join" not in own or not (lost := {"ints", "super"} - {*own.get("families", own["usual"])}):
        return own
    rooms = own["rooms"] | {"picks": max(own["rooms"]["picks"], 2)}
    return own | {"families": [*lost, *own["families"]], "rooms": rooms, "usual": dict.fromkeys(lost, own["usual"]["all"]) | own["usual"]}


def kinds(settings):
    """A layer's switches."""
    own = "all", *settings.get("families", settings["usual"])
    return [f"{x}/{y}" for x in KINDS if x in own for y in KINDS[x].split() if "join" in settings or y not in ("near", "far")]


def laid(settings):
    """For each layer, a bit for each kind that it has."""
    bits = {x: 1 << i for i, x in enumerate(kinds({"join": True, "usual": KINDS}))}
    return [sum(bits[x] for x in kinds(settings) if f"layer{i}/{x}" not in settings["cut"]) for i in range(settings["layers"])]


def longest(settings):
    """Angles, distances and bounds are made for so many positions."""
    return max(room["positions"] for room in settings.get("lengths", {0: settings}).values())


def farthest(settings):
    """The tokens of the longest request."""
    return max(map(int, settings.get("lengths", [settings["positions"] * settings.get("chunks", 1)])))


def context(settings):
    """The most positions of a request in one slot. Llama 4 scales its queries from row 8,191 on."""
    return min(longest(settings) - ("join" in settings), 8191)


def in_room(settings, positions=None):
    """A class of several lengths, as that room has it."""
    if "lengths" not in settings:
        return settings
    rooms = settings["lengths"]
    key = str(positions or settings.get("length", settings["positions"]))
    if "join" in settings and key == str(longest(settings)) and key not in rooms:  # A slot's length names no room.
        key = min(rooms, key=int)
    own = rooms[key]
    if "join" in settings:  # Nothing stays of another room.
        settings = {key: x for key, x in settings.items() if key not in (*BY_ROOM, "without")} | {"packed": True, "length": int(key)}
    return settings | own | {"engine": settings.get("engine", {}) | own.get("engine", {})}


def named(settings):
    """What the weights' ID binds. It serves all rooms, slots, layouts, prices, safeguards and start tokens."""
    if rooms := settings.get("lengths"):
        rooms = {n: named(room) for n, room in rooms.items()}
        settings = {key: x for key, x in settings.items() if key not in (*BY_ROOM, "without")} | {"lengths": rooms}
    return {key: x | {"start": None} if key == "ends" else x for key, x in settings.items() if key not in (*OF_PLAN, *ASIDE)}


def finer(settings, own):
    """A converted model's settings in the class's form."""
    own, bits = json.loads(json.dumps(own)), settings.get("finer", 0)
    for o in (layer["o"] for layer in own["layers"]):
        o |= {"scale": [x << bits for x in o["scale"]], "shift": o["shift"] + bits}
    return own


def spelled(x):
    """A constant as text, with what its objects hold. Floats are cut short, so that all machines agree."""
    if isinstance(x, (dict, list, tuple, np.ndarray)):
        return [spelled(y) for y in (x.items() if isinstance(x, dict) else x)]
    if hasattr(x, "__dict__") and not isinstance(x, str):
        return [
            type(x).__name__,
            spelled(
                {key: y for key, y in vars(x).items() if not isinstance(getattr(type(x), key, None), cached_property)}
            ),
        ]
    return f"{x:.9g}" if isinstance(x, float) else str(x)


def formats(settings):
    """For each of the class's families, a digest of the constants that its files name in capitals: formats, codes and curves."""
    files = {
        "ints": (integers, frame, cells, integer, angles),
        "super": (quick, hybrid),
        "gained": (gained,),
        "wide": (integers, frame, wide, broad),
    }
    named = lambda own: sorted(
        {repr(spelled(x)) for file in own for x in vars(file).items() if x[0].isupper() and x[0] not in UNREAD}
    )
    files = {family: own for family, own in files.items() if family in settings["usual"]}
    return {family: blake2b(repr(named(own)).encode(), digest_size=32).hexdigest() for family, own in files.items()}


def blank(settings, rooms):
    """The public part of a model's settings, from a layer with experts."""
    public = frame.blank_settings(
        settings | {"layers": [next(layer for layer in settings["layers"] if layer["router"])]}
    )
    [layer] = public["layers"]
    layer.pop("far", None)
    for key in "qko":
        layer[key]["scale"] = layer[key]["scale"][:1] * (rooms["key_heads"] * HEAD // 2)
    for half in layer["halves"]:
        half |= {key: half[key][:1] for key in half.keys() & {"groups", "counts"}}
    return (
        {key: x for key, x in public.items() if key not in ("shape", "words", "unit", "logit", "limits", "warmth", "least")}
        | {"shape": rooms}
        | ({"angles": []} if "angles" in public else {})
    )


def blank_wide(settings, rooms):
    return blank(settings, rooms | {"queries": 1, "key_heads": rooms["heads"], "experts": rooms["ranked"]})


def fits(settings, public):
    def seen(layer):
        return blank(
            settings | {"layers": [layer | {"router": kind["router"], "halves": (layer["halves"] * 2)[:2]}], "rotary": public["rotary"]},
            public["shape"],
        )

    [kind] = public["layers"]
    return fine_head(settings) and all(
        seen(layer) | {"limits": public["limits"]} == public and layer["router"] in (None, kind["router"])
        for layer in settings["layers"]
    )


def sizes(settings, model):
    if "settings" in model:
        own = model["settings"]
        assert fits(own, settings[model["family"]]), "the model was converted for another class"
        found = (
            own["shape"]
            | {"heads": own["shape"]["key_heads"], "ranked": own["shape"]["experts"]}
            | {"kinds": own["layers"], "ends": {"bytes": 1, "digits": 2, "gain": 2 ** (UNIT - own["unit"])}}
        )
    elif model["family"] == "gained":
        c = model["config"]
        found = {
            "width": c["width"],
            "kinds": c["layers"],
            "ends": {"bytes": 1, "digits": 2, "gain": c["gain"], "capped": int(c["capped"])},
        }
    else:
        c = model["config"]
        found = c | {
            "queries": c["queries"] // c["key_heads"],
            "members": c["heads"] // c["groups"],
            "picks": c["chosen"],
            "kinds": layers_of(kinds_of(c["pattern"], c["downs"])),
            "ends": {"bytes": 3, "digits": 1, "gain": 2 ** (UNIT - c.get("logit", LOGIT))},
        }
    assert len(found["kinds"]) <= settings["layers"], "the model is too deep"
    return found | {"layers": len(found["kinds"]), "ends": found["ends"] | model["ends"]}


def config(settings, model):
    """What the calls get."""
    assert {"chain", "spread", "own room"}.isdisjoint(
        model.get("config") or model["settings"]["shape"]
    ), "a member has no long requests"
    settings = in_one_slot(settings) if shut_out(settings, model) else settings
    common = {key: settings[key] for key in ("cards", "slots", "positions")} | {
        "longest": settings["positions"],
        "rows": 0,
        "folded": True,
        "private": "config",
    }
    if "chunks" in settings:
        common |= {"dealt": settings["chunks"], "join": settings["join"]}
    if "gained" in settings["usual"]:  # All members lay its curve.
        common["cap"] = gained.CONFIG["cap"]
    if model["family"] == "ints":
        cos, sin = integer.turns_of(settings, model["settings"]["rotary"], settings["positions"])
        common |= {"warmth": model["settings"]["warmth"], "warm_from": 1} if "chunks" in settings else {}
        return model["settings"]["shape"] | common | {"cos": cos.ravel().tolist(), "sin": sin.ravel().tolist()}
    if model["family"] == "wide":
        shape, (cos, sin) = model["settings"]["shape"], turning(settings, model["settings"], settings["positions"])
        if "chunks" in settings:
            turns = chunk_turns(settings, model["settings"])["chunk"]
            common |= {"chunk_cos": turns[0].ravel().tolist(), "chunk_sin": turns[1].ravel().tolist()}
        return (
            shape
            | common
            | {
                "block": shape["neurons"],
                "shelf": 1,
                "ranks": settings["rooms"]["ranks"],
                "cos": np.ravel(cos).tolist(),
                "sin": np.ravel(sin).tolist(),
            }
        )
    if model["family"] == "gained":
        angles = [
            [x.ravel().tolist() for x in gained.angles(own, settings["positions"])]
            for own in model["config"]["frequencies"]
        ]
        return (
            {
                "width": model["config"]["width"],
                "count": model["config"]["count"],
                "angles": angles,
                "menu": [settings, model],
            }
            | common
            | gained.CONFIG
        )
    return model["config"] | common | {"curves": CURVES, "codes": CODES, "menu": [settings, model]}


def made(settings, *models):
    """The class with the least limits that serve these models of the integer function, of one family."""
    family = models[0]["family"]
    settings = settings | {
        family: (blank if family == "ints" else blank_wide)(models[0]["settings"], settings["rooms"]) | {"limits": {}}
    }
    return made_again(made_again(settings, *models), *models)  # Bounds first, then the widths under these bounds.


def made_again(settings, *models):
    from functions.menu.rules import Menu

    own = settings[family := models[0]["family"]]
    bounds = {name: n for name, n in own["limits"].items() if name.endswith(("score", "reach", "logit"))}
    needs = [
        Menu(settings | {family: own | {"limits": bounds}}, model, True, trial=True, plan=False).families[family].needs
        for model in models
    ]
    return settings | {
        family: own
        | {"limits": {name: max(x.get(name, 0) for x in (bounds, *needs)) for need in needs for name in need}}
    }


def unfitted(settings, shape, routed, family="ints", **more):
    """A model of the integer function without fitted numbers. 'routed' says which layers have experts."""
    [kind], heads = settings[family]["layers"], shape["queries"] * shape["key_heads"]
    kind = kind | {
        key: kind[key] | {"scale": [kind[key]["scale"][0]] * n}
        for key, n in (("q", heads * HEAD // 2), ("k", shape["key_heads"] * HEAD // 2), ("o", heads))
    }
    halves = lambda *keys: [
        half | {x: half[x] * (shape[key] // 128) for x in half.keys() & {"groups", "counts"}}
        for half, key in zip(kind["halves"], keys)
    ]
    layers = [
        kind | more | ({"halves": halves("neurons", "neurons")} if x else {"router": None, "halves": halves("dense")})
        for x in routed
    ]
    return {
        "family": family,
        "settings": settings[family] | {"shape": shape, "unit": UNIT, "logit": 2**30, "layers": layers},
    } | NO_ENDS


def with_heat(settings, model, far=None, warm=True, **_):
    """A model of ints in a class with far layers. These are by default those that don't turn, and scale late queries as Llama 4 does."""
    own = model["settings"]
    far = far or [layer.get("far", not layer["rotary"]) for layer in own["layers"]]
    layers = [layer | {"far": x, "rotary": layer["rotary"] and not x} for layer, x in zip(own["layers"], far)]
    return model | {"settings": own | {"layers": layers, "warmth": WARMTH if warm else WARMTH[:1] * len(WARMTH)}}


def served(settings):
    """The shapes of Llama 4 Maverick and Nemotron Super."""
    first = unfitted(
        settings,
        dict(width=5120, queries=5, key_heads=8, dense=16384, neurons=8192, experts=128),
        [i % 2 for i in range(48)],
    )
    yield with_heat(settings, first, [i % 4 == 3 for i in range(48)]) if "join" in settings else first
    yield {
        "family": "super",
        "config": SUPER | {"neurons": SUPER["neurons"] + -SUPER["neurons"] % settings.get("grain", 256)},
    } | NO_ENDS


def samples(settings):
    """Small models, which together have every kind in every layer, behind all that it may read."""
    own = [x for x in settings.get("families", ["ints"]) if serves(settings, x)]
    found = [x for x in all_samples(settings) if x["family"] in settings.get("families", [x["family"]])]
    if "ints" not in own:  # It has the one that leaves layers idle.
        found.append(next(x for x in all_samples(settings | {"layers": 1}) if x["family"] in own))
    return iter({json.dumps(y): y for y in (in_kinds(settings, x) for x in found if serves(settings, x["family"]))}.values() if "cut" in settings else found)


def in_kinds(settings, model):
    """The sample with other kinds where its own are cut, and a depth that the class has."""
    family, n, group = model["family"], settings["layers"], settings.get("group", 1)
    has = lambda i, *kinds: all(f"layer{i}/{family}/{x}" not in settings["cut"] for x in kinds)
    least = next((i for i in range(1, n) if f"layer{i}/all/identity" not in settings["cut"]), n)
    layers = sizes(settings, model)["kinds"]
    layers = [x for i, x in enumerate((layers * n)[: max(least, len(layers))]) if has(i, "block", "layer")]
    if family == "super":
        names = {"": "through", "N": "narrow", "M": "wide", "*": "attention", "E": "two_bytes", "F": "three_bytes"}
        pick = lambda i, *own: next(x for x in own if has(i, names[x]))
        own = "".join(pick(i, x[:-1], *"NM", "") + pick(i, x[-1], *"EF*") for i, x in enumerate(layers))
        return model | {"config": model["config"] | {"pattern": own.replace("N", "M").replace("F", "E"), "downs": own}}
    both = unfitted(settings, model["settings"]["shape"], [0, 1], family)["settings"]["layers"]
    for i, x in enumerate(layers):
        other = both[has(i, "experts") if x["router"] else not has(i, "plain")]
        layers[i] = x = x | {key: other[key] for key in ("router", "halves")}
        if family == "wide":
            norms = {key: {a: b for a, b in y.items() if a != "weights" or has(i, key)} for key, y in x["more"]["norms"].items()}
            x["more"] = x["more"] | {"norms": norms, "second": {key: y and has(i, key) for key, y in x["more"]["second"].items()}}
    model = model | {"settings": model["settings"] | {"layers": layers}}
    if family == "wide" or "join" not in settings:
        return model
    far = [has(i, "far") if x["far"] else not has(i, "near") for i, x in enumerate(layers)]
    for first in range(0, len(far) - group + 1, group):
        if not any(far[first : first + group]):
            far[next(i for i in range(first, first + group) if has(i, "far"))] = True
    return with_heat(settings, model, far)


def all_samples(settings):
    cards, n, ends, seen = settings["cards"], settings["layers"], NO_ENDS, set()
    shape = dict(width=settings["channels"], queries=1, key_heads=4, dense=128, neurons=128, experts=4 * cards)
    for routed in [1] * n, [0] * n, [0]:
        own = unfitted(settings, shape, routed)
        yield with_heat(settings, own) if "join" in settings else own
    for place in range(settings.get("group", 0)):
        yield with_heat(settings, unfitted(settings, shape, [place % 2] * n), [i % settings["group"] == place for i in range(n)])
    wide = ((True, True), (False, False), (False, True)) * ("wide" in settings)
    for routed, on in wide if serves(settings, "wide") else wide[1:2]:  # Else it shows the audit the sizes of rows, and is refused.
        own = shape | {"experts": -(-settings["rooms"]["ranks"] // cards) * cards}
        norms = {x: {"eps": 0, "target": 1 << FINER} | ({"weights": [1] * 4 * HEAD} if on else {}) for x in "qk"}
        more = usual(own) | {"norms": usual(own)["norms"] | norms, "angles": -1, "second": {"o": on, "down": on}}
        yield unfitted(settings, own, [routed] * n, "wide", more=more)
        if "join" in settings and on > routed:  # It shows the audit the rule by which far rooms refuse this family.
            yield unfitted(settings, own, [routed], "wide", more=more)
    config = dict(
        width=settings["channels"],
        heads=2 * (groups := cards if "join" in settings else 1),
        groups=groups,
        queries=4,
        key_heads=1,
        latent=settings["rooms"]["latent"],
        experts=cards,
        chosen=1,
        neurons=settings.get("grain", 256),
        shared=256,
    )
    for pattern, downs in (
        ("ME", "E"),
        ("ME", "F"),
        ("M*", ""),
        ("E", "E"),
        ("N*", ""),
        ("*", ""),
        ("*E", "E"),
        ("E*", "E"),
    ):
        for own in apart(layers_of(pattern * n)[:n], settings.get("group", 1)):
            if "group" in settings and (key := ("".join(own), downs == "F")) in seen:
                continue
            seen.add("group" in settings and key)
            yield {"family": "super", "config": config | {"pattern": "".join(own), "downs": downs * n or "E" * "".join(own).count("E")}} | ends
    if "gained" in settings["usual"]:
        layers = [dict(queries=1, key_heads=4, parts=settings.get("parts", 1), dense=256)] * n
        yield {
            "family": "gained",
            "config": dict(
                width=shape["width"],
                count=shape["width"],
                lift=1,
                frequencies=[[0], [0]],
                layers=layers,
                gain=1,
                capped=True,
                head_cap=1,
            ),
        } | ends


def apart(layers, group):
    """The same layers, but with attention in just one place of each group, for each place. Experts take the others."""
    if group == 1 or "*" not in "".join(layers):
        return [layers]
    return [[x if i % group == place else x.replace("*", "E") for i, x in enumerate(layers)] for place in range(group)]


def limits_of(public):
    limits = {"logit": 2**40 - 256}
    for key, n in public["limits"].items():
        key = key if key.startswith("start/") else key.split("/", 1)[1]
        limits[key] = max(limits.get(key, 0), n)
    return limits


def with_wide(settings, name="wide-5376"):
    """The same class with the kinds of this wide frame."""
    public, rooms = frame.listed(name), settings["rooms"] | WIDE
    public |= {"angles": [], "layers": [layer | {"halves": layer["halves"] * 2} for layer in public["layers"]]}
    return settings | {
        "rooms": rooms,
        "wide": blank_wide(public, rooms)
        | {"limits": (limits := limits_of(public)) | {"routed_reach": limits["reach"]}},
    }


def widths(settings, hidden):
    """Those that can hold a model of so many channels, the best first. On fewer than usual, a norm's output has an rms over 200, and often meets its clamp."""
    grain, norm = settings["channels"], settings["wide"]["layers"][0]["outer"]
    usual = ((norm["target"] >> norm["shift"]) / 8 / 200) ** 2
    room = range(grain, settings["rooms"]["width"] + 1, grain)
    runs = settings.get("written", {}).get("wide", {}).get("width", [(0, room[-1], 1)])  # those that the text admits
    room = [n for n in room if n >= hidden + 32 and any(n in range(low, high + 1, step) for low, high, step in runs)]
    room = [n for n in room if n >= 0.8 * usual and n // (n & -n) not in (1, 5)] or room[-1:]  # The converter turns fewer channels of the others.
    return [n for n in room if n >= usual][:1] + [n for n in reversed(room) if n < usual]


def as_frame(settings, hidden, width=None):
    """What functions/ints/families.py needs to convert a model of so many channels for the class."""
    own, rooms = settings["wide"], settings["rooms"]
    shape = dict(width=width or widths(settings, hidden)[0], neurons=rooms["dense"], block=128, shelves=2**13)
    return {
        "shape": shape,
        "unit": UNIT,
        "layers": own["layers"],
        "limits": dict.fromkeys(("first/score", "routed/score"), own["limits"]["score"]),
    } | ({"least_o": LEAST_M * longest(settings) << 23 - settings["finer"]} if "finer" in settings else {})


if __name__ == "__main__":
    public = frame.listed(sys.argv[1])
    print(json.dumps(with_cells(blank(public, ROOMS) | {"limits": limits_of(public)}, bent=True)), end="")
