# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The numbers of format.h, the curves' pieces, and the weights' format."""

import re
from collections import namedtuple
from math import ceil, exp, log1p, log2
from pathlib import Path

from functions.super import gadgets

NUMBERS = re.findall(r"constexpr (\w+) (\w+)[ ={]+([-\d, ]+)", Path(__file__).with_suffix(".h").read_text())
for kind, name, numbers in NUMBERS:
    globals()[name] = int(numbers) if kind == "int" else getattr(gadgets, kind)(*map(int, numbers.split(",")))
VERY_LONGEST = 8192
CODE = gadgets.Code(
    [6, 5, 7],
    [
        [-1, 0, 1, -1, 1, 1, 5, 7, 14, 28, 58, 116],
        [0, -1, 1, 0, 2, 1, 4, 6, 12, 24, 47, 94],
        [1, 1, -1, 2, 0, 3, 2, 8, 16, 32, 63, 126],
    ],
    [-114, -95, -127],
    AFTER_WIDE.rms / 2 ** (STREAM.bits - INPUT),
)
LATENT_CODES = {
    "up": gadgets.Code(
        [4, 5],
        [[-1, -2, 1, 2, 4, 3, 6, 12, 24, 48, 96], [1, 2, 0, 0, 0, 4, 8, 16, 32, 64, 128]],
        [-96, -128],
        LATENT.rms,
    ),
    "finer_up": gadgets.Code(
        [3, 4, 3],
        [
            [0, 1, 0, 0, 2, 4, 8, 15, 30, 61, 121],
            [1, -1, 1, 2, 1, 2, 4, 11, 22, 41, 85],
            [-1, 1, 0, 0, 2, 4, 8, 13, 26, 55, 107],
        ],
        [-121, -85, -107],
        LATENT.rms,
    ),
}
UPS, AFTER = dict(zip("EF", LATENT_CODES)), {
    "M": AFTER_WIDE,
    "N": AFTER_NARROW,
    "*": AFTER_NARROW,
    "E": AFTER_EXPERTS,
    "F": AFTER_EXPERTS,
}
LAST = {
    "M": "wide_out",
    "N": "out",
    "*": "o",
    "E": "shared_down",
    "F": "shared_down",
}  # The words of a block's cut go by this name,
WORDS = "_keep", "_least"  # with these endings.
CODES = {"stream": CODE.args, "latent": [code.args for code in LATENT_CODES.values()]}


def is_long(config):
    """With long=true, which is for tests, a short text gets a long one's function."""
    return config["positions"] > LONGEST or bool(config.get("long"))


def position_bits(config):
    return (max(config["positions"], LONGEST + is_long(config)) - 1).bit_length()


def knots(start, *runs):
    """From the start in steps of the given length up to each given end."""
    points = [start]
    for length, end in runs:
        points += [points[-1] + length * (i + 1) for i in range(round((end - points[-1]) / length))]
    return points


# Runs of silu's pieces.
# Fitted by least squares, with weights measured on a few texts. This tree can't repeat the fit.
X_RUNS = [
    (16, (1, 2), (2, 9), (4, 17), (7, 28), (15, 61)),
    (64, (35, 142), (6, 28), (12, 56)),
    (128, (59, 256)),
    (256, (69, 314)),
    (512, (76, 366)),
    (512, (74, 333), (-4, -90)),
    (512, (67, 147)),
    (1024, (65, 62)),
]
FINER_RUNS = [
    (16, (1, 3), (2, 8), (4, 16), (8, 33), (15, 61)),
    (64, (34, 138), (7, 31)),
    (64, (47, 197), (5, 24)),
    (64, (57, 246), (5, 27)),
    (128, (66, 296)),
    (256, (73, 342)),
    (512, (76, 365)),
    (256, (74, 332)),
    (256, (72, 292)),
    (512, (69, 214)),
    (1024, (66, 109)),
]
BC_RUNS = [
    (128, (1, 20), (2, 66), (4, 133), (8, 265), (16, 525)),
    (256, (33, 1078), (3, 106), (6, 212)),
    (256, (46, 1542), (2, 77), (5, 192)),
    (256, (56, 1933), (2, 83)),
    (128, (60, 2102)),
    (256, (61, 2145)),
    (256, (63, 2235)),
    (256, (65, 2327), (2, 96)),
    (256, (68, 2473), (1, 51)),
    (512, (71, 2630), (2, 114)),
    (256, (74, 2805)),
    (512, (75, 2869)),
    (128, (75, 2868)),
    (2048, (77, 3015)),
    (2048, (76, 2920), (-2, -259)),
    (2048, (72, 2336)),
    (2048, (70, 1942), (-2, -482)),
    (1024, (67, 1177)),
    (4096, (66, 862), (-1, -372)),
    (2048, (64, 33), (0, -9), (0, -17)),
]
Z_RUNS = [
    (64, (2, 12), (4, 34), (8, 67)),
    (64, (17, 137), (3, 28), (6, 55)),
    (128, (30, 262)),
    (128, (33, 296), (3, 39)),
    (256, (38, 366)),
    (512, (38, 365), (-2, -73)),
    (512, (34, 183)),
    (512, (33, 107), (-1, -99)),
]
FINER_Z_RUNS = [
    (128, (4, 25), (8, 67), (15, 126)),
    (128, (35, 284), (6, 56), (12, 111)),
    (128, (57, 493)),
    (256, (63, 557), (6, 73)),
    (256, (73, 685), (3, 49)),
    (512, (77, 754), (-1, -24)),
    (512, (74, 665), (-3, -128)),
    (512, (69, 428), (-1, -63)),
    (1024, (66, 215), (-1, -93)),
    (512, (65, 125), (-1, -119)),
    (1024, (64, 3)),
]
SILUS = {
    "x": (X_CONV, X_RUNS),
    "finer_x": (FINER_CONV, FINER_RUNS),
    "bc": (BC_CONV, BC_RUNS),
    "z": (GATE, Z_RUNS),
    "finer_z": (FINER_GATE, FINER_Z_RUNS),
}
SILUS = {
    name: silu.fitted(2 ** ((GATE_POINT if name[-1] == "z" else CONV_POINT) - silu.cut), runs)
    for name, (silu, runs) in SILUS.items()
}
CURVES_OF, ENDS = {"M": ("finer_x", "finer_z"), "N": ("x", "z")}, {"M": WIDE, "N": NARROW}  # by the kind of Mamba block
SHORTER = gadgets.Shorter(STATE_LENGTH << C_FINER, STATE_SHIFT, LOG_STEP.unit)
assert STATES * (SILUS["bc"].largest << C_FINER) ** 2 < SHORTER.limits[-1] and SILUS["bc"].unit == BC_UNIT

# Bounds for all inputs (FUNCTION.md).
MOST_Y, NORMED_LENGTH, MOST_SCANNED = {}, {}, 0
for kind, end in ENDS.items():
    x, s = map(SILUS.get, CURVES_OF[kind])
    state = ((FULL << TOTAL_BITS - 4 - WEIGHT.cut) + 2**WEIGHT.high) * x.largest * (STATE_LENGTH + 6)
    MOST_SCANNED = max(MOST_SCANNED, scanned := state * ((STATE_LENGTH << C_FINER) + 6))
    MOST_Y[kind] = (scanned + (x.largest << SKIP_BITS) >> Y_CUT) + 1
    gated, length = MOST_Y[kind] * s.largest, 1.002 * end.root * 2 ** (end.bits - 8) + 16
    NORMED_LENGTH[kind] = 8**0.5 * (length + 32 * end.plus * gated / 2**end.cut)
    assert (
        x.largest < 2**20.9 and state < 2**52 and s.largest < 0.99 * 2**23 and gated < 0.99 * 2**GATED
    )  # for scan.cu, and the digits
    assert length + end.plus * gated / 2**end.cut < 0.995 * 2 ** (end.bits | 7)
    assert end.plus or 8 * gated < 2 ** (
        end.bits + end.cut - 1
    )  # A head with half of its group's length has a multiplier.
    assert (
        LENGTH_UNIT == 2 * BC_UNIT + x.unit - Y_CUT + s.unit - HEAD_ROOT.cut + GAIN_OCTAVES + GAIN.bits - end.length_cut
    )
    assert gated << GAIN_BITS + 5 - HEAD_ROOT.cut - end.length_cut < 0.99 * end.root * 2 ** (
        INVERSE - 8
    )  # So a group's factor isn't 0.



def downs_of(pattern):
    """The latent row has three features in the first half of the expert blocks (F), and two in the others (E)."""
    return "F" * ((n := pattern.count("E")) - n // 2) + "E" * (n // 2)


def layers_of(pattern):
    """A layer is a Mamba block and the block after it, or one block alone."""
    return re.findall(r"[^EF*][EF*]?|[EF*]", pattern)


def kinds_of(pattern, downs):
    """The pattern, with its kind for each E. A Mamba block is narrow if the next experts are of kind E. 'downs' may also give all blocks' kinds."""
    if {*downs} - {*"EF"} or downs == pattern:
        return downs
    return re.sub(r"M(?=[M*]*E)", "N", pattern.replace("E", "{}").format(*downs))


LOG_STEP.fit(
    lambda t: log2(max(t, 0) + log1p(exp(-abs(t)))),
    knots(
        -18,
        (8, -10),
        (4, -6),
        (1, -4),
        (1 / 2, -1.5),
        (1 / 4, 2.5),
        (1 / 2, 6),
        (1, 12),
        (2, 20),
        (4, 32),
        (16, 64),
        (32, 128),
    ),
    CURVE_GRID,
    below=0,
    above=0,
)
SIGMOID.fit(
    lambda t: 1 / (1 + exp(-t)),
    knots(-12, (1, -8), (1 / 2, -5), (1 / 4, -3), (1 / 8, 2), (1 / 4, 4), (1, 8), (4, 12)),
    CURVE_GRID,
    below=0,
    above=0,
)
# A key's weight (attention.py). Forms list a constant and then their planes' factors. Negative numbers fill their digits best.
FALL_OCTAVES = 1.16  # in a step
FALLS = [
    2 ** (15 - FALL_OCTAVES * i) for i in range(FALL_STEPS)
]  # They are rounded up, and a lift of the fine factor (88 on average) makes up for it.
FALL = {
    "coarse": [-ceil(x) for x in FALLS],
    "lifts": [-1, *(round(88 - 88 * x / ceil(x)) for x in FALLS), 0],
    "fine": [-122, 0, 1, 2, 3, 5, 14, 31, 7, -3, 1, 2, -1, 2, 1, -1, 1, 0, 0, 0, 0, 1, 0, -1, 0],
    "gates": [
        [1, 0, 0, 0, 0, 0, 1, 1],
        [2, 0, 0, 0, 0, -1, 0, 1],
        [1, 0, 0, 0, 0, 1, 1],
        [1, 0, 0, 0, 1, 0, 0, 1],
        [2, 0, 0, 0, -1, 0, 1],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1],
        [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1],
        [2, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, -1],
        [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1],
        [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
        [2, 0, -1, 0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 1],
        [2, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1],
        [2, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1],
        [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
        [0],
    ],
}
CURVES = {
    "fall": FALL,
    **{name: silu.curve for name, silu in SILUS.items()},
    "shorter": [SHORTER.limits, SHORTER.factors, SHORTER.exponents],
    "log_step": LOG_STEP.curve,
    "doubling": [p.steps for p in (DECAY, WEIGHT, GAIN)],
    "sigmoid": SIGMOID.curve,
}

# The one-time proof shows that every entry fits its digits, and these bounds: on the size of an entry, on the length
# of a line (also times its scale: "scaled"), or on the total of a line's sizes. A "count" isn't negative.
# A coded line has a byte for each feature.
Format = namedtuple("Format", "digits kind bound coded", defaults=(None, None, False))
FEATURES = CODE.length(4096)
CODED = Format(1, "length", 8355711 // FEATURES, CODE)  # for sums that fit three digits
LINES = Format(2, "length", 260800)  # on the stream itself, for sums under 2^35
WEIGHTS = {
    "embedding": Format(3),
    "unused": Format(1, "entry", 1),
    "head": CODED._replace(bound=(2**24 - (32 << LOGIT)) // FEATURES),
}  # Margins take 25 bits.

WEIGHTS |= {
    "step": CODED,
    "step_scale": Format(1, "entry", 31),
    "step_bias": Format(3),
    "rate": Format(3),
    "skip": Format(3),
    "floor": Format(1, "entry", 9),
}

WEIGHTS |= dict.fromkeys(("x", "bc", "z"), CODED) | {
    "x_taps": Format(2, "total", 30400),
    "bc_taps": Format(2, "total", 30720),
    "x_bias": Format(3, "entry", 5_000_000),
    "bc_bias": Format(3, "entry", 1 << 22),
    "z_scale": Format(1, "entry", 64),
    "wide_out": Format(3, "length", int(2**46.75 / NORMED_LENGTH["M"])),
    "out": Format(2, "length", 2**18),
}

WEIGHTS |= {"q": CODED, "k": Format(2), "v": Format(2), "o": Format(2, "length", 2**18)}

WEIGHTS |= {
    "router": LINES,
    "router_scale": Format(1),
    "bonus": Format(3, "entry", 1 << 22),
    "latent": Format(2, "length", 23000),
    **{key: Format(1, "length", (2**20 - 2**12) // code.length(1024), code) for key, code in LATENT_CODES.items()},
    "grade": Format(1, "length", 389),
    "down": Format(1, "length", 4100),
    "expert_scale": Format(2, "entry", 640),
    "routed_out": Format(2, "length", 1 << 17),
    "shared_up": CODED,
    "shared_down": Format(2, "scaled", 3 << 16),
    "shared_down_scale": Format(2, "entry", 3900),
}

# A block's sums have a unit of their own. 'keep' leads there from the last stream's step, and 'least' adds up to epsilon.
WEIGHTS |= {key + "_keep": Format(2, "entry", 4096 if key == "wide_out" else 256) for key in LAST.values()} | {
    key + "_least": Format(3, "count", 1 << 22) for key in LAST.values()
}
UPDATES = {
    **{kind: NORMED_LENGTH[kind] * WEIGHTS[LAST[kind]].bound for kind in ENDS},
    "*": (96 * HEAD) ** 0.5 * 1.01 * 2**VALUE.bits * WEIGHTS["o"].bound,
    "E": 32 * 2**GATHERED.bits * WEIGHTS["routed_out"].bound
    + 5376**0.5 * 255 * (32 * 254 + 63) * WEIGHTS["shared_down"].bound,
}
for kind, update in UPDATES.items():  # The sums fit their digits, and the factor of a cut is never 0.
    cut, carried = AFTER[kind], WEIGHTS[LAST[kind] + "_keep"].bound << max(cut.cap for cut in AFTER.values()) + 1
    assert update + carried * STREAM.middle < 0.99 * 2**cut.size
    assert update + carried * (cut.rms + 1) + 2 ** (cut.point / 2 + 12.5) < 0.99 * cut.rms * 2**cut.shift
