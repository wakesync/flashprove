# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The numbers of format.h, the curves, and the weights' format."""

import re
from math import isqrt
from pathlib import Path

from functions.gained.gadgets import Bent, Lifted
from functions.super import gadgets
from functions.super.format import CODE, FALL, FALL_BITS, INPUT, LATENT_CODES, Format, position_bits

for kind, name, numbers in re.findall(
    r"constexpr (\w+) (\w+)[ ={]+([-\d, ]+)", Path(__file__).with_suffix(".h").read_text()
):
    globals()[name] = int(numbers) if kind == "int" else getattr(gadgets, kind)(*map(int, numbers.split(",")))
RMS = 2**10.5  # of a stream
OUTER_CODE = gadgets.Code(CODE.slope, CODE.coefs, CODE.constant, RMS / 2 ** (STREAM.bits - INPUT))
INNER_CODE = gadgets.Code(
    *(getattr(LATENT_CODES["up"], key) for key in ("slope", "coefs", "constant")), RMS / 2 ** (STREAM.bits - INNER)
)
assert CUT.grain == 4**CUT.point * BLOCK * 2**21
RESCALE = CUT.shift - CUT.point - 8  # x = H V 2^RESCALE / (2^shift d)

# Fitted by least squares, with weights measured on a few texts. This tree can't repeat the fit.
CURVES = {
    "gelu": [
        (32, (7, 6, 32), (11, 15, 0), (23, 31, 0)),
        (64, (56, 73, 33)),
        (64, (69, 95, 30)),
        (128, (79, 115, 31), (-1, -5, -1)),
        (128, (72, 76, 33), (-5, -41, -1)),
        (128, (65, 13, 32)),
    ]
}
GATES = {name: Lifted(GATE, runs) for name, runs in CURVES.items()}
CAP = Bent(
    CAP_TOTAL,
    CAP_CUT,
    -2 << CAP_UNIT,
    [
        (1024, (23, 287, -816669)),
        (2048, (49, -727, -680098), (56, 1550, 405011), (148, -353, 394123)),
        (512, (232, 278, 84974), (-21, 252, 79645), (-43, 503, 161058), (-91, 953, 322184)),
        (1024, (58, -460, 568176), (-21, -76, 135310)),
        (1024, (23, -287, 816692)),
        (2048, (11, -147, 921612), (-7, -4, 72416)),
        (4096, (1, -16, 1031982)),
    ],
    -1011000,
    1 << CAP_UNIT + CAP_SLOPE,
)
assert (CAP.fields["marks"], CAP.read) == (CAP_MARKS, CAP_READ)
CONFIG = {
    "fall": FALL,
    "gates": {name: gate.curve for name, gate in GATES.items()},
    "cap": CAP.curve,
    "codes": {"outer": OUTER_CODE.args, "inner": INNER_CODE.args},
}

# Bounds for all inputs (FUNCTION.md). With n entries in a row, g^2 <= LOOSE n w for each channel.
TOTAL_WEIGHT, LOOSE = 2**32, 8
SLACK = 1.07  # A stream's rms is at most so many times RMS, and a half.
TARGETS = dict(q=(REACH << Q_SHIFT) // AMPLITUDE, k=(REACH << K_SHIFT) // AMPLITUDE, v=VALUE_REACH << V_SHIFT)
LONGEST = (
    REACH * (AMPLITUDE + 1) // AMPLITUDE
    + isqrt(512 * 4 ** (SUM + HEAD_SCALE)) * (AMPLITUDE + 1) // 2 ** (min(Q_SHIFT, K_SHIFT) + 1)
    + 14
)  # of q and k
assert LONGEST**2 < 2 ** (GAP - 1)
HEAD_RMS = 3101  # of the head's input, at most
assert (
    2 ** (CUT.cap + 13) * 16 * (SLACK * RMS + 1) + 2**55 < 2**CUT.top * CUT.grain**0.5
    and HEAD_RMS > 2 ** (HEAD_FACTOR - HEAD_SHIFT) * (SLACK * RMS + 0.5) + 0.5
)
assert LEAST_WEIGHT == 4**HEAD_LENGTH.cut
MOST = 8355711  # in three digits
MOST_UP = (MOST - 1 << H_SHIFT) // max(gate.largest for gate in GATES.values())  # so that h fits them
assert (
    LOOSE * (2**TARGET + 2**LOUD) ** 2 <= 4**55
    and LOOSE * 4**LOUD <= 32 * 4**CUT.shift
    and SUM + GATE_SCALE + FACTOR - SHARE <= GATE.total
)


def features_square(code):
    """An entry's share of the features' squared length, at most."""
    wide = gadgets.Code(code.slope, code.coefs, code.constant, SLACK * code.rms)
    return -(-wide.length(4096) ** 2 // 4096)


def coded(code, most=MOST):
    return Format(1, "length", most // (isqrt(features_square(code)) + 1), code)


# A line's squared length, times the live channels, heads or neurons that it reads, is under bound^2.
WEIGHTS = dict.fromkeys("qkv", coded(OUTER_CODE)) | {
    "gate": coded(INNER_CODE),
    "up": coded(INNER_CODE, min(MOST, MOST_UP)),
}
WEIGHTS |= {
    key + "_scale": Format(1, "entry", 2 ** (GATE_SCALE if key == "gate" else HEAD_SCALE))
    for key in ("q", "k", "v", "gate")
}
WEIGHTS |= {
    "o": Format(2, "length", 2**UPDATE // ((VALUE_REACH + 35) * 17 // 16 + 2 << FINER)),
    "down": Format(2, "length", 2**UPDATE // MOST),
}
WORDS = {
    "count": (0, 14),
    "lift": (0, LIFT),
    "target": (0, TARGET),
    "epsilon": (0, 2 * LOUD),
    "least": (0, 2 * (TARGET - GROWTH + 2)),
    "true_target": (0, TRUE_TARGET),
    "angles": (0, 1),
    "past": (0, 1),
    "keep": (4096, 13),
    "gain": (4096, 13),
    "weight": (0, 23),
    "true_weight": (0, 23),
    "head_weight": (0, 20),
    "cos": (AMPLITUDE, 12),
    "sin": (AMPLITUDE, 12),
}
