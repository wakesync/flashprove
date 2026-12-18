# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The planner's tests of curves: PYTHONPATH=. python3 tests/curves.py [SETTINGS, AS SERVED...]"""

import json
import sys

import numpy as np
from scipy.special import erf

from functions.ints import cells, curves as fits, frame
from functions.ints.settings import Steps
from statement.curves import ONE, is_exp, is_sigmoid, is_silu, is_standard, silu_errors

STAGES, SUM = [[3, 15], [1, 16], [1, 16], [1, 17], [1, 18], [1, 18], [1, 18], [1, 18], [1, 19], [1, 19]], 5_000_000
BENDS = {
    "silu": fits.silu_bend,
    "gelu": lambda x: erf(x / 2**0.5),
    "gelu_tanh": lambda x: np.tanh(0.79788 * (x + 0.044715 * x**3)),
    "relu": np.sign,
    "relu near 0": lambda x: np.where(abs(x) < 0.2, np.sign(x), fits.silu_bend(x)),
    "flat": lambda x: 0 * x + 1e-9,
}

for name, bend in BENDS.items():
    for nats in 5, 20, 30:
        group = {"gate": 1} | fits.silu_forms(Steps(STAGES), nats / SUM, 10, 50, 1, SUM, bend)
        assert is_silu({"stages": STAGES, "groups": [group]}, SUM) == (name == "silu"), (name, nats)
steps = Steps(STAGES)
squared = {
    "gate": 1,
    "cut": 15,
    "line": [1, 0],
    "lag": [0] * 13,
    "slope": [0] + [w >> 15 for w in steps.weights],
    "lift": [0] * 13,
}
assert not is_silu({"stages": STAGES, "groups": [squared]}, SUM)

# A ReLU on the first step, however fine it is, a steep piece and a jump keep all bars but those on pieces.
for first in 4, 8, 12:
    stages = [[1, k] for k in (first, *range(first, 15), *[15] * 7, 16, 16, 17, *[18] * 5, 19, 19)]
    steps, cut, even = Steps(stages), first - 2, lambda x: 50 * x * fits.silu_bend(x * 20 / SUM)
    middle = (steps.starts + np.append(steps.starts[1:], SUM)) / 2
    later = steps.starts == 7 << 15
    for own, steep, jump in (0, 0, 0), (50, 0, 0), (0, 12, 0), (0, 0, 20 << 15 - cut):
        slope = np.rint(even(middle + 0.5) - even(middle - 0.5)).astype(int) + steep * later
        lag = np.rint((middle - even(middle) / slope.clip(1)) / 2**cut * (slope > 0)).astype(int)
        forms = {"slope": np.r_[own, slope[1:]], "lag": lag, "lift": 25 + jump * later}
        group = {"gate": 1, "cut": cut, "line": [50, 0]} | {key: np.diff(x, prepend=0).tolist() for key, x in forms.items()}
        errors = silu_errors({"stages": stages, "groups": [group]}, SUM)[0, 1:] > ONE
        assert errors.tolist() == [i == 1 and own + steep + jump > 0 for i in range(len(errors))], (first, own, steep, jump)

for name in "llama-5120", "llama-5120-cells", "wide-5376", "others-5376":
    for layer in frame.listed(name)["layers"]:
        assert (
            is_exp(layer)
            and (not layer["router"] or is_sigmoid(layer["router"]))
            and not is_silu(layer["halves"][0], SUM)
        )
assert is_exp({"exp": cells.exp_cells(16)})
whole = fits.exp_curve(2**16)
cut = whole | {"forms": [whole["forms"][0] | {"gates6": -4, "above0": 0}, whole["forms"][1]]}  # without its last step
long = lambda exp, scale=2**45: is_exp({"exp": exp, "o": {"scale": [2**45, scale]}}, 8192)
assert long(whole) and long(cells.exp_cells(16)) and is_exp({"exp": cut}) and not (long(cut) or long(whole, 2**30))
router, exp = layer["router"], layer["exp"]
assert not is_sigmoid(router | {"bits": router["bits"] + 1})
ramp = {f"low{i}": 1 << i - 22 for i in range(22, 32)}
assert not is_sigmoid({"bits": 10, "sigmoid": {"low": 32, "offset": 1 << 31, "gates": [], "forms": [ramp]}})
assert not is_sigmoid(
    {
        "bits": 10,
        "sigmoid": {
            "low": 32,
            "offset": 1 << 31,
            "gates": [{"low31": 1, "above0": 1, "one": 1, "below0": -1}],
            "forms": [{"gates0": 1024}],
        },
    }
)
assert not is_exp({"exp": exp | {"forms": [exp["forms"][0], {"one": 200}]}})

norm = {"eps": 2**40, "target": 2**50, "shift": 34, "gain": 2**15, "code": "TWO"}  # It keeps the unit.
outer, wide = norm | {"eps": 2**42, "gain": 2**14}, {"shape": {"width": 4096}, "code": "TWO"}
chain = lambda start=norm, **x: wide | {"start": start, "layers": 2 * [{"inner": norm, "keep": 2, "outer": outer} | x]}
assert is_standard(chain()) and is_standard(chain(inner=norm | {"eps": 2**40 + 2**34}))
for x in dict(keep=0), dict(keep=1), dict(inner=norm | {"eps": 2**40 + 2**35}), dict(inner=norm | {"target": 2**25}), dict(inner=norm | {"shift": 40}):
    assert not is_standard(chain(**x)), x
for x in dict(gain=0), dict(gain=2**14 + 2**8), dict(eps=0), dict(carry=8), dict(target=2**46, shift=30):  # The second drifts.
    assert not is_standard(chain(outer=outer | x)), x
for x in dict(gain=2**19, shift=38), dict(gain=2**12, shift=31):
    assert not is_standard(chain(norm | x)), x
small = norm | {"eps": 2**20}
assert not is_standard(chain(small, inner=small, keep=1, outer=small))

for path in sys.argv[1:]:
    s = json.load(open(path))
    assert is_standard(s), path
    for i, layer in enumerate(s["layers"]):
        assert (
            is_exp(layer, 8192)
            and (not layer["router"] or is_sigmoid(layer["router"]))
            and all(is_silu(half, s["sum"]) for half in layer["halves"])
        ), (path, i)
print("curves pass")
