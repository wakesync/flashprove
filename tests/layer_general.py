# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One layer in int_general at full sizes, on drawn weights that the commit program admits (4 minutes, 15 GB).

    python3 tests/lean_eval.py keep DIR tests/layer_general.py dense | experts
"""

import sys

import numpy as np
import reference_general as g

D, H, dense, n, E, k = dict(dense=(4608, 44, 15360, 128, 8, 0), experts=(2560, 28, 128, 640, 120, 6))[sys.argv[1]]
g.ROOMS.clear(), g.SMALL.update(layers=1), g.SMALL.pop("columns")
draw, c = np.random.default_rng(1), g.class_of("rooms", 64, 4, [(2, 64, False)])
shape = dict(width=D, queries=1, key_heads=H, neurons=n, experts=E, dense=dense)
more = g.usual(shape) | {"angles": -1, "second": {"o": False, "down": False}, "chosen": max(k, 1)}
more["norms"] |= {x: {"eps": 0, "target": 1 << g.FINER} | ({"weights": [1] * H * 128} if k else {}) for x in "qk"}
alone, both = (made := g.classes.unfitted(c, shape, [0, 1], "wide", more=more))["settings"]["layers"]
member = made | {"settings": made["settings"] | {"shape": shape, "layers": [both | {"halves": alone["halves"] + both["halves"][1:]} if k else alone]}}
public, folder = g.constants(c), g.ROOT / "out/layer_general" / sys.argv[1]
g.Mask.made.clear(), g.Menu(c, member, trial=True, plan=False)
masks = {name: 1 * (np.arange(x.room) < x.live) for name, x in g.Mask.made.items() if not x.unit}
drawn = g.Drawn(public, g.sizes_of(public, g.Opening(folder, masks)), draw, folder)
(folder / "private.json").write_text('{"config": {"padding": {}}}')
opening = g.Opening(folder, g.committed(c, member, drawn.words | {"folder": folder}))
g.passed(g.member_of(g.small(c), opening), [1023, *draw.integers(1000, size=23)])
