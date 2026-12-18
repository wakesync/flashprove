# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The one-time proof of the weights' format (../exact/once.py).

python3 -m functions.hybrid.once PROGRAM [setting=value ...] [a size]
"""

import sys
from itertools import product

from functions.exact import once
from functions.hybrid.rules import READ, SIZES, WIDE, Hybrid, planner, settings, shared


class Once(once.Once, Hybrid):
    adders = *once.Once.adders, "scan_out", "latent_out", "shared_down"

    def vacancies(self, bits):
        """A kind without its places has zero weights and idle heads (spec/MIXED.md, section 2)."""
        for layer, (i, (kind, keys)) in product(range(len(self.kinds)), enumerate(READ.items())):
            if not shared(self.kinds[layer], kind):
                continue
            rest, mlp = self.weights(layer)
            for w in [(rest | mlp)[key] for key in keys.split()] + [self.all_words().get(f"layer{layer}/awake")] * (kind == "*"):
                self.once.zero_unless[w.commitment].append((w, bits, 2 * layer + i // 2, i % 2))

    def with_kind(self, kind):
        return [i for i, own in enumerate(self.kinds) if kind in own]

    def state_kinds(self, i, own, words):
        (low, high), live = own.get("picks", (0, 0)), words.get(f"layer{i}/live")
        low and self.F.rule(live.at({live.axes: low - 1}) - 1)
        high and self.F.rule(live.at({live.axes: high}))

    def state(self, weights):
        if "all/tenants" in weights:
            self.vacancies(weights["all/tenants"])
        super().state(
            {
                key: w
                for key, w in weights.items()
                if not (self.scan_once(name := key.split("/")[-1], w) or self.experts_once(name, w))
            }
        )


if __name__ == "__main__":
    F = planner(WIDE | settings(sys.argv[2:]), *SIZES.keys() & sys.argv, kind=Once).run()
    F.finish(sys.argv[1])
    print(F.report())
