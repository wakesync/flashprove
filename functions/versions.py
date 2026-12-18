# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The versions of the rules (spec/MACHINE.md, section 5). Programs' first lines name them, and the verifiers refuse any score but their own.
Commit keys name the texts, whose tag rises with these, and GENERATOR, which rises if the same texts get other commit programs.

A number goes up whenever the same weights and request get other logits, another score or another verdict.
It stays if only the way to prove these changes. If embedding, head or first token change, all functions' numbers go up,
and if the logits' unit, rounding or order of ties change, the safeguard's too.
"""

VERSIONS = {"score": 1, "safeguard": 2, "ints": 1, "super": 2, "gained": 1, "wide": 1, "exact": 1, "hybrid": 3, "far": 1, "joined": 2, "finer": 1, "dealt": 3}
GENERATOR = 1


def rules(F, *names):
    """What a frame says of these."""
    return ", rules " + " ".join(f"{name} {VERSIONS[name]}" for name in names) if F.plan else ""
