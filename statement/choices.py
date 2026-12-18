# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Secret choices in a one-time program. The prover finds them by comparisons, and commits them as advice. See FIXES.md."""

from decimal import Decimal

from plan.function import new_array
from plan.once import LIMB
from plan.program import ceil_div
from plan.tensors import Axis


def positive(x):
    assert type(x) in (int, float, Decimal) and 0 < x < 2**62, f"fixes can't have the number {x!r}"
    return Decimal(str(x))


def fixes(F, key):
    own = F.plan and F.engine.settings.fixes.get(key)
    for x in own or () if key == "query_factor" else ():
        assert len(x) == 3 and positive(x["slope"]) and all(type(n) is int and positive(n) for n in (x["step"], x["offset"] + 1))
    return own


def signs(once, a, bits):
    """For the prover alone: 1 where the tensor isn't negative. It has at most so many bits."""
    top, on = ceil_div(bits, LIMB), once.ordered(a)
    assert LIMB * top < 126
    values, limb = once.values(a + (1 << LIMB * top)), Axis("top_limb", top + 1)
    card, on = on[: values.per_card], tuple(x.sized(int(x.size)) for x in on[values.per_card :])
    out = new_array(once.p, "int", "limbs", (*card, limb, *on), 1)
    once.p.emit(
        "limbs",
        {"out": out.buffer.name, "in": values.spot(), "n": values.size, "width": LIMB},
        [values],
        [out],
        can="p",
    )
    return once.F.given((*card, *on), once.p.sum(on, out.at(**{limb: top})))


def bits(once, a, live=()):
    """Advice of bits, which an honest prover sets to the tensor. They count only where these axes are live."""
    w = once.limbs(once.values(a), [dict(zip(live, live)).get(x, x) for x in once.ordered(a)], 1, 1)
    return w.sum(w.limb)
