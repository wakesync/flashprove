# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Stored tensors that one line can make again from their table's planes. See spec/MACHINE.md, section 7."""

from plan.bounds import signed
from plan.folds import digits
from plan.tensors import Form, Virtual


def formula(a):
    """(factors, plus, shift) if a is (the product of the factors + plus) / 2^shift, with forms of one table. Otherwise None."""
    if isinstance(a, Form):
        return None if a.varying or a.long else ([a], a.table.form({}), 0)
    if not isinstance(a, Virtual):
        return None
    terms = []
    for coef, factors in a.definition.terms:
        parts = [variables == a.axes and formula(leaf) for leaf, variables in factors]
        if not all(part and not (part[1].coefs or part[1].c0 or part[2]) for part in parts):
            return None
        terms.append((coef, [form for part in parts for form in part[0]]))
    *others, (coef, forms) = sorted(terms, key=lambda term: len(term[1]))
    shift = next((k for k in range(48) if all(abs(signed(c << k)) < 2**62 for c, _ in terms)), None)
    if len({form.table for _, own in terms for form in own}) != 1 or any(own[1:] for _, own in others) or shift is None:
        return None
    plus = sum((signed(c << shift) * (own[0] if own else 1) for c, own in others), forms[0].table.form({}))
    fits = (
        not (others or forms[1:] or shift)
        or len(forms) <= 3
        and a.array
        and 8 * (a.array.buffer.digits or 16) + shift <= 64
    )
    return ([signed(coef << shift) * forms[0], *forms[1:]], plus, shift) if fits else None


def unpack(program, a):
    """Writes the line that makes a from its table's planes."""

    def spelled(form):
        return [form.coefs.get(i, 0) for i in range(t.width)], form.c0

    (first, *others), plus, shift = formula(a)
    t, forms = first.table, [first, *others, *[plus] * bool(plus.coefs or plus.c0)]
    planes, slots = t.planes or t.handle.planes, t.abreast
    if forms[1:] or shift:
        program.formula(
            a.array, planes, slots, [(*spelled(form), min(digits(form), 8)) for form in forms], 1 + len(others), shift
        )
    else:
        program.values(a.array, planes, slots, *spelled(first))
