# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The settings of long requests, as the kernel's side reads them."""

from functions.ints.as_text import Seen, lines, text


def whole_lines(s, model, short):
    """The lines of short requests, and then the plan."""
    tables = {t.name: t for t in model.F.tables}
    fields = {name: {key: len(planes) for key, planes in t.fields.items()} for name, t in tables.items()}
    plan = []
    for i in range(len(s["layers"])):
        at = f"layer{i}"
        inner, outer, heads = (fields[f"{at}/{name}"] for name in ("inner/scale", "outer/scale", "heads"))
        seen = model.seen[at]
        plan.append(
            (
                seen.bound,
                seen.ceiling,
                *heads.values(),
                fields[f"{at}/own0/scores"]["gap"],
                fields.get(f"{at}/earlier0/scores", fields.get(f"{at}/inner0/scores", {"gap": 0}))["gap"],
                fields.get(f"{at}/own0/tops", {"over": 0})["over"],
                inner["rest"],
                inner["m"],
                outer["rest"],
                outer["m"],
                outer["over"],
                seen.own,
                seen.pairs,
            )
        )
    yield from lines(s, short)
    yield len(model.cos) // 32, len(plan)
    yield from plan
    if limits := getattr(model.F, "limits", None):
        names = [f"layer{i}/{name}" for i in range(len(plan)) for name in ("stream/rest", "keys", "inner")]
        yield "marks", limits.words, [limits.taken.get(name, 0) for name in ("start/stream/rest", *names)]


def whole_lineup(settings, model, cards):
    short = Seen(settings, cards, cards, 32, turns=settings["chunk"], plan=False)
    return "every\n" + "".join(text(x) + "\n" for x in (*whole_lines(settings, model, short), model.at_once))
