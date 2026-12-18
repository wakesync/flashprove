# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Large weights stay on the card in their packed form (pack.py), and are unpacked for each stretch of uses."""

from copy import copy

from plan.early_rows import changed

UNPACK_COST, UPLOAD_COST = 2, 15  # as for recipes; the upload runs beside other work
MARGIN = 0.8e9  # of room that stays free


def packed(lines, sizes, new):
    """sizes has a card's packed bytes by file. It returns the lines and further recipes."""
    out, recipes, held, coming, due, start = [], {}, {}, set(), {}, None
    optional = {line.writes[0] for line in lines if line.fields.get("name") == "await" and "if" in line.fields["args"]}
    for line in lines:
        name, file = line.fields.get("name"), line.fields.get("args", {}).get("file") if line.op == "call" else None
        if name not in ("fetch", "await") or file not in sizes or line.fields.get("late") or line.writes[0] in optional:
            if line.op == "aside":
                start = len(out) if line.fields["track"] else None
            for b in [
                b for b in line.reads["p"] if b in due and "p" in line.who
            ]:  # Weights are unpacked just ahead of their first use, on the main track.
                at = len(out) if start is None else start
                out[at:at] = due.pop(b, [])
            out.append(line)
        elif name == "fetch" and file in held:  # If there is no room to keep it, it comes again from here on.
            out[-1] = copy(out[-1])
            out[-1].berth = True
        elif name == "fetch":
            form = held[file] = new("raw", f"packed {file}", sizes[file])
            out.append(changed(line, line.fields | {"bufs": {"out": form.name}}, writes=[form]))
            coming.add(file)
            recipes[form] = copy(out[-1]), UPLOAD_COST
            recipes[form][0].ahead = changed(line, out[-1].fields | {"name": "await"}, writes=[form])
        else:
            form, whole = held[file], line.writes[0]
            recipes[whole] = (
                changed(
                    line,
                    line.fields | {"name": "unpack", "bufs": {"in": form.name, "out": whole.name}},
                    [form],
                    [whole],
                ),
                UNPACK_COST,
            )
            due[whole] = [recipes[form][0].ahead] * (file in coming) + [recipes[whole][0]]
            coming.discard(file)
    assert not due
    return out, recipes
