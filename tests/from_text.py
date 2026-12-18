# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The record for a toy in integers, from the texts of its settings, constraints and keys."""

from pathlib import Path

from statement import derive, fitted, specified

EXAMPLES = Path(__file__).resolve().parent.parent / "examples"


def model(weights, out, rules=None, context=None, **par):
    """Lays the texts in OUT. PAR has the fields that differ from toy.par."""
    fitted.write(out, *fitted.written(weights, context, "Toy"))
    lines = (EXAMPLES / "toy.par").read_text().splitlines()[:-1]
    (out / "par").write_text("\n".join([x for x in lines if x.split()[0] not in par] + [f"{key} = {x}" for key, x in par.items()]) + "}")
    (out / "rules").write_text(rules or (EXAMPLES / "toy.constraints").read_text())
    paths = [*map(out.joinpath, ("model", "rules", "par"))]
    for name, file in specified.named_files(paths).items():
        (out / name).write_bytes(file)
    return derive.recorded(*specified.given(*paths), out) | {"settings": weights}
