# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Drops from a model's program what only works on the zeros that empty kinds leave (spec/HIDING.md, section 6)."""

from math import prod

from plan.rooms import buffers_in


class Zeros:
    """For each field buffer, the runs of entries that are 0 by the lines so far."""

    def __init__(self, cards, nothing):
        self.cards, self.nothing, self.runs = cards, nothing, {}

    def span(self, view, dims):
        steps = [s * (n - 1) for s, n in zip(view.get("s", ()), dims)] + [view.get("c", 0) * (self.cards - 1)]
        return view.get("o", 0) + sum(min(s, 0) for s in steps), view.get("o", 0) + sum(max(s, 0) for s in steps) + 1

    def has(self, view, dims, size):
        low, high = (0, size[view["b"]]) if "l" in view else self.span(view, dims)
        return any(a <= low and high <= b for a, b in self.runs.get(view["b"], ()))

    def add(self, name, low, high):
        runs = self.runs.setdefault(name, [])
        near = [run for run in runs if run[0] <= high and low <= run[1]]
        runs[:] = [run for run in runs if run not in near] + [
            (min(low, *(a for a, _ in near), low), max(high, *(b for _, b in near), high))
        ]

    def remove(self, name, low, high):
        self.runs[name] = [
            part
            for a, b in self.runs.get(name, ())
            for part in ((a, min(b, low)), (max(a, high), b))
            if part[0] < part[1]
        ]

    def cleared(self, line, out, dims, size):
        """The line, as one that sets its output to 0."""
        if self.has(out, dims, size):
            return []
        if "l" not in out:
            kept = [d for d, s in enumerate(out["s"]) if s]
            out, dims = out | {"s": [out["s"][d] for d in kept] or [0]}, [dims[d] for d in kept] or [1]
            low, high = self.span(out, dims)
            if high - low == prod(dims) * (self.cards if out.get("c") else 1):
                self.add(out["b"], low, high)
        line.op, line.fields = "sum", {"dims": dims, "out": out, "in": [], "scale": 0, "add": False}
        return [line]

    def summands(self, fields, size):
        first, linear_zeros = fields["coef"].get("o", 0), []
        for i, s in enumerate(fields["summands"]):
            dims, secrets = [dim["n"] for dim in s["dims"]], [x for x in s["in"] if x["secret"]]
            if any(not x["secret"] and self.has(x, dims, size) for x in s["in"]):
                linear = sum(x["pow"] for x in secrets) == 1
                kept = [x for x in secrets if not linear and not self.has(x, dims, size)]
                had = [d for d in range(len(dims)) if any(x["s"][d] for x in kept)]
                nothing = {"b": self.nothing.name, "s": [0] * len(had), "secret": False, "pow": 1}
                inputs = [
                    (
                        x | {"s": [x["s"][d] for d in had]}
                        if any(x is y for y in kept)
                        else nothing | {"secret": True, "pow": x["pow"]}
                    )
                    for x in secrets
                ]
                fields["summands"][i] = {"dims": [s["dims"][d] for d in had], "in": [nothing, *inputs]}
                linear_zeros += [first] * linear
            first += len(secrets)
        return linear_zeros

    def take(self, line):
        op, fields = line.op, line.fields
        size = {b.name: b.n for b in (*line.reads["p"], *line.reads["v"], *line.writes, self.nothing)}
        is_field = (
            all(b.kind == "field" for b in line.writes)
            and "prime" not in (fields or {})
            and "clear" not in (fields or {})
        )
        made, zeros = [line], []
        if op == "zero" and is_field:
            if self.has({"b": fields["out"], "l": 0}, (), size):
                return []
            self.add(fields["out"], 0, size[fields["out"]])
            return made
        if (
            op == "sum"
            and is_field
            and (not int(fields["scale"]) or any(self.has(x, fields["dims"], size) for x in fields["in"]))
        ):
            made = [] if fields["add"] else self.cleared(line, fields["out"], fields["dims"], size)
        elif op == "copy" and is_field and self.has(fields["in"], fields["dims"], size):
            made = self.cleared(line, fields["out"], fields["dims"], size)
        elif op == "spread" and is_field and self.has(fields["in"] | {"s": [1]}, [fields["n"] * self.cards], size):
            made = self.cleared(line, fields["out"] | {"s": [1]}, [fields["n"]], size)
        else:
            if op == "sumcheck" and "prime" not in fields:
                zeros = self.summands(fields, size)
            if op in ("sum", "copy") and "l" not in fields["out"]:
                self.remove(fields["out"]["b"], *self.span(fields["out"], fields["dims"]))
            else:
                for b in line.writes:
                    self.runs.pop(b.name, None)
            for at in zeros:
                self.add(fields["coef"]["b"], at, at + 1)
            if op == "const" and is_field and not any(map(int, fields["data"])):
                self.add(fields["out"], 0, size[fields["out"]])
        if op in ("sum", "copy", "spread", "sumcheck"):
            names = buffers_in(line.fields)
            line.reads = {
                side: [
                    b
                    for b in dict.fromkeys([*reads, self.nothing])
                    if b.name in names and (b not in line.writes or b in reads)
                ]
                for side, reads in line.reads.items()
            }
        return made


def without_zeros(program):
    zeros = Zeros(program.cards, program.nothing)
    program.lines = [
        x for line in program.lines for x in (zeros.take(line) if line.op and line.op != "drop" else [line])
    ]
