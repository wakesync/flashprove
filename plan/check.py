# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tests a function's rules on the trace of its Python model. Meant for toy sizes. The fixed prime stands in for a drawn one. See README.md."""

from fractions import Fraction
from functools import cache
from math import prod

import numpy as np

from plan.program import PRIME
from plan.rationals import residue
from plan.tensors import Form, Map, Part, Public, Virtual, aligned, size


@cache
def bf16_numbers():
    def number(bits):
        exponent = bits >> 7 & 255
        return (-1) ** (bits >> 15) * (bits % 128 + 128 * (exponent > 0)) * Fraction(2) ** (max(exponent, 1) - 134)

    return np.array([number(bits) for bits in range(2**16)], object)


def from_bf16(data):
    return bf16_numbers()[data.view(np.uint16)]


def check(F, call, weights=None, config=None):
    """Runs F's calls through the model (cpu/TRACE.md), prints what fails and returns whether all holds."""
    trace = Trace(F, {})
    trace.run(call, weights, F.program.header["config"] | (config or {}))
    faults = list(trace.faults())
    print("\n".join(faults) or "All rules hold.")
    return not faults


def read(folder, name, paddings):
    if not (padding := paddings.get(name)):
        return np.fromfile(f"{folder}/{name}", np.int8)
    blocks, (lines, length) = np.array(padding["blocks"]), padding["own"]
    padded = np.zeros((len(blocks), *padding["room"]), np.int8)
    if (used := blocks >= 0).any():
        file, stride = np.memmap(f"{folder}/{padding['file']}", mode="r"), length + padding.get("gap", 0)
        own = np.ndarray(
            (blocks.max() + 1, lines, length), np.int8, file, padding.get("at", 0), (lines * stride, stride, 1)
        )
        padded[used, :lines, :length] = own[blocks[used]]
    return padded


def signed(x):
    return (x + PRIME // 2) % PRIME - PRIME // 2


def largest(x):
    return max(int(np.max(x)), -int(np.min(x)), 1)


def narrowed(x):
    return np.asarray(x).astype(np.int64 if largest(x) < 2**62 else object)


def one_hot(index, axes):
    return (index[..., None] == np.arange(size(axes))).astype(np.int64).reshape(*index.shape, *(a.size for a in axes))


class Trace:
    """The values of tensors, from memory: {buffer: numpy array [cards, n]}."""

    def __init__(self, F, memory):
        self.F, self.memory, self.values, self.bits = F, memory, {}, {}

    @staticmethod
    def inputs(a):
        """The arrays that the value of a tensor depends on."""
        for leaf in (leaf for term in a.terms for leaf, _ in term.factors if leaf.reads):
            if isinstance(leaf, Form):
                yield leaf.table.planes
            else:
                yield from [leaf.array] if leaf.array else Trace.inputs(leaf.definition)

    def run(self, call, folder, config):
        def load(name, file, array):
            out, data = self.buffer(array), read(folder, name, config.get("padding", {}))
            if file.bf16:
                out[:] = from_bf16(data.ravel()).reshape(out.shape)
            else:
                out[:] = sum(x.astype(out.dtype) << 8 * d for d, x in enumerate(data.reshape(file.digits, *out.shape)))

        F = self.F
        for w in (w for commitment in F.commitments for w in commitment.values()):
            load(w.name, w.file.buffer, w.array)
        for step in F.calls:
            if step[0] in ("fetch", "await"):
                load(step[1]["file"], step[3]["out"].buffer, step[3]["out"])
            else:
                name, args, reads, writes = step
                call(name, args or {}, {role: self.buffer(a) for role, a in (reads | writes).items()}, config)
        if F.parts:
            self.buffer(F.program.draw_prime())[:] = [*(pow(2, i, PRIME) for i in range(-2048, 2048)), PRIME]
            with F.program.late():
                for part in F.parts:
                    part.load(F.program)
                    line = F.program.lines[-1]
                    call(
                        line.fields["name"],
                        line.fields["args"],
                        dict(zip(line.fields["bufs"], map(self.buffer, line.reads["p"]))),
                        config,
                    )

    def buffer(self, array):
        b = array.buffers()[0]
        if b not in self.memory:
            wide = b.kind == "field" or b.kind == "int" and b.digits > 7
            kind = object if wide else {"int": np.int64, "raw": np.uint8}.get(b.kind, np.uint32)
            self.memory[b] = x = np.zeros((self.F.card.size if b.each else 1, b.n), kind)
            data = next((key[1] for key, const in self.F.program.consts.items() if const.buffer is b), None)
            if data:
                x[:] = [entry % PRIME for entry in data]
            elif b.kind == "field":  # It stands for coins.
                x[:] = np.random.default_rng(len(self.memory)).integers(1, 100, x.shape).tolist()
        return self.memory[b]

    def planes(self, t):
        if t not in self.bits:
            self.bits[t] = t.bits_of(self.buffer(t.planes))
        return self.bits[t]

    def leaf(self, leaf):
        if leaf not in self.values:
            shape = [a.size for a in leaf.axes]
            if isinstance(leaf, Form):
                x = self.form(leaf)
            elif isinstance(leaf, Map):
                x = one_hot(
                    self.buffer(leaf.array).reshape(shape[: len(leaf.source)]) if leaf.data is None else leaf.data,
                    leaf.target,
                )
            elif isinstance(leaf, Public) and leaf.data is not None:
                x = leaf.data
            elif isinstance(leaf, Virtual) and not leaf.array or isinstance(leaf, Part):
                x = self.evaluate(leaf.definition, leaf.axes)
            else:
                x = self.buffer(leaf.array).ravel()[leaf.array.offset :][: prod(shape)].reshape(shape)
            self.values[leaf] = narrowed(signed(np.frompyfunc(residue, 1, 1)(x)) if x.dtype == object else x)
        return self.values[leaf]

    def form(self, f):
        bits, t = self.planes(f.table), f.table
        if f.varying:
            rows = self.evaluate(t.varying.coefs, t.varying.axes)[~min(f.coefs)]
            rows = rows.astype(int) if largest(rows) < 2**52 else rows
            c0, *coefs = (
                aligned(np.asarray(c, rows.dtype), t.varying.axes[1:-1], t.axes) for c in np.moveaxis(rows, -1, 0)
            )
            return c0 + sum(c * plane for c, plane in zip(coefs, bits))
        if f.long:
            x = np.full(bits.shape[1:], residue(f.c0), object)
            for plane, c in f.coefs.items():
                x[bits[plane] > 0] += residue(c)
            return x
        x = np.full(bits.shape[1:], f.c0, np.int64 if abs(f.c0) + sum(map(abs, f.coefs.values())) < 2**62 else object)
        for plane, c in f.coefs.items():
            x += bits[plane].astype(x.dtype) * c
        return x

    def evaluate(self, a, axes):
        total = np.zeros([axis.size for axis in axes], object)
        for term in a.terms:
            total = total + self.product(term, axes).astype(object) * signed(term.coef)
        return np.asarray(signed(total), object)

    def product(self, term, axes):
        variables = [v for v in term.variables if v.size > 1]
        kept = tuple(v for v in axes if v in variables)
        arrays = [self.leaf(leaf) for leaf, _ in term.factors]
        bound = prod(map(largest, arrays)) * size(variables) // size(kept)
        kind = np.float64 if bound < 2**53 else np.int64 if bound < 2**63 else object
        operands = [np.ones((), kind), []]
        for x, (_, vs) in zip(arrays, term.factors):
            operands += [x.squeeze().astype(kind), [variables.index(v) for v in vs if v.size > 1]]
        x = np.asarray(np.einsum(*operands, [variables.index(v) for v in kept], optimize=("greedy", 2**28)), kind)
        return aligned(x.astype(np.int64) if kind is np.float64 else x, kept, axes)

    def faults(self):
        def unless_zero(what, x, axes):
            wrong = np.argwhere(np.asarray(x != 0)[None])[:, 1:]
            if len(wrong):
                where = " ".join(f"{a}={i}" for a, i in zip(axes, wrong[0]))
                yield f"{what}: {len(wrong)} of {np.size(x)} entries fail, first at {where} by {x[tuple(wrong[0])]}"

        def rule(what, a, bits=None):
            if bits is None:
                names = ", ".join(dict.fromkeys(leaf.name for t in a.terms for leaf, _ in t.factors if leaf.reads))
                return unless_zero(f"{what} on {names}", self.evaluate(a, a.axes), a.axes)
            return unless_zero(f"the size of {a}", self.leaf(a) * (abs(self.leaf(a)) >> bits != 0), a.axes)

        for a in self.F.stores:
            x, top = (
                self.leaf(a).astype(object),
                (256 ** (17 if a.array.buffer.exact else a.array.buffer.digits) - 1) // 255,
            )
            yield from unless_zero(f"the digits of {a}", x * ((x < -128 * top) | (x > 127 * top)), a.axes)
            yield from unless_zero(f"the store {a}", signed(x - self.evaluate(a.definition, a.axes)), a.axes)
        for a in self.F.parts:
            yield from unless_zero(
                f"the part {a}", signed(self.buffer(a.array).reshape(self.leaf(a).shape) - self.leaf(a)), a.axes
            )
        for t in self.F.tables:
            if self.buffer(t.planes).reshape(-1, t.planes.axes["row"])[:, t.abreast * t.width :].any():
                yield f"the unused rows of {t} aren't 0"
            for i, (f, g, *more) in enumerate(t.entry_rules):
                value = (
                    sum(self.form(a).astype(object) * self.form(b) for a, b in [(f, g), *zip(more[::2], more[1::2])])
                    if more
                    else self.form(f) * (self.form(g) != 0)
                )
                yield from unless_zero(f"entry rule {i} on {f} and {g}", value, t.axes)
            for f in t.one_hots:
                axes, array = f.where
                others = (t.card, *array.axes)
                hot = one_hot(self.buffer(array).reshape([a.size for a in others]), axes)
                yield from unless_zero(f"the list of {f}", self.leaf(f) - aligned(hot, others + axes, t.axes), t.axes)
            for i, a in enumerate(t.rules + t.exact_rules):
                yield from rule(f"rule {i} of {t}", a)
            for a, bits in t.wholes:
                yield from rule("", a, bits)
        for a, bits in self.F.joined + self.F.waiting:
            yield from rule("a rule", a, bits)
