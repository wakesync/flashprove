"""Scalar real-arithmetic readings of the two sources. Inputs are raw integers.

Each constructor owns a one-entry cache at a single precision. No imports from
candidate or fixture modules; neither reference calls into the other.
"""
from decimal import Decimal, localcontext
from functools import lru_cache


def deepseek(precision):
    @lru_cache(maxsize=1)
    def gate_branch(raw):
        g = Decimal(raw) / 256
        if g > 10:
            g = Decimal(10)
        return g, g / (1 + (-g).exp())

    def read(G, U):
        with localcontext(prec=precision):
            up = Decimal(U) / 256
            if up < -10:
                up = Decimal(-10)
            elif up > 10:
                up = Decimal(10)
            gate, activated = gate_branch(G)
            return gate, up, activated * up
    return read


def glm(precision):
    @lru_cache(maxsize=1)
    def first_chunk(raw_gate):
        gate = min(Decimal(raw_gate) * Decimal('0.00390625'), Decimal('10'))
        z = gate.exp()
        sigmoid = z / (1 + z)
        return gate, gate * sigmoid

    def apply_gate(*gate_up):
        raw_gate, raw_up = gate_up
        with localcontext(prec=precision):
            gate, silu_gate = first_chunk(raw_gate)
            up = Decimal(raw_up) * Decimal('0.00390625')
            up = max(Decimal('-10'), min(Decimal('10'), up))
            return gate, up, silu_gate * up
    return apply_gate
