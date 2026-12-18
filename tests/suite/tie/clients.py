# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The masks under the commitments to requests, at a random layout and random values of the streams."""

from math import prod
from random import Random

import numpy as np

from flow import Flow, atom
from planned import P


def run_ahead(state, drawn):
    """The values of the buffers that the lines ahead of the line batch make of streams, lists and the layout. 'drawn' gets the streams' values."""
    random, cards, values, flow = Random(1), state.cards, {}, Flow(state.cards, state.buffers)

    def index(v):
        return flow.index(v, x["dims"]) + (v["ls"] * read(v["l"]) if "l" in v else 0)

    def read(v):
        return np.take_along_axis(np.broadcast_to(a := values[v["b"]], (cards, a.shape[1])), index(v), 1)

    def by_card(v):
        return state.buffers[v["b"]]["each"] or v.get("c") or "l" in v and by_card(v["l"])

    for at, x in enumerate(state.lines[: state.lines.index(state.batch)]):
        op, outs = x["op"], [*state.names(x.get("out"))]
        b = next(iter(outs), None)
        if op in ("random", "zero", "sum", "copy", "layout", "const"):
            shape, kind = (flow.rows(b), state.buffers[b].get("n")), state.buffers[b]["kind"]
        ins = [x["in"]] if op == "copy" else x["in"] if op == "sum" else ()
        if op == "layout":
            values[b] = values["layout"] = first = np.zeros((cards, shape[1]), np.int64)
            for k, j in np.ndindex(first.shape):
                span = j % x["spans"]
                first[k, j] = span if not span or random.random() < 0.4 else first[k, j - 1]
        elif op == "const" and kind == "list":
            values[b] = np.array([x["data"]])
        elif op == "random" and x["key"] == "proof" and kind == "field":
            values[b] = np.zeros(shape, object)
            for k, j in np.ndindex(shape):
                values[b][k, j] = drawn[atom(state.serial[at], k, j)] = random.randrange(P)
        elif op == "zero":
            values[b] = np.broadcast_to(np.zeros((), object), shape)
        elif len(ins) == 1 and values.keys() >= {*state.names(ins), *outs[1:]}:
            out = values[b] = np.array(values.get(b, np.full(shape, None)))
            to, new = index(x["out"]), read(ins[0]) * x.get("scale", 1)
            acting = range(cards) if by_card(x["out"]) or by_card(ins[0]) else [0]
            for k in () if x.get("add") else acting:
                out[k % len(out), to[k]] = new[k] if op == "copy" else 0
            for k in acting if op == "sum" else ():
                np.add.at(out[k % len(out)], to[k], new[k])
        elif op == "call":
            [values.pop(x["bufs"][role], None) for role in x.get("writes", ())]
        else:
            values.pop(b, None)
    return values


def planned(state, drawn, layout):
    """The plan's masks of scores and of bits, by number."""
    plan = state.plan
    masks = {i: [0] * state.batch["count"] for i in (plan.clients[0], plan.clients[-2])}
    for n in plan.mask:
        coef, bound, factors = plan.term(1, n)
        grid = dict(zip(bound, np.indices([top + 1 for top, _ in bound]).reshape(len(bound), -1)))
        holds = np.ones(prod(top + 1 for top, _ in bound), bool)
        for kind, (i,), args in factors:
            assert kind == b"leaf" and coef == 1
            first, *second = (c + sum(m * grid[v] for m, v in terms) + 0 * holds for c, terms in args)
            if i in masks:
                out, to = masks[i], first
            elif i in plan.random:
                leaf, entry = i, first * (plan.random_shape(i)[1] + 1) + second[0]
            else:
                table = layout.ravel() if plan.data[i][0] == "first" else np.array(plan.data[i][1])
                holds &= table[first] == second[0]
        for number, j in zip(to[holds].tolist(), entry[holds].tolist()):
            out[number] += drawn.get(state.atom_of.get((leaf, j)), 1)
    return masks.values()


def check(state):
    batch, drawn = state.batch, {}
    values, served = run_ahead(state, drawn), max(x["first"] + x["count"] for x in state.lines if x["op"] == "receipts")
    spare = {x for atom, x in drawn.items() if atom not in state.cover}
    for key, wanted in zip(("masks", "verdicts"), planned(state, drawn, values.get("layout"))):
        if key in batch and batch[key]["b"] not in values:
            state.fault("a line that isn't followed makes the requests' masks", batch, key)
            continue
        made = values[batch[key]["b"]][0][batch[key].get("o", 0) :] if key in batch else [0] * batch["count"]
        for number, (x, y) in enumerate(zip(made[: batch["count"]], wanted, strict=True)):
            if number >= served and not y and x in spare:
                state.notes["numbers without a request have a spare entry of a stream as mask, and 0 in the plan"] += 1
                spare.remove(x)
            elif (x - y) % P:
                state.fault("a request's committed mask isn't the plan's", batch, key, number)
