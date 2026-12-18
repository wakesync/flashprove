# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Ties a prover's program to Lean's schedule and plan, as reduce.cpp prints them.

python3 tie.py PROGRAM MOVES PLANS SETUP ...
"""

import gc
import sys

import clients
import own  # It fences the test.
import places
from state import State
from walk import ATOMS, RANKS, SECRECY, Walk


def main(program, moves, plans, *setups):
    state = State(program, moves, plans)
    for path in setups:
        state.read_setup(path)
    state.check_labels()
    Walk(state, ATOMS).run()
    state.check_leaves(False)
    state.counts["masks"] = len(state.cover)
    Walk(state, RANKS).run()
    Walk(state, SECRECY).run()
    # Told items have no cover, and a one-time proof's two items on kept tails go by the setups.
    if state.counts["items"] != sum(x[0] != "told" for x in state.plan.items) - 2 * (not state.batch):
        state.fault("the program doesn't meet all items of the view")
    places.check(state)
    state.check_leaves(True)
    state.batch and clients.check(state)
    for note, n in state.notes.items():
        print("note:", n, note)
    print(", ".join(f"{n} {x}" for x, n in (state.faults or state.counts).items()))
    return bool(state.faults)


if __name__ == "__main__":
    gc.disable()
    sys.exit(main(*sys.argv[1:]))
