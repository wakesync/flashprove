# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""tests/ends.py's toy with each request spread over all cards: python3 tests/long/spread_ends.py DIR CARDS"""

import sys

import ends as toy
from functions.ends.model import call  # for the prover
from functions.planes.ends import SpreadEnds

if __name__ == "__main__":
    cards, requests = int(sys.argv[2]), toy.toy_requests
    toy.TOY["rows"] = max(128 // cards, 32)
    toy.rules.Ends = SpreadEnds
    toy.toy_requests = lambda n, *weights: requests(n // cards, *weights[:-1], cards * weights[-1])
    toy.main(False, sys.argv[1], cards)
