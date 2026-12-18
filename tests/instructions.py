# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""No machine knows an instruction that the spec lacks, and both provers know the same: python3 tests/instructions.py"""

import re
import sys
from pathlib import Path

__debug__ or sys.exit("This needs its asserts.")
ROOT = Path(__file__).resolve().parent.parent


def found(pattern, *files):
    texts = (path.read_text() for names in files for path in ROOT.glob(names))
    return {name for text in texts for names in re.findall(pattern, text, re.M) for name in re.findall("[a-z]+", names)}


ARM = r'^ {12}((?:"[a-z]+" \| )*"[a-z]+")(?: if .*)? =>'
spec = found(r"\*\*([a-z]+)\*\*", "spec/MACHINE.md", "spec/ENDS.md", "spec/LO*.md")
spec |= {"buf", "c", "pv", "v"}  # a declaration, and the values of "who"
INNER = {"mark", "reopen", "rewind"}  # The GPU prover writes these into its own copy of a program.
CHECKS = {"bitweigh", "feed", "reveal", "call"}  # One prover passes over these, or takes them elsewhere.
machines = {
    "prover": found(r"^\w*INSTRUCTION\((\w+)", "prover/**/*.cu", "prover/**/*.cpp") - INNER,
    "cpu": found(r"^\w*INSTRUCTION\((\w+)", "cpu/**/*.cpp", "cpu/*/*.h"),
    "verifier": found(ARM, "verifier/src/main.rs"),
}
assert all(len(own) > 25 for own in machines.values())
faults = [f"{name} knows {sorted(own - spec)}, which the spec doesn't" for name, own in machines.items() if own - spec]
faults += [f"only one prover knows {sorted(odd)}" for odd in [(machines["prover"] ^ machines["cpu"]) - CHECKS] if odd]
sys.exit("\n".join(faults) or print("ok"))
