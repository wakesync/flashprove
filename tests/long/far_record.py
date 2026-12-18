# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""record.py takes the far function in its one form, and says plainly what it refuses.

python3 tests/long/far_record.py
"""

import sys
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parents[2])
import record


def refusal(**model):
    try:
        record.checked({"function": "far"} | model, Path("model"))
    except SystemExit as why:
        return str(why)


for length in record.far.LENGTHS:
    assert not refusal(length=length) and not refusal(length=length, safeguard={"question": 3}, thin=False)
assert "only with" in refusal(length=2**14, thin=True) and "cannot have" in refusal(length=2**14, rounded=True)
for length in 128, 2**13, 3 * 2**13, 2**18, 2**20, "16384":
    assert 'need a "length"' in refusal(length=length, for_tests=False)
assert 'need a "length"' in refusal() and 'need a "length"' in refusal(rooms=[2**14, 128], thin=True)
assert not refusal(rooms=record.far.LENGTHS, thin=True) and not refusal(rooms=[["bf16-16K", 2**14]])
assert all("key's name" in refusal(rooms=[[name, 2**14]]) for name in ("/dev/shm/x", "../x", "0", "tapes", ""))
assert all(
    "window" in refusal(length=2**14, safeguard=x) for x in ({"window": 1025}, {"windows": [1025]}, {"classifier": 9})
) and not refusal(length=2**14, safeguard={"window": 1024})
assert not refusal(length=128, thin=True, for_tests=True)
assert "for_tests=true" not in record.planner(
    record.checked({"function": "far", "length": 128, "for_tests": True}, Path("model")), "proof", Path("out"), True
)
print("ok")
