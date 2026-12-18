# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Seeds that neither side picks alone.

    python3 run/seeds.py SITE COUNT    writes a new sheet of hands, for one client alone

The provider draws shares and hands out their hashes. A client names one and adds fresh bytes. A share serves one request.
"""

import fcntl
import json
import os
import re
import struct
import sys
from hashlib import blake2b
from itertools import count
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import own


def H(tag, x):
    return blake2b(x + bytes([0, tag + 128] if len(x) % 2 else [tag])).digest()[:32]


def fits(line, share):
    return H(36, bytes.fromhex(share)).hex() == line["hand"] and len(share) == 64


def seed(weights_id, line, share, prompt):
    nonce, temperature = H(36, bytes.fromhex(line["mine"] + share)), [line["temperature"]] * (
        line["temperature"] != 256
    )
    numbers = [len(prompt), *prompt, *temperature]
    return H(35, bytes.fromhex(weights_id) + nonce + struct.pack(f"<{len(numbers)}I", *numbers)).hex()


def hand(site, number):
    for folder in "private/shares", "hands":
        (site / folder).mkdir(mode=0o700, exist_ok=True)
    name = next(str(k) for k in count() if not (site / f"private/shares/{k}").exists())
    shares = [os.urandom(32) for _ in range(number)]
    for folder, lines in ("private/shares", shares), ("hands", [H(36, u) for u in shares]):
        with open(site / folder / name, "x", opener=lambda *x: os.open(*x, 0o600)) as file:
            file.writelines(x.hex() + "\n" for x in lines)
    return site / "hands" / name


class Shares:
    def __init__(self, site):
        self.folder, self.sheets, self.shares = site / "private/shares", set(), {}
        self.file, self.spent = open(site / "private/revealed", "a+"), {}
        self.file.seek(0)

    def look(self):
        for path in {(x, x.stat().st_size) for x in self.folder.iterdir()} - self.sheets:
            self.sheets.add(path)
            self.shares |= {
                H(36, bytes.fromhex(u)).hex(): u for u in re.findall("^[0-9a-f]{64}$", path[0].read_text(), re.M)
            }

    def reveal_all(self, lines):
        """A share is spent on a whole line, so that a run can be repeated. None stands for a hand that is unknown or spent."""
        self.look()
        fcntl.flock(self.file, fcntl.LOCK_EX)
        for words in map(str.split, self.file.read().splitlines()):
            self.spent.setdefault(*(words + ["", ""])[:2])
        shares = []
        for line in lines:
            hand, what = str(line.get("hand")), H(9, json.dumps(line, sort_keys=True).encode()).hex()
            if hand in self.shares and hand not in self.spent:
                self.file.write(f"\n{hand} {what}\n")
            shares.append(
                self.shares[hand] if hand in self.shares and self.spent.setdefault(hand, what) == what else None
            )
        self.file.flush()
        os.fsync(self.file)
        fcntl.flock(self.file, fcntl.LOCK_UN)
        return shares


if __name__ == "__main__":
    if "-h" in sys.argv or len(sys.argv) != 3 or not re.fullmatch("[1-9][0-9]{0,6}", sys.argv[2]):
        own.usage(__doc__)
    print(hand(own.begun(Path(sys.argv[1]).resolve(), new=False), int(sys.argv[2])))
