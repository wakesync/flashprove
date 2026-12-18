# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a provider does behind a proof: told.py RECEIPTS OPENINGS OUT CALL... writes the clients' lines, with the bits that this call of a verifier prints.
It prints none on a false proof. Then they are those of the lines in the file HONEST, so that no other verifier refuses for the bits alone."""

import json
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from functions.ends import revealed


def told(receipts, openings, *call, honest=()):
    said = "".join(f"request {r['number']}: bits {r['bits']}\n" for r in honest)
    said += subprocess.run([*call, "--openings", openings], stdout=subprocess.PIPE, text=True).stdout
    own = revealed.told(map(json.loads, Path(receipts).read_text().splitlines()), Path(openings).read_text(), said)
    return [*map(json.dumps, own)]


if __name__ == "__main__":
    receipts, openings, out, *call = sys.argv[1:]
    honest = map(json.loads, open(os.environ.get("HONEST", os.devnull)))
    Path(out).write_text("".join(x + "\n" for x in told(receipts, openings, *call, honest=honest)))
