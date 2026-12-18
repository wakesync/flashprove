# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The plain prover, driven like the GPU prover under "--batches -". What follows that word is for the GPUs alone."""

import subprocess
import sys
from hashlib import blake2b
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parent.parent))
import own

for number, line in enumerate(sys.stdin):
    words = [word.replace("%", str(number)) for word in sys.argv[1 : sys.argv.index("--batches")]]
    seed = ["--seed", "-"] * bool(line.split())
    if code := subprocess.run(
        [Path(__file__).with_name("prove"), *words, *seed], input=line[:64], text=True
    ).returncode:
        sys.exit(code)
    if "trial" in line:
        x = (proof := Path(words[1])).read_bytes()
        proof.write_text(blake2b(x + bytes([0, 137] if len(x) % 2 else [9])).hexdigest()[:64])
    print(f"batch {number}\nwrote {words[1]}", flush=True)
