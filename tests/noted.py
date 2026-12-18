#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""cpu/prove, for tests/rehearse.py. If the proof has the name NOTED, a copy of the prover that prints its state at each proof of work
must write the same bytes, and each nonce must be the least that passes. With WHOLE the copy also writes its code words,
and proves once more under another key."""

import os
import subprocess
import sys
from hashlib import blake2b
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import own  # It writes through no link.

COPY = r"""mkdir -p out/noted/new; find cpu -type f ! -name '*.o' ! -name prove -exec cp -p --parents -t out/noted/new {} +
cd out/noted; ln -sfn ../../verifier ../../third_party ../../prover ../../VERSION .
sed -i 's|^    proof += nonce;|    if (bits) printf("work %d %zu %s\\n", bits, proof.size(), hex(s).c_str());\n&|' new/cpu/hash.h
sed -i 's|"proof", string(32, 1)|"proof", string(32, getenv("OTHER") ? 9 : 1)|' new/cpu/main.cpp
sed -i 's|^  tree.levels = build_tree(tree.code, op);|&\n  if (string all; getenv("WHOLE")) {\n    for (i64 i = 0; i < op.num("n"); i++) all += column(tree.code, i);\n    write_file(options["proof"] + ".word." + to_string(line_number), all);\n  }|' new/cpu/commit.cpp
cd new; for x in $(find cpu -type f); do cmp -s $x ../$x || cp --parents $x ..; done; make -s -C ../cpu -j8"""

program, proof, *more = sys.argv[1:]
if noted := Path(proof).name == os.environ.get("NOTED"):
    os.environ["PROVE_REPLACES"] = "1"
    subprocess.run(["flock", "out", "sh", "-ec", COPY], check=True)
    if os.environ.get("WHOLE"):
        other = {key: x for key, x in os.environ.items() if key != "WHOLE"} | {"OTHER": "1"}
        subprocess.run(["out/noted/cpu/prove", program, f"{proof}.other", *more], check=True, env=other, stdout=subprocess.DEVNULL)
    words = [x for i, x in enumerate(more) if "--dump" not in more[max(i - 1, 0) : i + 1]]
    said = subprocess.check_output(["out/noted/cpu/prove", program, f"{proof}.noted", *words], text=True)
subprocess.run(["cpu/prove", *sys.argv[1:]], check=True)
if noted:
    assert (shown := Path(proof).read_bytes()) == Path(f"{proof}.noted").read_bytes(), "the copy writes another proof"
    works = [line.split()[1:] for line in said.splitlines() if line.startswith("work ")]
    for bits, at, state in works:
        test = lambda v: blake2b(bytes.fromhex(state) + v.to_bytes(8, "little") + bytes([44])).digest()[:8]
        passes = lambda v: int.from_bytes(test(v), "little") % 2 ** int(bits) == 0
        nonce = int.from_bytes(shown[int(at) :][:8], "little")
        assert passes(nonce) and not any(map(passes, range(nonce))), f"the nonce at byte {at} isn't the least"
    print(len(works), "nonces are the least")
