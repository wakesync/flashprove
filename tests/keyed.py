# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A block of a secret stream (spec/MACHINE.md, section 1), from each prover's hash on the host, equals that of Python's BLAKE2b.
So do the hashes of all lengths up to 1,025 bytes, and the number to which the tests in Rust hold theirs."""

import struct
import subprocess
import tempfile
from hashlib import blake2b
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BLOCKS = {
    "prover/hash.h": "Secrets{Secrets::behind({{1, 2, 3, 4}}), 6, 7, true}.block(5).h",
    "cpu/hash.h": "secret_block(little(8, 1) + little(8, 2) + little(8, 3) + little(8, 4), 6, 7, 5).data()",
}
wanted = blake2b(struct.pack("<3QB", 5, 6, 7, 45), key=struct.pack("<4Q", 1, 2, 3, 4)).digest()
with tempfile.TemporaryDirectory() as folder:
    for header, block in BLOCKS.items():
        source = f"#include <cstdio>\nint main() {{ fwrite({block}, 1, 64, stdout); }}\n"
        subprocess.run(
            [*"g++ -std=c++20 -march=x86-64-v3 -mpclmul -xc++ - -o block -include".split(), ROOT / header],
            cwd=folder,
            input=source,
            text=True,
            check=True,
        )
        assert subprocess.check_output(f"{folder}/block") == wanted, header
    text = bytes((i * 7 + i // 251) % 256 for i in range(1025))
    hashes = b"".join(blake2b(text[:n]).digest()[:32] for n in range(len(text) + 1))
    for file, of in {"prover/hash.cpp": "octets(digestOf(x.substr(0, n)))", "cpu/hash.h": "blake2b(x.substr(0, n))"}.items():
        source = f"#include <cstdio>\nint main() {{ std::string x(1025, 0); fread(x.data(), 1, 1025, stdin); for (int n = 0; n <= 1025; n++) fwrite({of}.data(), 1, 32, stdout); }}\n"
        subprocess.run(
            [*"g++ -std=c++20 -march=x86-64-v3 -mpclmul -xc++ - -o all -include".split(), ROOT / file],
            cwd=folder,
            input=source,
            text=True,
            check=True,
        )
        assert subprocess.check_output(f"{folder}/all", input=text) == hashes, file
for crate in "client/src/road", "verifier/src":
    assert blake2b(hashes[32:]).hexdigest()[:64] in (ROOT / crate / "hash.rs").read_text(), crate
print("ok")
