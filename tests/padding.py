# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""--padding skip changes no byte of a proof. Run with PYTHONPATH=.

    python3 tests/padding.py prove FOLDER                       compares the GPU prover's proofs

It takes the folders that wide.py leaves.
"""

import pathlib
import subprocess
import sys

sys.path.append(f"{sys.path[0]}/..")
import own


def prove(own, program, *options):
    requests = next(path for path in (own / "requests", own.parent / "requests") if path.exists())
    subprocess.run(
        [
            "build/prove",
            program,
            own / "proof",
            "--test-keys",
            "--keep",
            own / "keep",
            "--weights",
            own,
            "--requests",
            requests,
            "--receipts",
            own / "receipts",
            *options,
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    return (own / "proof").read_bytes()


if __name__ == "__main__":
    task, folder, equal = sys.argv[1], pathlib.Path(sys.argv[2]), {}
    for own in sorted(path.parent for path in folder.glob("*/private.json")):
        subprocess.run(
            [
                sys.executable,
                pathlib.Path(__file__).with_name("commit.py"),
                folder / "setup.jsonl",
                own / "proof",
                "--prover",
                "build/prove",
                "--test-keys",
                "--keep",
                own / "keep",
                "--weights",
                own,
            ],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        program = next(folder.glob("p*.jsonl"))
        equal[own.name] = prove(own, program) == prove(own, program, "--padding", "skip", "--batches", "2", "--check")
    print(equal)
    sys.exit(not all(equal.values()))
