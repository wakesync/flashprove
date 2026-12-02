#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""PREREG metric 3: byte comparison of the sums files that weight_sums writes at the base commit and at the head.

usage: python3 compare_base_head.py [--debug] <base checkout> <head checkout> <new work folder> <output json> [<make_model>]

Each checkout must have bin/weight_sums built from its own weight_sums/weight_sums.cpp. For every input of
weight_sums/tests/run_tests.sh (oracle seeds 1, 2, 3, 4, 100, 101, 102 at e_res 11; seed 1 at e_res 10;
seed 2 with --decode-twice for weight_sums.py; and, if <make_model> is given, the make_model model with the
arguments run_tests.sh uses), the inputs are written once with the HEAD checkout's tests/oracle.py (oracle.py
is not changed by this experiment) and each of the four programs (base C++, base Python, head C++, head
Python) writes a sums file. Recorded per input and program: exit status, SHA-256 of the file, and whether it
equals the base file of the same language and the expected file of oracle.py / make_model byte for byte.
The output json contains no path. It never prints a weight (the inputs are synthetic in any case).
"""

import hashlib
import json
import os
import subprocess
import sys

CASES = [(seed, 11, []) for seed in (1, 2, 3, 4, 100, 101, 102)] + [(1, 10, ["--eres", "10"])]
PY_ONLY = [(2, 11, ["--decode-twice"])]


def sha(path):
    with open(path, "rb") as file:
        return hashlib.sha256(file.read()).hexdigest()


def run(command, out):
    status = subprocess.run(command + ["--out", out], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode
    return status, (sha(out) if status == 0 and os.path.exists(out) else None)


def programs(checkout):
    return {
        "cpp": [os.path.join(checkout, "bin", "weight_sums"), "--threads", "2"],
        "py": [sys.executable, "-B", os.path.join(checkout, "weight_sums", "weight_sums.py"), "--workers", "2"],
    }


def main(argv):
    global CASES, PY_ONLY
    if argv[:1] == ["--debug"]:  # oracle seed 7 only, which the registered suite does not use (PREREG "Runs")
        CASES, PY_ONLY, argv = [(7, 11, [])], [], argv[1:]
    if len(argv) not in (4, 5):
        print(__doc__)
        return 2
    base, head, work, output = (os.path.abspath(a) for a in argv[:4])
    make_model = os.path.abspath(argv[4]) if len(argv) == 5 else None
    os.mkdir(work)
    arms = {"base": programs(base), "head": programs(head)}
    rows = []

    def compare(name, shards, expected, extra, languages):
        expected_sha = sha(expected)
        for language in languages:
            results = {}
            for arm in ("base", "head"):
                out = os.path.join(work, f"{name}.{arm}.{language}.txt")
                results[arm] = run(arms[arm][language] + extra + shards, out)
            rows.append({
                "input": name,
                "program": language,
                "extra_arguments": extra,
                "base_status": results["base"][0],
                "head_status": results["head"][0],
                "base_sha256": results["base"][1],
                "head_sha256": results["head"][1],
                "expected_sha256": expected_sha,
                "head_equals_base": results["head"][1] is not None and results["head"][1] == results["base"][1],
                "head_equals_expected": results["head"][1] == expected_sha,
            })

    for seed, eres, extra in CASES + PY_ONLY:
        folder = os.path.join(work, f"oracle_{seed}_{eres}")
        if not os.path.exists(folder):
            subprocess.run([sys.executable, "-B", os.path.join(head, "weight_sums", "tests", "oracle.py"), str(seed),
                            str(eres), folder], check=True, stdout=subprocess.DEVNULL)
        shards = [os.path.join(folder, f"oracle-0000{i}-of-00002.gguf") for i in (1, 2)]
        name = f"oracle.{seed}.eres{eres}" + ("".join(extra[:1]) if extra and extra[0] != "--eres" else "")
        languages = ["py"] if (seed, eres, extra) in PY_ONLY else ["cpp", "py"]
        compare(name, shards, os.path.join(folder, "expected.txt"), extra, languages)

    if make_model:
        folder = os.path.join(work, "model")
        subprocess.run([make_model, folder, "4", "40", "8", "2048", "1024", "16", "2048", "30"], check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        shards = [os.path.join(folder, f"made-0000{i}-of-00002.gguf") for i in (1, 2)]
        compare("make_model", shards, os.path.join(folder, "wsums.txt"), [], ["cpp", "py"])

    every = all(r["head_equals_base"] and r["head_equals_expected"] and r["base_status"] == 0 for r in rows)
    with open(output, "x", encoding="ascii") as file:
        json.dump({"rows": rows, "comparisons": len(rows), "all_byte_identical": every}, file, indent=2)
        file.write("\n")
    print(f"comparisons: {len(rows)}, all byte-identical to base and to expected: {every}")
    return 0 if every else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
