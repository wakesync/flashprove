# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Each option that a caller passes to a prover, the writer or a verifier stands in that program's usage: python3 tests/options.py"""

import ast
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
words = lambda text: {*re.findall(r"(?<![\w-])--[a-z][a-z-]*", text)}
read = lambda name: (ROOT / name).read_text()

usage = re.search(r"USAGE\[\] =(.*?)\n;", read("prover/main.cpp"), re.S) or re.search(r"USAGE\[\] =(.*?)\";", read("prover/main.cpp"), re.S)
PROVE = words(usage[1])
WRITE = PROVE | words(re.search(r"build/write STEP.*", read("writer/README.md"))[0])
PLAIN = words(read("cpu/TRACE.md").partition("\n## ")[0] + read("cpu/main.cpp") + read("cpu/calls.cpp"))
CHECK = words(read("verifier/src/main.rs"))
SAID = {"exit", "print", "error", "add_argument", "usage", "halt", "No", "Unfit", "Spent"}

# A caller, the programs that it starts, and its words for others: scripts of this tree, nvidia-smi and its own options.
CALLERS = {
    "faults.py": (PROVE, "--format --id --query-gpu --query-remapped-rows"),
    "serve.py": (PROVE | CHECK, ""),
    "plan/blind.py": (CHECK, "--class"),
    "plan/taped.py": (CHECK, ""),
    "plan/first_visit.py": (PROVE | CHECK, ""),
    "run/exact.py": (WRITE, ""),
    "run/band.py": (PROVE | PLAIN | CHECK, ""),
    "run/member.py": (PROVE | PLAIN | CHECK, ""),
    "run/service.py": (PROVE, "--drops --most --seats"),
    "run/keeps.py": (PROVE, "--no-cache"),
    "run/long/fit.py": (PROVE, "--format --query-gpu"),
    "run/long/setup.py": (PROVE, "--beside --first --format --linked --no-rest --out --query-gpu --slow"),
    "run/reply.py": (WRITE | PLAIN, "--drops"),
    "run/rooms.py": (PROVE, "--set"),
    "run/setup.py": (PROVE | PLAIN | CHECK, "--lean --once --out --own --plan --seals --slow --wait"),
    "run/shift.py": (PROVE | CHECK, ""),
}


def passed(tree):
    """The words in strings, without those of texts for people and of the caller's own parser."""
    own = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant):
            node.value.value = ""
        if isinstance(node, ast.For) and "add_argument" in ast.dump(node):
            own |= words(ast.unparse(node.iter))
        if isinstance(node, ast.Call) and ast.unparse(node.func).rpartition(".")[2] in SAID:
            own |= words(ast.unparse(node)) if "add_argument" in ast.unparse(node.func) else set()
            node.args = []
    return {x for node in ast.walk(tree) if isinstance(node, ast.Constant) for x in words(str(node.value))} - own


for name, (known, others) in CALLERS.items():
    if (ROOT / name).exists():
        assert not (odd := passed(ast.parse(read(name))) - known - words(others)), (name, odd)

assert words(read("prover/thin.cpp")) - {"--check"} <= CHECK and words(re.sub(r'(\[|count\()"--\w+', "", read("cpu/tape.cpp"))) <= CHECK

if (ROOT / "run/long/fit.py").exists():  # It names the words of a fit without dashes.
    taken = {*re.findall(r'"([a-z-]+)"', "".join(re.findall(r"(?:SHAPING|ALSO)\{(.*?)\}", read("prover/long/needs.cpp"), re.S)))}
    assert not (odd := {f"--{x}" for x in taken} - PROVE), odd
    for node in ast.walk(ast.parse(read("run/long/fit.py"))):
        if isinstance(node, ast.Dict) and all(isinstance(x, ast.Constant | ast.JoinedStr) or "str(" in ast.unparse(x) for x in node.values):
            keys = {x.value for x in node.keys if isinstance(x, ast.Constant)}
            assert keys <= taken or all(x.isupper() for x in keys), keys - taken
print("ok")
