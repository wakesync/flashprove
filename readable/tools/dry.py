# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""dry.py < objects > objects, called by build.sh: compiles the text again with four functions made empty, for the search of cuts (Runs/Run/Walk.lean). Untrusted."""
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

PAIR = r"\1{lean_object* r=lean_alloc_ctor(0,2,0); lean_ctor_set(r,0,lean_box(0)); lean_ctor_set(r,1,%s); return r;}"
EMPTY = {"Arr_body": (1, PAIR % "lean_box(0)"), "rising": (1, r"\1return 1;"), "pushFrom": (2, PAIR % r"\3"), "takeTermsOf": (2, PAIR % r"\3")}


def dried(line):
    source = Path(line.strip('"').removesuffix(".o.export"))
    if "/ir/Protocol/" not in line:
        return line
    text = new = source.read_text()
    for name, (n, body) in EMPTY.items():
        new = re.sub(rf"(_Readable_{name}\({', '.join(n * [r'lean_object[*] (\w+)'])}\)\{{)", body, new)
    if new == text:
        return line
    target = Path("out/read", f"{source.parent.name}.{source.name}")
    target.write_text(new)
    subprocess.run(["leanc", "-c", "-O1", "-fPIC", "-DNDEBUG", "-DLEAN_EXPORTING", "-o", f"{target}.o", target], check=True)
    return f'"{target}.o"'


print(*ThreadPoolExecutor(os.cpu_count()).map(dried, sys.stdin.read().split("\n")), sep="\n")
