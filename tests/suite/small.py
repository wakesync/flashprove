# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""klv.py on a small key in bf16 at full security, which klv itself keeps: python3 tests/suite/small.py DIR [PART ...]

It plans in a copy of the planner with smaller codes and without its limits on sizes, which klv checks like any other, and takes the proofs in small/, on made-up weights, or new ones in DIR/small (small_prove.sh). The part plan ends ahead of that.
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE, top = Path(__file__).resolve().parent, Path(sys.argv[1]).resolve()
sys.path.insert(0, str(ROOT := HERE.parent.parent))
import own
from record import digest

SMALLER = {
    "equation": {"byte_price=5_000_000": "byte_price=2000", "running: int = 2**27  # The same for the public": "running: int = 7864320  #", "index_rate_bits: int = 4": "index_rate_bits: int = 1"},
    "once": {"return ceil_div(max(most": "return 3 if most == 2047 else ceil_div(max(most"},  # Lean's tokens have three limbs.
}
PLAN = """import json, sys; sys.path[:0] = ".", "tests"; import kit, record, row; from statement import limits
limits.meet = limits.check = lambda *x: None; kit.common.ROOM = 3e9; given, out, lean = *map(kit.Path, sys.argv[1:]), kit.Path(row.KL)
model = record.read_model(given); kit.settle(lean); model = kit.laid(model, out) | {"moves": True}
kit.plan(model, out, kit.partial(row.planner, model, more=json.load(open(given / "sizes")), toy=False)); kit.apart(out, lean)"""
os.environ.get("KL") or sys.exit(print("not run without KL") or 3)
tree, plan, kit = (own.begun(top) / x for x in ("tree", "plan", "kit"))
if not kit.exists():
    for x in "*.py", "plan/**/*.*", "functions/**/*.*", "statement/*.*", "run/**/*.*", "tests/*.py":
        for path in (y for y in ROOT.glob(x) if y.suffix in (".py", ".h", ".json", ".sums", ".txt") and not y.is_symlink()):
            (copy := tree / path.relative_to(ROOT)).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(path, copy)
    [(tree / x).symlink_to(ROOT / x) for x in ("client", "verifier", "third_party", "examples", "spec", "proved")]
    for name, changes in SMALLER.items():
        for old, new in changes.items():
            assert (text := (path := tree / f"plan/{name}.py").read_text()).count(old) == 1
            path.write_text(text.replace(old, new))
    subprocess.run([sys.executable, "-c", PLAN, HERE / "small", plan], cwd=tree, check=True)
    kit.mkdir()
    for path in (y for x in ("thin", "thin.late", "bound") for y in (*plan.glob(f"*.jsonl.{x}"), *plan.glob(f"0/*.jsonl.{x}"))):
        shutil.copy(path, kit / path.name.replace(".jsonl", ""))
    shutil.copy(plan / "proof.jsonl.spec", kit / "spec")
"plan" in sys.argv[2:] and sys.exit()
given = next(filter(Path.exists, (top / "small", HERE / "small")))
(given / "fits").read_text() == digest(*sorted(kit.glob("*.thin")), *sorted(kit.glob("*.bound"))) + "\n" or sys.exit(print("not run without new proofs in small/") or 3)
shutil.copytree(given / "seals", kit, dirs_exist_ok=True)
os.execv(sys.executable, [sys.executable, HERE / "klv.py", top / f"work.{os.getpid()}", kit, given / "ids", given, plan, *sys.argv[2:]])
