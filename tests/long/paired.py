# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Short and long requests in bf16 have the same two commitments, on a toy with idle heads.

python3 tests/long/paired.py DIR [PROVER [its options]]
"""

import json
import re
import shutil
import sys
from pathlib import Path

sys.path += map(str, Path(__file__).resolve().parents[:3][::-1])
import exact
import numpy as np
from far_tokens import SMALL, write
from functions.exact import rules
from functions.exact.format import turns_of
from functions.far import tokens
from functions.far.once import Once
from functions.far.rules import TOY, Far
from plan.first_visit import VERIFIER, run
from run.examples import common

top, ids, both = Path(sys.argv[1]), set(), {"layers": 1, "everywhere": True, "sources": 3}
for name, kind in ("far", Far), ("exact", tokens.Paired):
    folder, exact.rng, model = top / name, np.random.default_rng(1), {"model": {"heads": 2, "sources": 2}}
    if name == "far":
        long = config = write(folder, SMALL | TOY | both | model, "usual")
    else:
        config = rules.TOY | tokens.TOY | both | model | {"long": True, "slots": 1, "safeguard": SMALL["safeguard"]}
        exact.write_weights(config, folder, exact.KINDS["usual"])
        asked = [*map(json.loads, open(folder / "requests"))]  # The last row is shut.
        (folder / "requests").write_text("".join(json.dumps(x | {"reply": x["reply"][:-1]}) + "\n" for x in asked))
        shutil.copytree(top / "far/safeguard", folder / "safeguard", dirs_exist_ok=True)
    kind(config, fixes=common("bf16")["fixes"], narrow=3).run().finish(folder / "program", setup=folder / "setup")
    assert ('"shut":' in next(open(folder / "program"))) == (name == "exact" and config["positions"] == turns_of(config))
    Once(long, fixes=common("bf16")["fixes"], narrow=3).run().finish(folder / "once")
    prover = sys.argv[2:] or ["cpu/prove", "--model", f"functions/{name}/model.py"]
    run(sys.executable, "tests/prove.py", folder, out := top / f"{name}.out", *prover)
    for program, proof in ("once", "weights"), ("program", "batch"):
        told = run(VERIFIER, folder / program, out / f"{proof}.proof", "--toy", "--keep", out / "keep")
        assert told.splitlines()[-1].startswith("YES"), told
        ids.update(re.findall(r"^(?:weights|safeguard) \w+", told, re.M))
assert len(ids) == 2, ids
print("ok")
