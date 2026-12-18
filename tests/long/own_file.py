# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""An own file must write the proof of its program: python3 tests/long/own_file.py PROGRAM [OWN]"""

import json
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from plan.audit import audit
from plan.long.own import same_proof

program, own = sys.argv[1], sys.argv[-1]
lines = Path(own).read_text().splitlines(True)


def first(op, word):
    return next(i for i, text in enumerate(lines) if text.startswith(f'{{"op":"{op}","who":"p"') and word in text)


def changed(i, **fields):
    return [*lines[:i], json.dumps(json.loads(lines[i]) | fields, separators=(",", ":")) + "\n", *lines[i + 1 :]]


stream, laid = first("random", "proof"), first("copy", '"random.')
others = {
    "another label": changed(stream, label=1),
    "another key": changed(stream, key="weights"),
    "no stream": lines[:stream] + lines[stream + 1 :],
    "masks not laid": lines[:laid] + lines[laid + 1 :],
    "fewer masks laid": changed(laid, dims=[1] * len(json.loads(lines[laid])["dims"])),
}
assert same_proof(program, own)
for name, text in others.items():
    with tempfile.NamedTemporaryFile("w") as file:
        file.writelines(text), file.flush()
        assert not same_proof(program, file.name), name
cleared = [i for i, text in enumerate(lines) if text.startswith('{"op":"copy"') and '"in":{"b":"zeros.' in text]
for i in cleared[0], cleared[-1]:  # The index's rows would show the signs.
    with tempfile.NamedTemporaryFile("w") as file:
        file.writelines(lines[:i] + lines[i + 1 :]), file.flush()
        assert "shows the signs" in (said := audit(file.name)) or "a bare sum-check reads more" in said
print("ok")
