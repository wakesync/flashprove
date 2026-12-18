# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A made-up checkpoint and a table of two rooms, for run/tests/rooms.sh: rooms.py OUT [ten|whole|far|far-refusing]
With whole a request lies on both cards. On the CPU one such room takes 20 GB, and both over 30.
With far-refusing the first program refuses every text with a "~", so that the total program proves it. Only the GPU prover refuses: on the CPU such a text fails.
"""

import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path[:1] = str(ROOT), str(ROOT / "tests"), str(ROOT / "tests/long")
import numpy as np
import row

if "whole" in sys.argv:
    import long_row
from functions.ends import spelled
from run import rooms, text, toy

out, (record, more, _) = Path(sys.argv[1]).resolve(), row.TOYS[kind := "whole" if "whole" in sys.argv else "ten"]
(weights := out / "maverick/converted").mkdir(parents=True)
far = bool({"far", "far-refusing"} & {*sys.argv})
no = 0  # A zero head answers the first token (spec/ENDS.md, section 6).
words = toy.tokenizer(1248, {"<|begin|>": 5, "<|end|>": 7, "<|system|>": 12, "<|user|>": 13, "<|assistant|>": 14}, no)
if far:
    made = (
        ["tests/long/far_mate.py", weights, f"token={words.token_to_id('~')}"]
        if "far-refusing" in sys.argv
        else ["tests/long/far.py", weights, "everywhere=true", 'model={"vocabulary": 1248, "width": 64, "heads": 2}']
    )
    subprocess.run(
        [sys.executable, *made[:2], "layers=1", 'model={"vocabulary": 1248}', *made[2:]],
        cwd=ROOT,
        check=True,
        stdout=subprocess.DEVNULL,
    )
    head = json.loads((weights / "private.json").read_text())["config"]["padding"]["head/lines"]
    with open(weights / head["file"], "r+b") as file:
        file.seek(head["at"])
        file.write(bytes(head["own"][0] * head["own"][1]))
else:
    row.toy_weights(kind, weights)
    (head := weights / "head/lines").write_bytes(bytes(head.stat().st_size))
    lines = np.memmap(weights / "embedding/lines", np.int8).reshape(3, 1280, -1)
    lines[:, 7] = lines[:, 8]  # as in run/toy.py
told = json.loads((weights / "checkpoint/config.json").read_text()) if far else {}
words.save(str(out / "maverick/tokenizer.json"))
(out / "maverick/chat_template.jinja").write_text(toy.TEMPLATE)
(out / "maverick/config.json").write_text(
    json.dumps(told := told | {"model_type": "llama4", "vocab_size": 1248, "eos_token_id": 7, "toy": True})
)
(out / "guard").mkdir(mode=0o700)
(out / "guard/question").write_text("Code? Yes or No.")
settings = {
    "proof": more,
    "ranges": {key: x for key, x in more.items() if kind == "ten" or key not in long_row.rooms(0)},
}
table = {
    name: {"record": record | sizes | {"safeguard": toy.SAFEGUARD | {"clear": no}}, "set": settings, "toy": True}
    for name, sizes in (("1k", {}), ("2k", {"positions": 1024}))
}
if "spelled" in sys.argv:  # a public expression beside a secret one
    text.make(out / "maverick", out / "text", 5, no)
    (weights / (name := spelled.digest(file := (out / "text/bytes").read_bytes()))).write_bytes(file)
    for own in table.values():
        own["record"] |= {
            "safeguard": own["record"]["safeguard"]
            | dict(expressions=["xx$", None], joined=[True, True], token_bytes=name)
        }
if kind == "ten":
    table["1k"]["record"] |= {"positions": 128, "packed": True, "turns": 256}
    table["2k"]["record"] |= {"slots": 1, "positions": 256, "turns": 256}
if far:
    shipped = {
        key: x
        for key, x in rooms.offered()["bf16-16K"]["record"].items()
        if key in ("thin", "fixes")
    }  # the form that ships
    table = {
        name: {
            "record": {
                "function": "far",
                "length": length,
                "for_tests": True,
                "safeguard": toy.SAFEGUARD | {"question": 22, "clear": no},
            }
            | shipped,
            "set": dict.fromkeys(("proof", "total", "ranges"), row.PAIRED),
            "words": ["toy_layers=1"],
            "toy": True,
        }
        | ({"tape": None} if shipped.get("thin") else {})
        for name, length in (("1k", 128), ("2k", 256))
    }
(out / "rooms.json").write_text(json.dumps(table))
if far:  # short rooms on the same weights, for a site beside
    shutil.copytree(out / "maverick", out / "short", ignore=lambda *_: ["converted"])
    (out / "short/model.safetensors").symlink_to(weights / "checkpoint/model.safetensors")
    (out / "short/config.json").write_text(json.dumps(told | {"model_type": "llama4_text"}))
    own = {key: x for key, x in table["1k"]["record"].items() if key in ("safeguard", "fixes")}
    own |= {"function": "exact", "long": True, "slots": 1, "positions": 64}
    (out / "short.json").write_text(json.dumps({"s1": table["1k"] | {"record": own}}))
if kind == "whole" and not far:  # rooms on one card, for a site beside
    own = {key: x for key, x in table["1k"]["record"].items() if key != "spread"}
    short = {
        name: {"record": own | sizes, "set": dict.fromkeys(settings, row.SMALL), "toy": True}
        for name, sizes in (("s1", {"slots": 2, "positions": 128}), ("s2", {"positions": 256}))
    }
    (out / "short.json").write_text(json.dumps(short))
