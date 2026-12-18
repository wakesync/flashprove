# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Made-up checkpoints of several shapes go into int_hybrid, keep the class's bounds, and are near float32.

python3 tests/hybrid_shapes.py DIR [NAME ...]    the name toy proves a small one in tests/menu.py's class
"""

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import own  # ahead of torch
import torch
from functions.menu import classes, member, score
from functions.menu.look import Misfit, check_kind, look
from functions.super.released import shape
from functions.super.rules import SUPER, own as told
from run import made_up
from run.convert import summed, unusual
from statement import source

TEXT = """model m {{ vocab = {} d_model = {} context = 1024 norm = RMSNorm(eps = {})
  m = Mamba2(heads = {}, head_dim = 64, state = 128, conv = 4, groups = {})
  a = Attention(heads = {}, kv_heads = {}, head_dim = 128, pos = none)
  e = MoE(experts = {}, top_k = {}, router = sigmoid, selection_bias, normalize = chosen, gain = {}, latent = {},
          expert = MLP(hidden = {}, act = relu2), shared = MLP(hidden = {}, act = relu2))
  layers = {} }}"""
SHAPES = {
    "odd": (4000, 1536, "1e-5", 24, 3, 12, 3, 24, 3, 2.5, 1024, 768, 1280, "[m, e, m, a, e]"),
    "narrow": (1000, 512, "1e-6", 8, 2, 3, 1, 8, 1, 1, 384, 200, 300, "[a, e, m, e, a]"),
    "neurons": (1024, 1024, "1e-5", 16, 1, 4, 1, 8, 2, 1, 1024, 4096, 256, "[m, e, m, e]", "kinds=NFME", "logit=15"),
    "plain": (1024, 2560, "1e-5", 16, 8, 8, 2, 8, 2, 1, 1024, 256, 256, "[m, a, a]"),
    "loud": (1024, 1024, "1e-5", 8, 2, 4, 1, 8, 8, 1, 1024, 256, 256, "[e, m, a, m, e]"),  # as below
    "faint": (1024, 1024, "1e-5", 8, 2, 4, 1, 24, 24, 1, 1024, 256, 256, "[m, e, a, e]", "logit=16"),
    "growing": (1024, 1024, "1e-5", 8, 2, 4, 1, 8, 8, 1, 1024, 256, 256, "[m, e, a, e, m, a]"),  # All experts are chosen, as one other choice would outweigh the rest.
    "wide": (1024, 8192, "2e-4", 2, 1, 128, 8, 8, 8, 5, 1024, 256, 8192, "[e, m, a]"),
    "toy": (1024, 768, "2e-5", 6, 3, 3, 1, 6, 2, 2, 96, 300, 200, "[m, a, e, m, e]", "latent=128"),
}
DRAWN = {"loud": dict(STREAM=3), "faint": dict(STREAM=0.01, LOGITS=1), "growing": dict(STREAM=1)}
size = made_up.Drawn.size
c = classes.listed("round") | {"safeguard": None, "ends": dict(vocabulary=4096, lines=4096, start=4095)}
del c["pattern"]


def misfits(drawn, converted):
    words = json.loads(kept := (path := drawn / "config.json").read_text())
    for more in dict(hybrid_override_pattern="*E", num_hidden_layers=2), dict(n_routed_experts=4), dict(moe_intermediate_size=512):
        path.write_text(json.dumps(words | more))
        try:
            sys.exit(check_kind("super", drawn) or f"{more} was taken")
        except Misfit as why:
            assert "disagree" in str(why), why
    path.write_text(kept)
    before, kept = summed(converted), (path := converted / "sizes.json").read_text()
    path.write_text(json.dumps(json.loads(kept) | {"chosen": 3}))
    assert summed(converted) != before
    path.write_text(json.dumps(shape(source.words((ROOT / "examples/nemotron.model").read_text())) | {"ends": SUPER["ends"]}))
    assert not unusual(converted)
    path.write_text(kept)


def proved(converted, folder):
    import menu

    menu.ROOMS["width"], menu.SUPERS["toy"] = 768, told(converted)
    menu.quick.convert.convert = lambda _, out: shutil.copytree(converted, out)
    menu.main("rooms", "toy", json.dumps({"folder": str(folder), "layers": 3}))


if __name__ == "__main__":
    for name in sys.argv[2:] or SHAPES:
        drawn, converted, filled = (Path(sys.argv[1], name, x).resolve() for x in ("drawn", "converted", "filled"))
        unused = "|".join({*"mae"} - {*SHAPES[name][13]}) or "none"
        vars(made_up).update(dict(STREAM=0.1, LOGITS=2) | DRAWN.get(name, {}))
        made_up.Drawn.size = lambda own, key, shape: size(own, key, shape) / (50 if name == "growing" and "embed" in key else 1)
        made_up.write(re.sub(rf"\n  ({unused}) = .*(\n   .*)?", "", TEXT.format(*SHAPES[name])), drawn)
        assert name in ("toy", "wide") or look(c, drawn)[0] == "super"
        subprocess.run([sys.executable, ROOT / "run/convert.py", "super", drawn, converted, *SHAPES[name][14:]], check=True)
        name == "narrow" and misfits(drawn, converted)
        if name == "toy":
            proved(converted, filled)
            continue
        if name == "wide":  # It is over the class's budgets, so only the bounds on values are tried.
            del c["require"]
            member.Held(c, member.fill(c, "super", converted, filled), filled)
        else:
            member.join(c, converted, filled)
        torch.manual_seed(0)
        rows = {"random": [[5, *x] for x in torch.randint(15, 1000, (2, 60)).tolist()]}
        print(name, score.told(figures := score.score(c | {"positions": 64, "cards": 2}, drawn, filled, rows)))
        assert not score.misses(figures)
    print("ok")
