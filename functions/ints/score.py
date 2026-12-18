# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""How far a model in a wide frame is from its own float32, with bf16 beside it.

    python3 -m functions.ints.score MODEL FRAME FOLDER TOKENS [the prover's options, such as --gpus 1]

FOLDER is widen.py's, and the prover's own calls run on it. TOKENS is as for families.py, but has other texts, a multiple of eight.
"""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
import own
import torch
from transformers import AutoModelForCausalLM

from functions.ints import frame
from functions.ints.convert import DEVICE
from functions.ints.families import logit_scale, running
from functions.ints.wide import FramedWide
from functions.ints.widen import CARDS
from plan.check import read


def two_digits(data, width, copies=1):
    low, high = torch.from_numpy(data).to(DEVICE).view(copies, 2, -1, width).unbind(1)
    return low + 256.0 * high


def head_inputs(public, folder, tokens, options):
    slots, width = len(tokens) // CARDS, public["shape"]["width"]
    requests = [
        {"seed": "00" * 32, "temperature": 0, "prompt": [public["words"]["start"], *x[1:]], "reply": [0]}
        for x in tokens
    ]
    with TemporaryDirectory(dir=Path(folder).absolute().parent) as out:
        FramedWide(public, CARDS, slots, 1024, plan=False).F.program.write(program := Path(out, "program"))
        last = {line.get("name"): (i, line) for i, line in enumerate(map(json.loads, open(program)), 1)}
        (number, line), (end, _) = last["ints_head_input"], last["await"]
        program.write_text("".join(open(program).readlines()[:end]))  # The logits would take much memory.
        Path(out, "requests").write_text("".join(json.dumps(x) + "\n" for x in requests))
        subprocess.run(
            [
                "build/prove",
                program,
                f"{out}/dump",
                "--weights",
                folder,
                "--requests",
                f"{out}/requests",
                "--dump",
                str(number),
                *options,
            ],
            check=True,
        )
        x = two_digits(
            np.fromfile(f"{out}/dump.{number}.{line['bufs']['out'].replace('/', '_')}", np.int8), width, CARDS
        )
    return x.view(CARDS, slots, -1, width).transpose(0, 1).flatten(0, 1)[:, : len(tokens[0])]


def main(checkpoint, name, folder, texts, *options):
    public, tokens, figures = frame.listed(name), json.loads(Path(texts).read_text()), []
    inputs, model = head_inputs(public, folder, tokens, options), AutoModelForCausalLM.from_pretrained(
        checkpoint, dtype="auto", use_safetensors=True, trust_remote_code=False, local_files_only=True
    )
    padding = json.loads(Path(folder, "private.json").read_text())["config"]["padding"]
    head = (
        two_digits(read(folder, "head/lines", padding), inputs.shape[-1])[0, : model.config.vocab_size]
        / 2 ** public["unit"]
    )
    with running(model, torch.bfloat16):
        rough = model.model(torch.tensor(tokens), use_cache=False)[0].float()
    with running(model):
        for true, a, b in zip(model.model(torch.tensor(tokens), use_cache=False)[0], rough, inputs):
            logs = (
                torch.cat([logit_scale(model.config) * model.lm_head(torch.stack([true, a])), (b @ head.T)[None]])[
                    :, 1:
                ]
                .double()
                .log_softmax(2)
            )
            figures.append(
                torch.stack(
                    [(logs[1:].exp() - logs[0].exp()).abs().amax(2), (logs[0].exp() * (logs[0] - logs[1:])).sum(2)], 1
                )
            )
    for kind, (gap, divergence) in zip(("bf16", "function"), torch.cat(figures, 2)):
        print(
            f"{kind}: the largest gap of a token has the 99.5th percentile {gap.quantile(0.995):.4f}; KL {divergence.mean():.2e}; {len(gap)} tokens"
        )


if __name__ == "__main__":
    main(*sys.argv[1:])
