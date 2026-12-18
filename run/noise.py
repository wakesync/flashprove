# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A logits processor for stock vLLM 0.32 that samples with run/noise.cu.

A drawn request has temperature 0 and extra_args {"seed": 64 hex digits, "temperature": 1 to 320}. One without them is greedy, and unmasked.
WRITER_BUILD names the folder of noise.so and noise.npy, and WRITER_CHAT the chat.json.
"""

import ctypes
import json
import os
from pathlib import Path
from types import SimpleNamespace

import numpy as np
from vllm.v1.worker.gpu.sample.logits_processor import LogitsProcessor

from functions.ends.model import choice


def seat(request):
    return np.frombuffer(bytes.fromhex(request["seed"]) + int(request["temperature"]).to_bytes(8, "little"), "<i8")


class Noise(LogitsProcessor):
    def __init__(self, vllm_config, req_states):
        import torch

        build, chat, device = (
            Path(os.environ["WRITER_BUILD"]),
            json.loads(Path(os.environ["WRITER_CHAT"]).read_text()),
            req_states.device,
        )
        self.torch, self.changed, self.moved, self.width = torch, False, chat["moved"] or [0, 0], chat["rows"]
        self.host, self.words = np.zeros((req_states.max_num_reqs, 5), np.int64), np.load(build / "noise.npy")
        self.shut, self.room = (
            np.isin(np.arange(self.width), chat["masked"]),
            -self.width % 16,
        )  # The kernel takes 16 tokens at a time.
        self.seats, self.table, self.masked = (
            torch.from_numpy(x).to(device)
            for x in (
                self.host,
                self.words.view(np.int32),
                np.packbits(np.pad(self.shut, (0, self.room), constant_values=True), bitorder="little").view(np.int16),
            )
        )
        self.pick = ctypes.CDLL(str(build / "noise.so")).pick
        self.pick.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int64,
            *[ctypes.c_int] * 2,
            *[ctypes.c_void_p] * 5,
            ctypes.c_int,
            ctypes.c_int,
            *[ctypes.c_void_p] * 2,
        ]
        self.trial(device)

    def choice(self, logits, request, t):
        """The same in Python. Logits and result are in the model's numbers."""
        order = np.arange(self.width)
        order[self.moved] = self.moved[::-1]
        return order[
            choice(
                np.where(self.shut, -np.inf, logits[order].astype(np.float64)), request, t, self.words.astype(np.int64)
            )
        ]

    def trial(self, device):
        """Made-up rows: plain, led by a moved token, and led by masked ones."""
        logits, request = np.random.default_rng(0).standard_normal((4, self.width), np.float32), {
            "seed": "5a" * 32,
            "temperature": 256,
        }
        logits[[1, 2], self.moved] += 11
        logits[3, self.shut] += 50
        self.add_request(0, SimpleNamespace(extra_args=request))
        self.apply_staged_writes()
        rows = SimpleNamespace(
            idx_mapping_np=np.zeros(4, np.int32),
            expanded_idx_mapping=self.torch.zeros(4, dtype=self.torch.int32, device=device),
            pos=self.torch.arange(4, device=device) * 300,
        )
        got = self.apply(self.torch.from_numpy(logits).to(device), rows).argmax(1).tolist()
        if got != [self.choice(x, request, 300 * i) for i, x in enumerate(logits)]:
            raise RuntimeError("the noise on the card differs from the definition's")
        self.add_request(0, SimpleNamespace(extra_args=None))
        self.apply_staged_writes()

    @classmethod
    def validate_params(cls, params):
        if params.extra_args and (
            params.temperature or len(seat(params.extra_args)) != 5 or not 0 < params.extra_args["temperature"] <= 320
        ):
            raise ValueError(
                "wanted: temperature 0, and extra_args with a seed of 64 hex digits and a temperature of 1 to 320"
            )

    def add_request(self, req_idx, params):
        self.host[req_idx] = seat(params.extra_args) if params.extra_args else 0
        self.changed = True
        return bool(params.extra_args)

    def apply_staged_writes(self):
        if self.changed:
            self.seats.copy_(self.torch.from_numpy(self.host).pin_memory(), non_blocking=True)
            self.changed = False

    def apply(self, logits, ctx):
        torch, rows = self.torch, len(logits)
        if not rows or not self.host[ctx.idx_mapping_np, 4].any():
            return logits
        seats, positions = ctx.expanded_idx_mapping.to(torch.int32).contiguous(), ctx.pos.to(torch.int64).contiguous()
        assert (
            logits.dtype == torch.float32
            and logits.stride(1) == 1
            and logits.shape[1] == self.width
            and len(seats) == len(positions) == rows
        )
        best = torch.empty(rows, dtype=torch.int64, device=logits.device)
        laid = torch.nn.functional.pad(logits, (0, self.room)) if self.room else logits
        error = self.pick(
            laid.data_ptr(),
            laid.stride(0),
            rows,
            self.width + self.room,
            seats.data_ptr(),
            positions.data_ptr(),
            self.seats.data_ptr(),
            self.table.data_ptr(),
            self.masked.data_ptr(),
            *self.moved,
            best.data_ptr(),
            torch.cuda.current_stream().cuda_stream,
        )
        assert not error, f"the noise kernel gave {error}"
        return logits.copy_(laid[:, : self.width]) if self.room else logits
