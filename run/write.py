# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The writer: stock vLLM 0.32.0 with the noise of spec/ENDS.md.

    python3 run/write.py lay CHECKPOINT SITE/private/served [--weights DIR] [--venv DIR]
    python3 run/write.py serve SITE [--seats N] [--sleeps] [--most N] [--drops]

lay needs no card. It installs vLLM (by uv, from run/writer.txt), lays the weights as vLLM reads them and compiles kernels. The options link such folders.
A second call goes on where the first stopped. The folder can be linked, but not moved.
serve reads JSON lines: {"prompt", "seed", "temperature", "limit"} for a request, in the proof's numbers, "sleep", "wake" or "end".
It prints {"seed", "reply", "stops"} for each reply, with "ended": "closed" if that was cut ahead of a control token, and {"did"} behind its start, a sleep or a wake.
At "end" each seat writes on to 1,024 tokens from this start, and it prints {"seed", "begun"} for the replies that are left. A request with "begun" goes on from there.
Asleep, weights and replies under way wait in host memory. --sleeps makes room for that.
--seats is the number of replies written at once, and --most the tokens of the longest request, if the site's largest length key isn't served.
With --drops its own files leave the file cache behind its start, for a prover that needs that memory.
"""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from itertools import chain, count
from pathlib import Path
from queue import SimpleQueue
from threading import Thread

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from own import (
    STATE,
    begun,
    sheltered,
    shut_out,
    taken,
)  # ahead of vLLM, in its workers too, so that their scratch folders are known

STEP, TILES, TILES_SUM, CACHE_BYTES = (
    2048,
    "E=128,N=1024,device_name=NVIDIA_H200,dtype=fp8_w8a8.json",
    "977cb7b90921940d",
    18265276416,
)
LONG = 8192, dict(
    max_num_seqs=8,
    gpu_memory_utilization=0.89,
    max_num_batched_tokens=16384,
    kv_cache_memory_bytes=12 << 30,
    override_generation_config={"attn_temperature_tuning": True},
)  # from so many tokens on
NVCC = (
    "nvcc -gencode arch=compute_90a,code=sm_90a -std=c++20 -O2 --expt-relaxed-constexpr -diag-suppress 20012 -shared -Xcompiler"
    " -fPIC,-fno-ipa-modref,-fno-unswitch-loops"
)
KERNELS = "from flashinfer.jit import comm\nfor make in comm.gen_trtllm_mnnvl_comm_module, comm.gen_trtllm_comm_module: make().build(need_lock=True)"


def environment(own):
    """All listeners are on loopback, nothing is fetched, and no worker gets a signal."""
    cache, dropped = own / "cache", (
        "VLLM_",
        "OTEL_",
        "RAY_ADDRESS",
        "NCCL_COMM_ID",
        "NCCL_RAS_ADDR",
        "NCCL_SOCKET_FAMILY",
        "PYTHONBREAKPOINT",
        "PYTHON_CPU_COUNT",
        "CUDA_ENABLE_",
        "CUDA_COREDUMP",
        "CUDA_INJECTION",
    )
    return {key: x for key, x in os.environ.items() if not key.startswith(dropped)} | {
        key: str(x)
        for key, x in dict(
            PATH=f"{own}/venv/bin:{os.environ['PATH']}",
            PYTHONPATH=ROOT,
            PYTHONDONTWRITEBYTECODE=1,
            WRITER_BUILD=cache,
            VLLM_CACHE_ROOT=cache / "vllm",
            VLLM_CONFIG_ROOT=cache / "config",
            TRITON_CACHE_DIR=cache / "triton",
            TORCHINDUCTOR_CACHE_DIR=cache / "inductor",
            HOME=cache,
            FLASHINFER_WORKSPACE_BASE=cache,
            XDG_CACHE_HOME=cache / "xdg",
            CUDA_CACHE_PATH=cache / "cuda",
            VLLM_TUNED_CONFIG_FOLDER=cache / "tiles",
            HF_HUB_OFFLINE=1,
            FLASHINFER_NO_DOWNLOAD=1,
            HF_HUB_DISABLE_TELEMETRY=1,
            DO_NOT_TRACK=1,
            VLLM_NO_USAGE_STATS=1,
            VLLM_PLUGINS="",
            VLLM_HOST_IP="127.0.0.1",
            VLLM_LOOPBACK_IP="127.0.0.1",
            MASTER_ADDR="127.0.0.1",
            GLOO_SOCKET_IFNAME="lo",
            NCCL_SOCKET_IFNAME="lo",
            TP_SOCKET_IFNAME="lo",
            NCCL_NVLS_ENABLE=0,
            NCCL_BUFFSIZE=1048576,
            NCCL_MAX_NCHANNELS=16,
            NCCL_MAX_P2P_NCHANNELS=8,  # They leave the prover more memory.
            VLLM_USE_V2_MODEL_RUNNER=1,
            VLLM_USE_FLASHINFER_SAMPLER=0,
            VLLM_ENABLE_V1_MULTIPROCESSING=0,
            VLLM_WORKER_MULTIPROC_METHOD="spawn",
            VLLM_EXECUTE_MODEL_TIMEOUT_SECONDS=86400,
            VLLM_WORKER_SHUTDOWN_TIMEOUT_SECONDS=600,
        ).items()
    }


def noise(cache):
    """A linked folder may come from an older tree."""
    import numpy as np
    from functions.ends import gumbel

    np.save(cache / "noise.npy", np.array(gumbel.table(), np.uint32))
    if not (built := cache / "noise.cu").exists() or built.read_bytes() != (ROOT / "run/noise.cu").read_bytes():
        subprocess.run([*NVCC.split(), "-o", cache / "noise.so", ROOT / "run/noise.cu"], check=True, stdout=sys.stderr)
        shutil.copyfile(ROOT / "run/noise.cu", built)


def lay(o):
    begun(o.folder.parent.parent, new=False) if o.folder.parent.name == "private" else begun(o.folder)
    from run import experts
    from functions.ints.known import files_of

    config = json.loads((o.checkpoint / "config.json").read_text())
    own, llama4 = (
        o.folder.resolve(),
        config["model_type"].startswith("llama4") and config.get("text_config", config)["num_local_experts"] == 128,
    )
    (own / "cache").mkdir(mode=0o700, parents=True, exist_ok=True)
    for name in "weights", "venv":
        if getattr(o, name) and not (own / name).exists():
            (own / name).symlink_to(getattr(o, name))
    if not (own / "venv/bin/vllm").exists():
        os.environ["UV_PYTHON_INSTALL_DIR"] = str(own / "python")
        subprocess.run(
            ["uv", "venv", "-q", "--allow-existing", "--managed-python", "--python", "3.12", own / "venv"],
            check=True,
            cwd="/",
        )  # No settings from folders above.
        subprocess.run(
            [
                "uv",
                "pip",
                "install",
                "-q",
                "--python",
                own / "venv/bin/python",
                "--compile-bytecode",
                "--no-deps",
                "--require-hashes",
                "--only-binary",
                ":all:",
                "-r",
                ROOT / "run/writer.txt",
            ],
            check=True,
            cwd="/",
        )
    if not (own / "weights/config.json").exists():
        (own / "weights").mkdir(exist_ok=True)
        if llama4:
            experts.lay(o.checkpoint, own / "weights")
        for path in [*files_of(o.checkpoint)] * (not llama4) + [
            o.checkpoint / "config.json"
        ]:  # no code of the checkpoint
            if not (link := own / "weights" / path.name).exists():
                link.symlink_to(path)
    noise(own / "cache")
    subprocess.run(
        ["python", "-Pc", KERNELS],
        env=environment(own) | {"CUDA_VISIBLE_DEVICES": "", "FLASHINFER_CUDA_ARCH_LIST": "9.0a"},
        check=True,
    )


def settings(weights, most, cards, seats=None, sleeps=False):
    config = json.loads((weights / "config.json").read_text())
    inner, over = config.get("text_config", config), {"head_dtype": "float32"}
    for key in "num_attention_heads", "num_key_value_heads", "intermediate_size":
        while cards % 2 == 0 and (n := inner.get(key) or cards) % cards and (key != "num_key_value_heads" or cards % n):
            cards //= 2
    if (inner.get("attention_chunk_size") or 0) >= most:
        over["attention_chunk_size"] = None
    if "ssm_state_size" in inner:
        own = dict(max_num_seqs=64, gpu_memory_utilization=0.85, mamba_ssm_cache_dtype="float16")
        own |= (
            {}
            if "quantization_config" in config
            else dict(quantization="online", quantization_config={"moe": "fp8_per_channel"})
        )
    elif inner.get("num_local_experts") == 128 and config["model_type"].startswith("llama4"):
        own = dict(
            max_num_seqs=1024,
            gpu_memory_utilization=0.91,
            kv_cache_memory_bytes=CACHE_BYTES,
            quantization="experts_int8",
        )
        own |= (
            {"quantization": None} if "quantization_config" in config | inner else {}
        )  # a published FP8 copy, linked by --weights
    else:
        own = dict(max_num_seqs=1024, gpu_memory_utilization=0.85)
    own |= (
        LONG[1] if most >= LONG[0] and config["model_type"].startswith("llama4") else {"max_num_batched_tokens": STEP}
    )  # vLLM scales late queries by itself only past 32,768.
    own["max_num_seqs"] = seats or own["max_num_seqs"]
    if "text_config" in config:
        over, own = {"head_dtype": "float32", "text_config": over}, own | {"language_model_only": True}
    graphs = {*(2**i for i in range(8)), *range(192, 1280, 64), *range(1280, STEP + 1, 128), own["max_num_seqs"]}
    return own | dict(
        model=str(weights),
        tensor_parallel_size=cards,
        max_model_len=most,
        hf_overrides=over,
        moe_backend="triton",
        enable_prefix_caching=False,
        skip_tokenizer_init=True,
        generation_config="vllm",
        max_logprobs=0,
        trust_remote_code=False,
        cudagraph_capture_sizes=sorted(graphs),
        logits_processors=["run.noise:Noise"],
        worker_extension_cls="run.beside.Beside",
        enable_sleep_mode=sleeps,
        sleep_mode_offload_cudagraph=sleeps,
    )


def tiles(folder, int8):
    """vLLM ships no tile sizes for int8 experts of this shape. Its file for FP8 on the H200 goes under this card's name, unedited. FP8 experts take the H100's."""
    import vllm
    from vllm.model_executor.layers.fused_moe.fused_moe import get_config_file_name

    source = (
        Path(vllm.__file__).parent
        / "model_executor/layers/fused_moe/configs"
        / (TILES if int8 else TILES.replace("H200", "H100"))
    )
    assert hashlib.sha256(source.read_bytes()).hexdigest().startswith(TILES_SUM if int8 else "2000f58ad47784d4")
    folder.mkdir(exist_ok=True)
    if not (path := folder / get_config_file_name(128, 1024, "int8_w8a16" if int8 else "fp8_w8a8")).exists():
        shutil.copyfile(source, path)


def uncache(path):
    with open(path, "rb") as file:
        os.posix_fadvise(file.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)


def start(o):
    own = (o.site / "private/served").resolve()
    if os.environ.get("WRITER_BUILD") != str(own / "cache"):
        private = begun(o.site, new=False).resolve() / "private"
        mine = any((x / ".own").is_file() and taken(x) for x in (own, *own.parents))
        if not mine or (own / "config.json").exists():
            sys.exit(f"{own} is a checkpoint, or wasn't begun here, so its programs don't run. run/write.py lay makes the folder, and own.py takes one of yours.")
        noise(sheltered(own) / "cache")
        keys = [
            path.resolve().parent
            for name in (
                "keep*/key",
                "keep/master/key",
                "keep/guard/master/key",
                "group/site.json",
                "counts",
                "taken",
                "apart/*/key",
                "judge/private/site.json",
                "judge/private/keep/master/key",
                "judge/private/keep/guard/master/key",
                "judge/private/group/site.json",
            )
            for path in private.glob(name)
        ]
        sites = {next((x for x in folder.parents[:3] if x.name == "private"), folder) for folder in keys}
        told = (json.loads(path.read_text()) for x in sites for path in x.glob("site.json"))
        marks = (Path(x.get("mark", STATE)).resolve() for x in told)
        logs = (Path(path.read_text()).resolve() for x in {private, *sites} for path in x.glob("logs"))
        named = (Path(os.environ.get(x) or STATE).resolve() for x in ("WRITER_MARK", "WRITER_SHUT"))
        shut_out(
            {private, *sites, *marks, *logs, *named, STATE.resolve()},
            {
                own,
                *((own / name).resolve() for name in ("weights", "venv")),
                (own / "venv/bin/python").resolve().parents[1],
            },
        )
        os.chdir(ROOT)  # Python's workers import from the folder that they start in.
        os.execve(
            sheltered(own / "venv/bin/python"),
            [
                "python",
                "run/write.py",
                "serve",
                o.site,
                *["--seats", str(o.seats)] * bool(o.seats),
                *["--sleeps"] * o.sleeps,
                *[f"--most={o.most}"] * bool(o.most),
                *["--drops"] * o.drops,
            ],
            environment(own) | {"WRITER_CHAT": str(o.site / "text/chat.json")},
        )
    out, files = os.fdopen(os.dup(1), "w", buffering=1), sorted((own / "weights").glob("*.safetensors"))
    os.dup2(2, 1)
    with subprocess.Popen(
        ["nice", "xargs", "-0", "-P", "8", "-n", "1", "cat"], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL
    ) as warm:
        warm.stdin.write(b"\0".join(map(bytes, files)))
        warm.stdin.close()
        from vllm import LLM
        from vllm.platforms import current_platform
        from run.text import Chat

        chat = Chat(o.site / "text")
        chat.most = min(chat.most, o.most or chat.most)
        engine = settings(own / "weights", chat.most, current_platform.device_count(), o.seats, o.sleeps)
        if engine.get("quantization", "") in ("experts_int8", None):
            tiles(own / "cache/tiles", engine["quantization"])
        llm = LLM(**engine)
    with ThreadPoolExecutor(16) as pool:  # The prover and the first sleep want their room. It reads the linked files too.
        [*pool.map(uncache, (x for x in files if o.sleeps or o.most or o.drops and not x.is_symlink()))]
    return llm, chat, out, engine["max_num_seqs"]


def serve(o):
    llm, chat, out, seats = start(o)
    import psutil
    from vllm import SamplingParams
    from vllm.sampling_params import RequestOutputKind

    engine, orders, asked, awake = llm.llm_engine, SimpleQueue(), {}, True
    core, move = engine.engine_core.engine_core, lambda tokens, other=dict(zip(chat.moved, chat.moved[::-1])): [
        other.get(x, x) for x in tokens
    ]

    def step():
        for x in engine.step():
            seed, begun = asked.pop(x.request_id)
            reply, closed = chat.cut(begun + move(x.outputs[0].token_ids))
            print(
                json.dumps(
                    {"seed": seed, "reply": reply, "stops": chat.stops} | ({"ended": "closed"} if closed else {})
                ),
                file=out,
            )

    def turn(word):
        began = time.time()
        while (
            word == "end" and asked and min((len(x.output_token_ids) for x in core.scheduler.running), default=0) < 1024
        ):
            step()
        if word != "wake":
            core.pause_scheduler("keep", clear_cache=False)
            while core.batch_queue or core.scheduler.has_requests():
                step()
        if word == "end":
            for x in engine.output_processor.request_states.values():
                seed, begun = asked.pop(x.external_req_id)
                print(json.dumps({"seed": seed, "begun": begun + move(x.detokenizer.output_token_ids)}), file=out)
            return not print(json.dumps({"did": word}), file=out)
        if word == "sleep":
            llm.collective_rpc("pin")
        used = llm.collective_rpc("park" if word == "sleep" else "unpark")
        if word == "wake":
            core.resume_scheduler()
        print(json.dumps({"did": word, "seconds": round(time.time() - began, 1), "GB in use": max(used)}), file=out)
        return word == "wake"

    try:
        if far := {
            c.laddr.ip
            for p in (psutil.Process(), *psutil.Process().children())
            for c in p.net_connections()
            if c.status == "LISTEN"
        } - {"127.0.0.1", "::1"}:
            sys.exit(f"vLLM listens on {far}, so nothing was written")
        llm.collective_rpc("spare_memory")
        Thread(target=lambda: [*map(orders.put, chain(map(json.loads, sys.stdin), [None]))], daemon=True).start()
        print(json.dumps({"did": "start", "seats": seats}), file=out)
        for number in map(str, count()):
            while awake and asked and orders.empty():
                step()
            if (r := orders.get()) is None:
                break
            if type(r) is str:
                awake = turn(r)
                continue
            asked[number] = r["seed"], (begun := r.get("begun", []))
            engine.add_request(
                number,
                {"prompt_token_ids": [chat.own_start] + move(r["prompt"][1:] + begun)},
                SamplingParams(
                    temperature=0,
                    max_tokens=min(r["limit"], chat.most - len(r["prompt"])) - len(begun),
                    stop_token_ids=chat.stops,
                    detokenize=False,
                    output_kind=RequestOutputKind.FINAL_ONLY,
                    extra_args={key: r[key] for key in ("seed", "temperature")} if r["temperature"] else None,
                ),
            )
    finally:
        awake or llm.collective_rpc("unpark")
        llm.collective_rpc("unpin")
        engine.engine_core.shutdown()


if __name__ == "__main__":
    parser, absolute = argparse.ArgumentParser(usage=__doc__), lambda path: Path(path).absolute()
    commands = parser.add_subparsers(required=True)
    for run, names in (lay, ["checkpoint", "folder", "--weights", "--venv"]), (serve, ["site"]):
        command = commands.add_parser(run.__name__)
        command.set_defaults(run=run)
        for name in names:
            command.add_argument(name, type=absolute)
        command.add_argument("--seats", type=int)
        command.add_argument("--most", type=int)
        command.add_argument("--sleeps", action="store_true")
        command.add_argument("--drops", action="store_true")
    o, _ = parser.parse_args(), os.umask(0o77)
    o.run(o)
