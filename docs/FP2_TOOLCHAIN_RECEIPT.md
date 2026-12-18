# FlashProve 2 CPU toolchain receipt (#317)

Source `57fd869ca0baf25d27178803d92d42e98c15c803`, VERSION `0.20.0`.
Linux x86-64, AVX2 without AVX-512, Rust `nightly-2026-02-27` with
`x86_64-unknown-linux-musl`. The scripts used the installed compiler offline
without `fetch` or Cargo downloads. This was not a network-isolated VM run.
Wall times are observations, not benchmark baselines. Some builds overlapped.

## Builds and SHA-256

- `./build.sh proved road verifier`: 129.877 s from a clean checkout.
- `sh proved/build.sh native plain test`: 45.920 s, reusing native and
  replacing it with plain. 31 passed, 0 failed, 0 ignored, 0 measured,
  0 filtered out in 1.56 s. `same_simd.rs` reported `fast agrees with src`
  and `fast/ was compared with src/ for: x86_64-v3`.
- `make -C cpu -j`: 16.217 s, built `cpu/prove` with Ubuntu g++ 13.3.0.

All five measured hashes matched `SUMS`:

```text
60b32442989b8b9292e367db7b550dfc107bbc3fe55f39aa18335abe3c86cfa6  x86_64/fv
344f89a8366d322015e7f1e7a3c7bd07887cdb61a602bc541a89d41241512919  x86_64-v3/fv
b6dbc4f94e8a0544c9482f6039e735116c6616cd244cc62b3dc367461823888c  x86_64/road
19586031426727137c86a44eab4c75428806a979187cbb4a19895766674bf198  x86_64/verifier
e98c3f9f912cbca84e583b31ed786a2fa10071f2521ac87007b96490c2f4cfae  x86_64-v3/verifier
```

Hash `proved/out/fv` as `x86_64-v3/fv` immediately after native, before
`plain` overwrites it. Hash the replacement as `x86_64/fv`. Other outputs are
`client/target/release/road` and `verifier/target/release/verifier`.
`road` has one x86 tier. For the baseline provider verifier (125.361 s),
a temporary sibling copy of `build.sh` retained the function definitions
and replaced the final fetch/sums/native dispatcher with just
`part verifier x86_64 out/sums/x86_64`. No compiler flags were edited.
Native selected v3 for both accelerated binaries. Compare to v4 rows only
on capable hardware. No v4, Arm or web claim here. Node 22.10+ and
`fv.wasm` are deferred; installing the wasm target is not a web test.

## CPU smoke subset

Python 3.12 venv without Torch, `OMP_NUM_THREADS=4`, 600 s limit per command.
This is a subset of `tests/quick.sh`, not the whole suite. Use fresh output
folders. The stored check used plain `fv` and reported `PASSED` without Lean
(exit 0, 0.422 s). This is a toy, outside the theorem. Flipping a copy took
0.059 s (exit 0); rechecking rejected it in 0.250 s (exit 1). The literal
verdict was `NO: ... a path does not lead to its root`, not `FALSE`.

```sh
x=examples/stored
check() { python3 check.py "$x/kit" "$x/ids" "$1" --requests "$x/requests" --toy; }
check "$x/given"
mkdir -p out/flip317
cp -r "$x/given" out/flip317/given
python3 tests/flip.py out/flip317/given/proof
if check out/flip317/given; then exit 1; else test "$?" = 1 || exit 1; fi
```

All commands below exited 0. Times in seconds. The first standalone form
attempt lacked the repo import path and failed to import `plan` (0.037 s);
the rerun used the path from `tests/jobs.sh`.

```sh
export OMP_NUM_THREADS=4
v=$PWD/verifier/target/release/verifier
python3 tests/binary.py --dir out/b317 --verifier "$v"  # 7.176
python3 tests/ops.py clear --cards 2 --dir out/o317     # 5.012
python3 tests/ops.py bare --dir out/o317 --verifier "$v"  # 3.684
D=out/t317
mkdir -p "$D"
python3 tests/tick.py "$D/tick" --cards 2              # 2.297
tests/commit.py "$D/tick/setup" "$D/setup.proof" --test-keys --keep "$D"  # 3.779
cpu/prove "$D/tick/program" "$D/tick.proof" --test-keys --keep "$D"       # 7.233
PYTHONPATH=.:tests python3 tests/form.py "$D"          # 6.624, ok
```

## Proposed Firecracker CPU image (not boot-tested here)

- Ubuntu 24.04 amd64, Python 3.12, build-essential, g++ 13, clang, lld,
  cmake, pkg-config, libssl-dev, gawk, time, procps, socat, git, jq, ripgrep.
- Shared readable minimal Rust stable with rustfmt and clippy, plus minimal
  nightly above with musl and `wasm32-wasip1-threads`. Check `rust-lld`
  as agent (uid 1000). No Arm target or `rust-src` needed for these checks.
- Venv: `numpy==2.3.5`, `scipy==1.16.1`, `ortools==9.15.6755`,
  `z3-solver==4.15.4.0`, `pytest==9.2.0`. NumPy covers checking;
  `flip.py` uses stdlib and local `own`. Binary, ops and form use local
  helpers and planner code. `plan/distance.py` uses SciPy, `unique.py`
  uses OR-Tools and `forced.py` uses Z3. No Torch required for this subset.
  This is not the converter or model runtime environment.
- Install binary wheels with `--require-hashes` using the CPU subset of
  `requirements.txt` including dependencies. Additional PyPI wheel pins not
  in that file: pytest above, iniconfig 2.3.0, pluggy 1.6.0, pygments 2.19.2.
  The builder uses `docker build --no-cache` and removes its temporary tag.
- Both guest paths keep the agent home directory on the read-only root and use
  `XDG_CACHE_HOME=/work/.cache` and `XDG_STATE_HOME=/work/.local/state`
  (uid 1000, mode 0700), outside `/work/repo`.

### Required before publication, not results

Boot the candidate twice with Firecracker, no NIC, read-only root, and a
4 GiB writable ext4 work disk initialized from the pinned Git archive.
Both runs must see only `lo` via `ip -o link`, work as uid 1000, write both
XDG directories, find Rust and g++, and import numpy, scipy, ortools, z3
and pytest offline.

1. On a guest exposing the v3 tier (not v4), run `make -C cpu -j4 CXX=g++`,
   unpack the programs, run the native/plain builds and Rust tests above,
   and check all five `SUMS` rows, including the baseline verifier. Require
   the stored toy `PASSED`, then `tests/flip.py` on a copy and exit 1 with
   `NO:`. Binary, ops and form timings above are host-only observations.
2. Add vsock only. Require the port 5000 `reseed_crng` ioctl acknowledgment
   with matching nonce, then the shared checks via the agent's `bash -lc`,
   including `RUSTUP_HOME` and `CARGO_HOME`, followed by shutdown.

### Local rollout and recovery

Run `build_fp2_golden_rootfs.py --repo /path/to/flashprove.git` as root on
an idle builder with KVM, mounted ramdisk and matching staged kernels.
The default `flashprove2-rootfs.ext4` sits alongside v1. Live publication
requires **both** `--target-name flashprove-rootfs.ext4 --replace-v1` and
runs the same acceptance gate. This does not distribute or switch workers.
Drain workers and inhibit restarts throughout. Existing targets require no
Firecracker processes, active thin mappings, open users, loop attachments
or mount points. Preflight checks RAM and filesystem headroom for Docker,
the extracted tree, work disk, guest and staged images.

The local ops builder is `robot-cluster/build_fp2_golden_rootfs.py`, SHA-256
`83e8801c77f9f7d434c35d235edd856b127c5c4dac2cac776cb64f1bdd9beda5`.
The gate checks `x86_64-v3/fv` unconditionally. Use a v3-tier host such as
the fleet E5-1650 v3. The 4 GiB work disk and 4-vCPU, 8 GiB guest budget
remain unmeasured until live Firecracker execution.

Side publication and rollback use only `SHA256SUMS.fp2` in persist and RAM.
They never read or change v1's `SHA256SUMS`. Live replacement and rollback
require an exclusive maintenance window: no active workers or concurrent
v1 `build_and_distribute_golden.py`. The FP2 lock does not cover that script.
The builder reads the live manifest again after the build and checks for
changes and holders before swapping. **Promotion breaks the v1 per-node
smoke test and torch/v1-runtime consumers**: the CPU image omits `torch`,
`pyarrow`, `tokenizers`, `gguf`, `pyyaml` and `uv`.

`swarm-ramdisk-init.sh` restores only the kernel, live image and v1 manifest.
After reboot, publishing the side image or running `--rollback` reseeds the
missing RAM files from verified persistent state. Existing copies must agree.
Rollback requires the persistent backup and matching `.sha256` sidecar, not
a repo. It restores both images and manifests and reseeds missing RAM backup
files. Add both live flags to restore the first `.bak-v1`.
If `.bak-v1` already exists, subsequent `--replace-v1` publishes preserve it
rather than overwriting it with the intermediate live image. Side rollback swaps
the target with `.bak-prev`; running it twice swaps back. Neither mode can
roll back before the first replacement.

Failed swaps use local undo links to restore the prior generation. This is
not cross-filesystem crash atomicity: after an abrupt stop, keep workers
drained, reconcile images and manifests against `.fp2-undo` files, and move
stale staging files aside before retrying. Image size and guest results
remain unmeasured.
