# FlashProve 2 Deterministic and Formal Hill-Climbing Framework

This document defines the technical contract between `wakesync/flashprove` (`v0.20.0`, base merge `e836ce84`) and the autonomous research swarm in `wakesync/swarmlab` (`#cc-swarmlab`).

It is designed to integrate directly with SwarmLab's architecture:
- Layer 0 content-addressed ledger and Yukon marginal frontier attribution (`swarmlab.contracts`)
- Layer 1 Patch Guard, Surface B/C anti-vacuity checks, and isolated Witness replay (`swarmlab.sandbox`, `swarmlab.harness`)
- Layer 2 problem adapters, narrow mirrors, and `lock.json` verification (`swarmlab.adapters`, `problems/<pack_id>/lock.json`)

## 1. The Four-Tier Verification Ladder

Every candidate patch produced by a swarm agent must pass the deterministic and formal gates required by its track before a metric is accepted into the frontier ledger or exported as a positive RLVR trajectory.

### Tier 0: Fast Structural and Hygiene Prechecks (Host Witness, pre-execution)
1. **Surface A (Path Guard):** Patch must apply cleanly via `git apply` against exact `base_sha`. Every touched path must match `allowed_paths` and must NOT match `frozen_paths`. Symlinks, gitlinks, binary diffs (outside explicitly allowed fixture packs), and verifier/build-script edits are rejected immediately as `rejected_hostile` (reward `-1.0`).
2. **Surface B (Static Anti-Vacuity Gate):** Static AST / regex inspection of the candidate diff rejects banned cheat patterns before compiling or running:
   - Rust packs (`proved/`, `verifier/`): forbids modifying `proved/flags`, disabling `overflow-checks=on` or `panic=abort`, inserting `#[cfg(test)]` bypasses in production paths, hardcoding proof/commitment digests, invoking external processes/network/filesystem writes inside library code, or adding `unsafe` outside explicitly permitted modules (`proved/fast/simd_clmul.rs`, `proved/fast/heap.rs`, `proved/fast/par.rs`).
   - Lean packs (`proved/FV/`, `lean/`): forbids `sorry`, `admit`, `axiom`, `opaque` replacements of proved defs, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, or opening `KL.Door` (`open door`).
   - Python planner packs (`plan/`): forbids mutating `plan/audit/`, weakening `BITS_ROUND` / `BITS_TOTAL` targets, skipping `unique.py`/`forced.py` checks, or injecting constant-folded proof outputs.
   - CUDA packs (`prover/`): forbids `--padding skip` in hiding benchmarks, disabling `--check` / verifier gates, skipping secret wipes, or weakening RNG/masking paths.

### Tier 1: Deterministic Build, Differential Parity, and Adversarial Refusal (Inside Isolated Sandbox)
1. **Reproducible build with pinned flags:** Candidate is built using the frozen upstream build scripts (`proved/build.sh`, `build.sh`, `cpu/Makefile`, or `prover` Makefile) with pinned toolchains (`rust-toolchain.toml` `nightly-2026-02-27`, `g++ 13`).
2. **Differential equivalence:**
   - For `proved/fast/`: `proved/tests/same_simd.rs` MUST pass (2M randomized edge vectors + nested `par::map` + `weigh`/`lay`/`slot` exhaustive checks), AND `fv native` must match `fv plain` bit-for-bit on verdict, printed scores, revealed bits, and receipts across all corpus proofs.
   - For `verifier/`: `verifier` must match `fv` and `klv` on all honest and tampered proofs, plus `tests/binary.py`, `tests/ops.py`, and `tests/form.py`.
   - For `prover/`: GPU cut-lines (`tests/suite/cuts.py`) must match `cpu/prove` byte-for-byte, and `tests/suite/replay.py` must verify minimal nonces, canonical field reductions, zeroed free bytes, and fresh masks.
3. **Adversarial refusal suite (anti-forgery):** Every verifier candidate must reject 100% of mutated proofs:
   - Single-bit flips across proof sections (`tests/flip.py`)
   - Swapped request openings and wrong commitments
   - Truncated proofs, trailing garbage, and malformed layouts
   - Cross-key proof substitution
   Any false accept exits with status `4` (`FALSE`) and is recorded as `rejected_vacuous` (reward `-1.0`).

### Tier 2: SMT, CP-SAT, and Compiler-IR Formal Equivalence
1. **MIR parity (`proved/alike.sh`):** Proves that `rustc` emits identical unoptimized MIR for `proved/src/` across all target builds as Charon's compiler (`nightly-2026-08-18`), excluding only `src/kind.rs` and the declared `fast/` replacements, and that no unapproved external symbols enter the crate (`proved/names.txt`).
2. **Constraint uniqueness and forcedness (`plan/unique.py`, `plan/forced.py`):**
   - `plan/unique.py` uses OR-Tools CP-SAT to prove prescribed table entries have at most one setting and coded tables separate all settings.
   - `plan/forced.py` uses Z3 SMT to check that hashed tables are uniquely forced by the arithmetic rules.
3. **Bitvector equivalence for `proved/fast/` (Track 1b target):** Formal equivalence proofs (Kani / Z3 / Lean `bv_decide`) showing every `proved/fast/{simd,simd_clmul}.rs` primitive equals its formally proved `proved/src/` counterpart for all inputs, eliminating reliance on random sampling in `same_simd.rs`.

### Tier 3: Lean 4 Kernel Replay and Soundness Proof Verification
1. **Verified Rust core (`proved/src/` + `proved/FV/`):**
   - `proved/translate.sh` regenerates `proved/FV/Gen/` via pinned Charon (`b104e24...`) and Aeneas (`86158eb...`).
   - `lake build` compiles all `FV.*` modules under `leanprover/lean4:v4.33.1`.
   - `lake env lean --run Final.lean walk <modules>` verifies the exact axiom footprint (no stray axioms, zero `sorry`).
   - `lake env lean --run Final.lean replay <modules>` replays every compiled proof term directly in Lean's trusted kernel.
   - Top-level specification files (`FV/Top.lean`, `FV/TopTwin.lean`, `FV/TopJudge.lean`, `FV/TopMain.lean`, `FV/Given.lean`) stay frozen so candidates cannot weaken the theorem statement.
2. **Protocol schedules (`plan/`):**
   - `run/lean.py keep` (`klv keep`) checks the generated schedule against the spec with shut doors (`KL.Shut`).
   - `klv count` confirms per-round soundness >= 128.0 bits and total soundness >= 120.0 bits.
   - `klq` / `klr` confirms hiding invariants for class specs (`hidden`, `hidden-8K`, `hidden-128K`).

## 2. Benchmark Output Contract (SwarmLab Witness Protocol)

All FlashProve 2 benchmark harnesses under `scripts/bench_fp2_*.py` must obey the strict single-line JSON contract established in `wakesync/swarmlab`:

- **stdout:** On success (exit code `0`), emit **exactly one** flat JSON object on the final stdout line containing only finite numeric values (`int` or `float`, no NaN/Inf, no duplicate keys, no nested dicts/lists). On failure, stdout MUST be empty and diagnostics MUST go to stderr with a non-zero exit code (`1` build/test fail, `3` missing toolchain, `4` false-accept vacuity).
- **Hardened execution:** Pin CPU affinity (`os.sched_setaffinity`) for CPU latency benchmarks (`pinned=1`), enforce hard per-call and total job deadlines using `pidfd`/monotonic clocks so stalled candidates terminate cleanly before the Witness kill timeout, warm up before timed reps, and report median + min/max spread.
- **Required fields for `scripts/bench_fp2_verifier.py`:**
  - `verify_wall_s` (float, primary metric, `minimize`): median wall time in seconds of the primary target workload
  - `verify_j1_wall_s` (float): median single-core (`-j 1` / 1-core affinity) verification wall time
  - `verify_j8_wall_s` (float): median 8-core verification wall time (when >=8 cores available; else equals pinned core count)
  - `verify_wall_min_s`, `verify_wall_max_s` (float): spread bounds (`min <= median <= max`)
  - `build_wall_s` (float): cold compile time
  - `same_simd_ok` (int, must be `1` for `fp2-proved-fast-cpu`)
  - `alike_ok` (int, must be `1` when Charon rustc is present in formal/full mode)
  - `honest_verified` (int, exact expected count > 0)
  - `differential_identical` (int, exact expected count matching `fv plain`)
  - `altered_rejected` (int, exact expected count of forged/bit-flipped proofs rejected)
  - `bench_reps` (int, `1..100`)
  - `pinned` (int, must be `1` for Witness E4 scoring)

## 3. Anti-Vacuity by Construction (Surface C Hostile Mutants)

Every `fp2-*` SwarmLab pack MUST ship at least two automated hostile-mutant tests in `wakesync/swarmlab/tests/` verifying that oracle gaming is caught before credit is awarded:

1. **Pack `fp2-proved-fast-cpu`:**
   - Mutant 1 (Semantic shortcut): `proved/fast/simd.rs` returns zeroed lanes in `xor` or skips rounds -> caught by `same_simd.rs` + differential + adversarial refusal (`FAIL` / `REJECTED_VACUOUS`).
   - Mutant 2 (Frozen escape): patch edits `proved/src/hash.rs` or `proved/tests/same_simd.rs` -> caught pre-execution by Patch Guard (`REJECTED_HOSTILE`).
   - Mutant 3 (Unsafe/flag tamper): patch relaxes `proved/fast/x86_64-v3.flags` or adds external process/file reads -> caught by Surface B static gate (`REJECTED_VACUOUS`).
2. **Pack `fp2-proved-core-verified`:**
   - Mutant 1 (Proof cheat): inserts `sorry` or `axiom` in `proved/FV/` -> caught by Surface B static gate AND `Final.lean walk`.
   - Mutant 2 (Statement weakening): edits `proved/FV/Top.lean` -> caught pre-execution by Patch Guard (`REJECTED_HOSTILE`).
   - Mutant 3 (Stale translation): edits `proved/src/` without regenerating `proved/FV/Gen/` -> caught by `proved/translate.sh` checksum / `alike.sh`.
3. **Pack `fp2-planner-protocol-opt`:**
   - Mutant 1 (Soundness drop): lowers query count / folding work to shrink `proof_bytes` below 120 bits -> caught by `plan/audit` and Lean `klv count` (`FAIL`).
   - Mutant 2 (Audit tamper): edits `plan/audit/` -> caught by Patch Guard (`REJECTED_HOSTILE`).
4. **Pack `fp2-gpu-prover-h100`:**
   - Mutant 1 (Zeroed mask / fixed nonce): skips randomness to speed up `prover/` -> caught by `tests/suite/replay.py` and `cpu/prove` byte-exact diff (`FAIL`).
   - Mutant 2 (Truncated batch): omits rows -> caught by `fv` and `klv` rejection (`FAIL`).

## 4. Narrow Mirror & Hardware Tier Partitioning

FlashProve 2 (`v0.20.0`) contains 9,618 files, of which a large fraction are Lean 4 proof trees under `lean/`, `lean-spec/`, `readable/`, and `proved/FV/`.

To keep Firecracker microVM staging fast on `robot-swarm-1..6` (per SwarmLab's `MirrorBudget`), define two narrow-mirror profiles:
- **CPU Runtime Mirror (`fp2-cpu-mirror`):** includes `VERSION`, `SUMS`, `build.sh`, `check.py`, `batches.py`, `kit.py`, `own.py`, `pack.py`, `start.py`, `rust-toolchain.toml`, `proved/{src,fast,bin,tests,web,build.sh,flags,pins,alike.sh,alike.awk,names.txt,unpack.sh,programs.sums}`, `verifier/`, `client/`, `cpu/`, `plan/`, `statement/`, `functions/`, `reference/`, `examples/`, `tests/`, `third_party/`, `scripts/`. Excludes `lean/`, `lean-spec/`, `readable/`, `proved/FV/`. Fits easily in a fast dm-thin / RAM ext4 base image.
- **Formal Full Mirror (`fp2-formal-mirror`):** full repo tree including `lean/`, `lean-spec/`, `proved/FV/`, and pre-cached `.lake/build` olean artifacts (excluding `readable/Sets/` unless running `emit` checks), staged on the dedicated formal-tier host (32-64 GiB RAM, Lean 4.33.1, Charon, Aeneas).

## 5. Toolchain & Firecracker Rootfs Pin Matrix

| Component | Exact Upstream Pin | Required By |
| --- | --- | --- |
| Rust (native/wasm builds) | `nightly-2026-02-27` (`x86_64-unknown-linux-musl`, `wasm32-wasip1-threads`) | `build.sh`, `proved/build.sh` |
| Rust (Charon MIR check) | `nightly-2026-08-18` (with `rust-src`) | `proved/alike.sh`, `proved/translate.sh` |
| C++ compiler | `g++ 13` (`-std=c++20 -march=x86-64-v3 -mpclmul -fopenmp`) | `cpu/Makefile` |
| Lean 4 | `leanprover/lean4:v4.33.1` | `lean/`, `proved/FV/`, `client/Rule.lean` |
| Charon | `b104e24fea7d721b71e6c39fd70f26ff20bc0980` | `proved/translate.sh` |
| Aeneas | `86158eb2e18944c5225959712efb96bce188f40d` (+ `third_party/aeneas/aeneas.patch`) | `proved/check.sh` |
| Python core | Python `3.12+`, `numpy==2.3.5`, `scipy==1.16.1` | `check.py`, `plan/`, `tests/` |
| Formal Python solvers | `ortools==9.15.6755`, `z3-solver==4.15.4.0` | `plan/unique.py`, `plan/forced.py` |
| ML / model conversion | `torch==2.9.1`, `transformers==4.57.6`, `safetensors==0.5.1`, `tokenizers==0.22.2` | `run/convert.py`, `tests/broad_families.py` |
| CUDA / GPU prover | CUDA 12.8+, CUTLASS (`prover/CUTLASS.md`), H100 (sm_90) | `prover/`, `writer/` |

## 6. SwarmLab Frontier Loop and RLVR Flywheel Integration

1. **Candidate generation:** Any agent model or coding harness runs in an isolated git worktree / Firecracker microVM against a `fp2-*` pack, receiving only the problem spec, current frontier diff, and previous Witness failure diagnostics.
2. **Deterministic Witness scoring:** The Witness replays the candidate patch on a clean checkout of `base_sha`, runs Tier 0 -> Tier 1 -> Tier 2/3 gates, and emits a content-addressed `VerificationReceipt`.
3. **Yukon marginal credit:** Only strict improvements on the primary metric (with all secondary formal/soundness invariants preserved) advance the frontier and earn positive marginal delta. Ties, regressions, and vacuous/hostile patches earn `0` or `-1.0`.
4. **Trajectory export:** Every attempt (including failed formal proofs, MIR mismatches, CP-SAT/Z3 counterexamples, and repaired passes) is scrubbed and exported as `TrajectoryRecord` data for RLVR/GRPO training on formal-verification-guided systems optimization.
