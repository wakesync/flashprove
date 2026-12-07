# PREREG: Qwen4-35B-A3B PLE lexical addressing and 2^28 sparse Merkle opening (synthetic leaves, zero weights, CPU)

Issue: #292. Registered 2026-12-07 UTC. Base main `91ea6241fc7275968a2de1f954615e04ec940e94`. No experiment code was written, and no row ID, row value or root was computed, before this file was committed. The table constants in "Frozen constants" are config derivations (desk arithmetic from the pinned config), recorded here so that they are frozen, not results.

## Question

Can two independent CPU implementations bind an exact token history to the correct 16 Qwen4-35B-A3B lexical (PLE) rows per position, in the real logical address space, by sparse Merkle openings over 2^28 slots, without loading or hashing the full table? Address semantics and membership only. Not PLE output fidelity, not injection, not proof cost.

## Pins

- Model config: `Qwen/Qwen4-35B-A3B@849378c8db0d4537b7c6731738147378729d8920`, files `config.json` (SHA-256 `14f1a7430d1af641c545ad54bff3c0541994dc5a8061cd58245ff6f484a0b1ba`), `model.safetensors.index.json` (`0e83dee470bca51ebfd44394ac57cd7136e3ce497660af7c47c171348242e947`), `generation_config.json` (`fd7aeda4b1c5c23c80381ab32a06bde66a1da9a0266a3ae75eff7395c83a09fc`). Text, no weight bytes.
- Model code: `huggingface/transformers@a8007138aa16822b56ed839c3dfbc0e578250328`, `src/transformers/models/qwen4_moe/modeling_qwen4_moe.py` lines 750-908 (SplitMix64, multipliers, primes, `_shift_right_ignore_eos`, `forward`), lines 1531-1532 (PLE layer index from one-indexed `ple_layer_ids`); `configuration_qwen4_moe.py` lines 42-65 and 156; `conversion_mapping.py` `qwen4_exp_text` (`Concatenate(dim=0, num_shards_attribute="split_ngram_parts")`); `core_model_loading.py` `Chunk` (`torch.chunk`, equal parts) and `dot_natural_key` (numeric suffix order, `shard_2` before `shard_11`); `cache_utils.py` `update_conv_state` (keeps last `conv_kernel_size` columns). Read only; no Transformers or torch import in this experiment.
- FlashProve: `91ea6241fc7275968a2de1f954615e04ec940e94`. No prover or verifier source changes (Class B).

## Frozen constants (from the pinned config, text config)

- `vocab_size=248320`, `ngram_size=3` (bigrams and trigrams), `heads_per_ngram=8` (16 heads), `ngram_vocab_size_base=10000000`, `make_ngram_vocab_size_divisible_by=512`, `seed=1234`, `split_ngram_parts=128`, `ple_layer_ids=[2]` so `ple_layer_index=0`, tensor prefix `model.language_model.layers.1.ple.ple_embedding`, `ple_embed_dim=2048` so 128 elements per head row (BF16, 256 bytes), `eos_token_id=248044` (text EOS). Generation config stop list `[248046, 248044]` is not the PLE EOS.
- Multipliers: SplitMix64 of `(1234 + 0x9E3779B97F4A7C15*(i+1)) mod 2^64`, `multiplier_max = (2^63-1) // 248320 = 37143089710272`, `half_bound = 18571544855136`, `m_i = 2*(splitmix % half_bound)+1`: `[23703573157769, 20109073645365, 8052911324071]` (all odd).
- Head primes (the 16 primes after 9999999, in order; heads 0-7 bigram, 8-15 trigram): `10000019, 10000079, 10000103, 10000121, 10000139, 10000141, 10000169, 10000189, 10000223, 10000229, 10000247, 10000253, 10000261, 10000271, 10000303, 10000339`.
- Head offsets (prefix sums): `0, 10000019, 20000098, 30000201, 40000322, 50000461, 60000602, 70000771, 80000960, 90001183, 100001412, 110001659, 120001912, 130002173, 140002444, 150002747`.
- Used rows `T = 160003086`; padded rows `P = 160003584` (`ceil(T/512)*512`); padding slots `[160003086, 160003583]` (498 rows). `P / 128 = 1250028` rows per numbered part exactly. Last used row 160003085 = part 127, row 1249529.
- Shard layout (from the pinned index): 128 tensors `ngram_embedding.shard_0..shard_127.weight`; parts 0-11 in `model-00001-of-00033`, then 12 per file through `model-00010` (parts 108-119), parts 120-127 in `model-00011`. The three buffers `layer_multipliers`, `ngram_heads_offsets`, `ngram_heads_vocab_sizes` are in `model-00033-of-00033`. Logical row `g` lives in numbered part `g // 1250028`, row `g % 1250028`.
- Loader controls (hand-labelled): global row 1250027 = (part 0, row 1250027), the last row of part 0; global row 1250028 = (part 1, row 0), the first row of part 1.
- Product bound: every token ID is < 248320 and every multiplier <= `multiplier_max`, so each product is < 2^63 and the multiply/XOR stays in signed int64 range; the fixed-width reader must check this, not assume it.

## Fixed input

Eight public embedding-domain token IDs, one sequence, batch 1: `[0, 7, 7, 248044, 11, 248046, 13, 248319]` (sequence start, repetition, in-stream text EOS, distinct generation stop, upper vocabulary edge). Fixed ID trace; generation stopping is disabled in this fixture alone. No tokenizer.

## Semantics under test (from M830-908)

Per call, `history = previous_context + input_ids`, where `previous_context` is the cached 2 IDs or `[EOS, EOS]`. Shift `s` at history index `i` gives `history[i-s]` if `i-s >= 0` and the index is at least `s` past the start of its EOS segment (segment starts after the last EOS strictly before `i`), otherwise EOS. For `n in {2,3}`: `mixed = XOR_{p<n} shift_p * m_p`; head `h` row = `mixed mod prime_h + offset_h`; output order bigram heads 0-7 then trigram heads 8-15; keep the last `len(input_ids)` positions. Cache after a call: last 2 of `previous_context + input_ids` (first call shorter than 2 left-padded with EOS).

Modes: one-shot (8 tokens in one call) and every two-chunk split `split_at = 1..7` (first call `tokens[:k]` with no cache, second call `tokens[k:]` with the cache from the first). Per mode record 8 x 16 = 128 row IDs, 128 row vectors and the continuation cache after each call.

## Synthetic table and commitment

- Leaves are synthetic. The populated set is: every row ID produced by the reference in any valid mode (at most 128 distinct), the two loader-control rows, the last used row 160003085, and, for each of these, the "alias" rows `(pi(k), r)` for target `(k, r)` under the two wrong part orders below. All other slots are empty.
- Payloads: sort the populated set, shuffle with `random.Random(29220261207)`, and give the j-th row in shuffled order the 256 bytes `SHAKE-256(b"FP292-PLE-PAYLOAD-v1" || u64be(29220261207) || u32be(j))`. Payloads therefore depend on the set and a shuffle, not on the address alone. All payloads must be distinct. Bytes are 128 uninterpreted 16-bit words; no numeric meaning.
- Hashes (SHA-256, big-endian integers): leaf = `H(b"FP292-PLE-LEAF-v1\x00" || u64be(index) || row[256])`; empty leaf `E_0 = H(b"FP292-PLE-EMPTY-v1\x00")`; node = `H(b"FP292-PLE-NODE-v1\x00" || left || right)`; canonical empty subtree `E_{l+1} = node(E_l, E_l)`. Depth 28, `2^28 = 268435456` slots, slot = logical row ID. At level `l` bit `l` of the index picks the side (0 = left). Root computed only over populated leaves plus `E_l`; never all leaves.
- The verifier holds the root separately (`runs/root.json`); the binary fixture does not contain it.
- Binary fixture (`runs/fixture.bin`): header with shape constants, the 35 int64 buffers (3 multipliers, 16 vocab sizes, 16 offsets = 280 bytes), the populated rows grouped by `(part u16, row_in_part u32)`, and openings (`u64 index` + 28 sibling hashes, leaf to root) for every target row, both loader-control rows, the last used row and four range-control slots `160003086, 160003583, 160003584, 2^28-1` (valid empty-leaf paths). Limit: strictly < 1 MiB (1048576 bytes).

## Implementations (no imports between them)

- **A, reference (`ref_flat.py`)**: arbitrary-precision Python ints. Derives multipliers by SplitMix64 with explicit masks and primes by trial division (literal port of M757-793). Ports the vectorized algorithm (cummax segment starts, gather, where) over lists. Reads rows from a flat `{global_id: bytes}` map. Builds the fixture and the root (recursive sparse tree), and separately recomputes the root bottom-up level by level from its flat map.
- **B, fixed-width reader and verifier (`reader_fixed.py`)**: numpy `uint64` only for hashing and addressing. Re-derives multipliers (wrapping uint64 SplitMix64) and primes (deterministic Miller-Rabin) and must match the 35 fixture buffers. Streaming two-register state machine for lookback (`s1 = prev1`; `s2 = EOS if prev1 == EOS else prev2`), explicit product-overflow check (`prod // m == token`), resolves `(part, row_in_part)` by uint64 divmod by 1250028 across 128 numbered parts read from the fixture in numeric order, and verifies openings against the verifier-held root path by path. Refuses `index < 0`, `index >= 2^28` (out of range), `T <= index < 2^28` (padding or beyond the padded table), wrong sibling count, missing opening, and any hash mismatch.

## Acceptance gate

The verifier accepts a transcript (per mode: 128 claimed `(index, row bytes, opening)` entries in position-major, head-minor order, plus the two loader-control rows and the claimed cache after each call) iff every claimed index equals B's own computed index, is in `[0, T)`, its opening verifies with the claimed bytes against the held root, and every claimed cache equals B's own. Valid transcripts are produced from A.

## Checks (all required)

1. Constants: A's derived multipliers, primes, offsets, `T`, `P` equal the frozen values above and B's independent derivation and the fixture buffers.
2. Agreement: for one-shot and each of `split_at = 1..7`, A and B give identical 128 row IDs, identical 128 row vectors (A from the flat map, B from numbered parts) and identical caches after each call; every split equals one-shot.
3. Loader controls: B resolves 1250027 -> (0, 1250027) and 1250028 -> (1, 0); bytes match A; openings accepted.
4. Root: A's recursive root equals A's level-by-level root; all valid transcripts accepted (8 modes).
5. Fixture size < 1 MiB; populated rows < 2^20 (no full-table construction); peak RSS of each process < 512 MiB.
6. Negative controls, each must be refused by the gate:
   - C1 wrong EOS: prover uses 248046 as PLE EOS (padding, reset and cache init), all 8 modes.
   - C2 swapped head order: trigram heads emitted before bigram heads, all 8 modes.
   - C3 swapped part order: prover reads bytes through (a) parts 0 and 1 swapped, (b) lexicographic shard-name order (`shard_0, shard_1, shard_10, shard_100, ...`); one-shot transcript plus the two loader-control rows.
   - C4 stale lookback: second call uses `[EOS, EOS]` instead of the first call's cache. Required for `split_at in {1,2,3,5,6,7}`. Predicted before running: at `split_at = 4` the first chunk ends with EOS, so the reset makes the stale and true caches give the same row IDs and the same final cache; that transcript must be byte-identical to the valid one and is not counted as a required refusal (accepting a correct transcript is not a false acceptance).
   - C5 single-bit flip: for each of the 128 one-shot entries and the 2 loader rows separately, flip bit 0 of byte 0 of the claimed row (130 sub-controls).
   - C6 same bytes under another index: (a) for each one-shot entry, bytes of another target with a different index, own opening; (b) the same bytes with the other target's opening, declared at this index; all one-shot entries.
   - C7 wrong root: valid one-shot transcript against (a) the root with its last bit flipped, (b) the root of the same tree with one non-target alias row's payload changed.
   - C8 range: openings at 160003086, 160003583 (padding), 160003584, 2^28-1 (beyond the padded table, valid empty paths), and 2^28, -1 (no path) must be refused by range before hashing.

## Runs

Build the fixture once (`build_fixture.py`), commit it with the root. Then five fresh consecutive CPU processes (`run.py`), each rebuilding the fixture in memory and requiring byte-identity with the committed file, then running checks 1-6. Record per run a canonical JSON receipt; identical record hashes (excluding timestamps, elapsed time and RSS) across all five are required. Elapsed time and RSS are descriptive only.

## Verdict

- **PASS:** every check above in all five runs.
- **STOP:** first false acceptance of a required control, any unexplained mismatch between A and B or between modes, a fixture >= 1 MiB, any dependence on the full table (populated rows >= 2^20 or RSS >= 512 MiB), or non-identical record hashes. Report the first failing check. No tuning and no rerun under this registration; harness faults are STOP/no verdict.

A PASS licenses only a real-row follow-up and a circuit cost study. It says nothing about PLE output values, the four-stream injection, proof size or time, or real Qwen4 weights. No weight or header bytes, GPU or spend.

## Amendments

- A1 (2026-12-07, after the registration commit, before any `run.py` execution). Committed together with the code. One harness smoke process `run.py 0` runs before the five registered processes; its receipt is kept as `runs/run-0.json` and does not count as a registered run. If it shows a harness fault (crash or a check that cannot be evaluated), the fault and fix are recorded here and the five registered runs use the fixed harness; if it shows a false acceptance or an A/B mismatch, that is the registered STOP. Controls C3 are counted as one refusal per wrong order for the registered unit (one-shot transcript plus both loader rows, all read through the wrong order); one-shot-only and loader-only sub-results are recorded as information.
- A2 (2026-12-07, after smoke `run.py 0`, before registered runs). The smoke process reported all checks true (record hash `c42fb8c3...`) but recorded `ru_maxrss` 640484 KiB, which would breach the 512 MiB limit. A separate probe showed the process's own `VmHWM` was 32 MiB after the full build; on Linux `ru_maxrss` keeps the high-water mark of the parent that forked the interpreter. Harness fault, not a table dependence. Fix: report `VmHWM` from `/proc/self/status` as `max_rss_kib` and keep `ru_maxrss` as `ru_maxrss_kib_inherited`. No check, input or threshold changed. Smoke receipt kept as `runs/smoke-run-0.json`.
- A3 (2026-12-07, after the five pre-A3 registered runs and after independent review of PR #300; committed with the gate change and before the five A3 runs). Two corrections from that review.
  - Gate hardening. The pre-A3 gate verified each supplied loader-control entry against its own supplied index. It did not require that both loader-boundary rows be present, or that they be the right rows. A transcript with the loader section missing, a row duplicated, or another authenticated row in a loader slot would have passed that section. The full gate (`gate.py`) now requires a loader section of exactly two entries, in this order and with these identities: slot 0 = index 1250027 -> (part 0, row 1250027), slot 1 = index 1250028 -> (part 1, row 0). The expected identities are frozen here and in `gate.py`, never taken from the transcript. A missing section, or a missing, extra, duplicated, reordered, substituted, mislabelled or non-integer entry is refused before hashing. After that, each entry is authenticated by its opening as before. Every gate call made by `run.py` now passes through this full gate, so every target-side control (C1, C2, C4, C5, C6) carries the honest loader section. Partial C3 checks (targets section only, loader section only) are moved out of the controls into `diagnostics` and are not counted. New required control C9: 15 loader-section substitutions, each built from rows with valid openings, all refused, with the honest section accepted. `test_gate.py` covers the same cases. The A3 runs are written to `runs/a3-run-1..5.json` and `runs/a3-summary.json`. The pre-A3 receipts `runs/run-1..5.json`, `runs/summary.json` and `runs/smoke-run-0.json` stay unchanged. The pre-A3 result still stands for the 128 target entries per mode: they were checked against B's computed indices. C1 to C8 do not change in definition or required counts. No input, constant, fixture or threshold changes.
  - Correction of the A2 account. A2 says the smoke process "reported all checks true". That is true of the mathematical checks, but it is not the whole account. The preserved smoke receipt `runs/smoke-run-0.json` records `max_rss_kib` = 640,484 (from `ru_maxrss`) with `rss_under_512mib` = false, and still has `verdict` = "PASS". The verdict at that commit did not include the RSS check. A2 made two changes, not one: it switched the measurement to `VmHWM` from `/proc/self/status`, and it made the verdict STOP when RSS is at or over 512 MiB. The "32 MiB" figure in A2 came from a separate probe process, not from the smoke run. The smoke run's own `VmHWM` was never measured. That `ru_maxrss` can carry a pre-exec high-water mark from the parent is plausible. An independent fork/exec probe showed it (child `ru_maxrss` 90,284 KiB vs `VmHWM` 11,892 KiB with 80 MiB resident in the parent). This does not show what the smoke process's own peak was. The 512 MiB threshold never moved. The smoke receipt is kept as written.
  - Process note. Before this amendment was committed, one development process and one five-process set were run on the A3 code (all PASS, content hash `dc8d7a25...`). Their receipts were deleted. The five A3 runs that count were run after this commit.
