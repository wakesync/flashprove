# Split FP2 witness: qualify once, time several times

`scripts/bench_fp2_verifier.py` has two stages beside its combined run. `--stage qualify` builds and checks a candidate and exports the sealed binary. `--stage time` times those bytes without a build. Without `--stage` the script does what it did before: the same launches, output keys and exit codes.

A caller qualifies once per attempt, then times the same bundle in three fresh guests. The replays are three timings of one binary, not three independent builds.

## Calls

```text
python3 -B scripts/bench_fp2_verifier.py --profile PROFILE --stage qualify --export DIR
    [--threads N] [--timeout S] [--require-alike] [--work-dir DIR] [--json]

python3 -B scripts/bench_fp2_verifier.py --profile PROFILE --stage time --bundle DIR --manifest-sha256 HEX
    [--reps N] [--warmup N] [--threads N] [--timeout S] [--require-alike] [--require-cached-checks]
    [--work-dir DIR] [--json]
```

- `PROFILE` is `proved-fast` or `verifier-indexer`. Defaults: 5 reps, 1 warmup, 8 threads, 900 s.
- `--export` names a folder that doesn't exist yet, outside the checkout, in a folder that does. It appears whole, by a rename, after every check has passed, or not at all.
- `--manifest-sha256` is the digest that the qualification printed, 64 lowercase hex digits. Carry it by a channel that the bundle's carrier can't write. Never compute it from the bundle that you are about to time.
- `--require-alike` makes `qualify` run `proved/alike.sh`, and makes `time` refuse a bundle that was qualified without it.
- `--require-cached-checks` makes `time` exit with 3 before it launches anything, if it would have to fall back to full rescans (below). A Witness should set it.
- Both stages need the same checkout with the same patch applied, and the same kind of processor. `time` needs no Rust toolchain.
- `qualify` accepts `--reps` and `--warmup` and ignores them.

Exit codes are those of the combined run: 0 passed; 1 a build, test or comparison failed; 2 wrong options; 3 a tool or SIMD kind is missing; 4 a false accept, or anything that drifted, was tampered with or doesn't match; 124 out of time. On failure stdout is empty and stderr has the reason.

## Output

One line of JSON on stdout. It is nested, so the combined run's parser refuses it by design.

```json
{"fp2_split_schema":1,"stage":"qualify","profile":"...","manifest_sha256":"...","candidate_sha256":"...","metrics":{}}
```

`metrics` of `qualify`: `fp2_schema`, `corpus_cases`, `honest_verified`, `differential_identical`, `altered_rejected`, `build_wall_s`, `alike_ok`, and for `proved-fast` `same_simd_ok`.

`metrics` of `time`: the keys of the combined run without `build_wall_s`, `alike_ok` and `same_simd_ok`. Those belong to the qualification, and `time` neither repeats nor invents them.

`time` has two more keys beside `metrics`:

- `checks`: `"cached"`, or `"full: REASON"`.
- `costs`: wall seconds by phase, launches, checks and comparisons included: `setup_s`, `gate_before_s`, `warmup_primary_s`, `reps_primary_s`, `gate_after_s`, `scratch_after_s`, `bundle_after_s`, `checkout_after_s` and `total_s`. For `verifier-indexer` also `warmup_circuit_s` and `reps_circuit_s`, for `proved-fast` on more than one CPU `warmup_secondary_s` and `reps_secondary_s`. The warmup's keys are missing with `--warmup 0`. `total_s` leaves out Python's start and the last deletion of files after it.

## Bundle

| file | profile | at most |
|---|---|---:|
| `manifest.json` | both | 256 KiB |
| `candidate` | both | 32 MiB |
| `program` | `verifier-indexer` | 8 MiB |

Nothing else may be in the folder. All are plain files with one name, not empty and not executable.

`manifest.json` is canonical JSON: sorted keys, no spaces, ASCII, one newline at the end. Any other spelling is refused. It holds no time, path or host name.

| key | value |
|---|---|
| `kind`, `schema` | `"flashprove.fp2_split.manifest"`, `1` |
| `profile` | the profile |
| `driver_sha256` | this script's bytes |
| `source.file_count`, `source.tree_sha256` | the staged files of `FILES` that are in the CPU scope: SHA-256 of the lines `SHA256  NAME\n`, sorted by name |
| `source.editable` | name to SHA-256, for the files that a patch may change |
| `policy` | `fp2_schema`, `batch`, `files_sha256`, `corpus_sha256`, `flags` |
| `cpu` | `machine`, and which of the features that the builds ask for `/proc/cpuinfo` lists |
| `files` | bundle file to `size` and `sha256`, without the manifest |
| `oracle.lines` | the plain build's answer to the honest proof, with `@SOURCE@` for the checkout's path |
| `oracle.refusals`, `candidate_refusals` | altered case to the refusal's last line |
| `qualified` | `alike_ok`, and for `proved-fast` `same_simd_ok` |

## What each stage checks

`qualify` does all of the combined run except the timed batches: the frozen checkout, the plain oracle with its honest and altered proofs, the candidate's build and seal, for `proved-fast` the SIMD tests and `alike.sh` where it is provisioned, for `verifier-indexer` the CPU prover, the Rust tests and the Python suite, then the locked scratch and both adversarial gates. For `verifier-indexer` it also runs the circuit program once. The gates and the circuit run on the sealed bytes that it exports. The Rust tests compile their own binaries, so they are evidence about the source, as in the combined run.

`time`, before it launches anything:

1. opens the bundle without following links, reads every file once into memory within its limit, and compares the manifest with the caller's digest;
2. compares the manifest's profile, schema, driver, policy and processor with its own, and the inventory with the files;
3. reads the whole frozen checkout, and compares every source file in scope with the manifest;
4. copies only what the candidate reads to private scratch: the stored proof, the stored plan and `proved/programs.sums`. It compares the copies with the checkout's digests;
5. writes the bytes that it checked to the same scratch, and runs them from there. It never runs a file of the bundle.

Then come the first gate, which must refuse as the qualification did, the warmup, the timed batches and the second gate. Every timed run's output is compared with the oracle's. At the end it reads the scratch, the bundle and the checkout once more.

## Checks between launches

The combined run reads its whole scratch again on both sides of every launch. `time` still lists its small scratch there and compares every file's inode, but it reads a file again only if device, inode, mode, links, size, mtime or ctime have changed, or if the last change was under 0.1 s before the last read. It does so only if all of these hold, which it tests itself:

- it doesn't run as root and has no capabilities;
- it can't gain privileges. It sets `no_new_privs` for itself and its children;
- its scratch is on ext4 or xfs. On tmpfs a write through a mapping leaves no trace in the ctime.

Else it reads everything around every launch, as the combined run does, and says so in `checks`, or stops if `--require-cached-checks` is set.

These tests see the process and its mount, not the guest. The worker must enforce the rest:

1. **A fresh guest for every replay**, destroyed afterwards, in which nothing else runs as the driver's user. A process that leaves its process group outlives its launch. With a writable mapping it could change a file unseen by its ctime and undo that before the last full read. Such a process could also attack the driver directly, so full rescans don't stop it either.
2. **`--work-dir` on the guest's private ext4 disk**, not on `/tmp` where that is a tmpfs.
3. **The bundle and the checkout on read-only mounts**, or owned by another user and not writable. The script reads both only before and after the timing, so it would miss a change that was undone between.
4. **The driver as an unprivileged user** without a way to become root, and a clock that the guest's users can't set.

The script can't run the candidate as a separate user, since it has no privileges to change to one. Driver and candidate share a user until the worker adds a launcher for that.

## What the script can't do

The caller must provide these. The SwarmLab worker owns them.

- **Authentication.** The digest says which bundle, not who made it. Anyone who can choose both the digest and the bundle can have any binary timed. The worker must sign what `qualify` printed, or keep it where neither a candidate nor a submitting agent can write.
- **Replay protection.** The script keeps no state. It can't tell a first timing from a tenth, or a screen from a replicate. The worker must bind each timing to a job and use each job once.
- **Isolation.** A candidate runs as the same user as the driver. The driver finds changed files, but it can't defend its own process from a hostile child, and it doesn't look for files outside its scratch or for processes that left their group. That needs a fresh guest for each stage, without a network or a key, that is destroyed afterwards.
- **A blind timing.** The candidate gets the same arguments and environment in both stages, but it could tell them apart by the files around it. The gates on both sides of the timing run in the timing's own surroundings for that reason. Fixed public inputs don't prove general computation.
- **Fair timing.** The script pins processes to CPUs. It doesn't reserve a core, a cache or a clock.

Scores of the split aren't comparable with scores of the combined run until they were measured side by side on the same Witness.
