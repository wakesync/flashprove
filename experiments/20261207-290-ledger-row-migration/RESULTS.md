# Results ledger split into one file per result (#290): parity PASS at the registered base, NOT ready to merge (main moved)

Infrastructure migration, option A. No scientific row added. Against the registered base `91ea6241`, all four parity gates and all 26 registered fixtures pass. Main moved during the work to `12ad7696` and gained four rows, one of which, `inkling-expert-input-q8`, also lacks a trailing blank line. Checked against that merge tree, the pinned snapshot is **refused** by `check-claims.py` and `check-ledger-diff.py`, as PREREG requires. The fragment store has to be re-cut and re-proved at the actual merge base before this PR can merge (see "Before merge" below). **Do not activate the new path yet.**

## Parity at the registered base (runs/parity.log)

| file | base blob SHA-256 (91ea6241) | after (this branch) | allowed difference |
|---|---|---|---|
| `research/results.yaml` | `0b68d5f615dbe10563faaf6b2ebe6c3cb78dc3fec0bd63e55d982481d7c76a8e` (852785 B) | `6f2cfb8959faad76b12dd98296febab554fb5bf5effc4bb40c3b869ab3d6686c` | banner line only: after the banner the bytes equal the base blob |
| `CLAIMS.md` | `654f566dec1f46f98c6c78e7464a10808a918a6d9927d1920f4cf5e65bb3917c` | `654f566dec1f46f98c6c78e7464a10808a918a6d9927d1920f4cf5e65bb3917c` | none: byte-identical, final newline included |
| `README.md` | `26ceda02d64e4b6a851182a1dd0e012a388d6844cd086b480f07a3e41c1cba84` | `aa122dfbfca0cfc64cd22f5f6c1affd9ab6c88e277556a6dbdf940755cef6176` | line 106 (the stamp) only |

- **P-A PASS.** `_head.yaml` plus the 93 re-indented legacy fragments, concatenated, reproduce the base `research/results.yaml` blob byte for byte (SHA-256 `0b68d5f6...6a8e`, 852785 bytes). The two rows without a trailing blank line (`client-envelope-9`, `qwen-served-refusal-target`) are kept as they are.
- **P-B PASS.** All 93 fragments parse to their base mappings (`yaml.safe_load` equality). Filenames `a001` to `a093` match the PREREG table. The `_head.yaml` mapping equals the base header.
- **P-C PASS.** In normal mode the render adds exactly the banner to `results.yaml`. `CLAIMS.md` is byte-identical. In `README.md` only the stamp line changes:

```diff
--- base/README.md
+++ rendered/README.md
@@ -106 +106 @@
-_Last regenerated from `research/results.yaml` on 2026-12-03 (UTC), against main `635638d4`._
+_Last regenerated from `research/results.d/`, ledger digest `sha256:c8cf09c05fee0bb6aa3c5034210d211ba1d8482dfe8675c4e1836003042f162d` (flashprove-ledger-v1)._
--- base/research/results.yaml
+++ rendered/research/results.yaml
@@ -0,0 +1 @@
+# GENERATED FILE: rendered by scripts/update-results.py from research/results.d/ (one file per result); do not edit by hand.
```

- **P-D PASS.** Five shuffled directory enumerations (seeds 1 to 5) plus the unshuffled run give one output triple and one digest (`c8cf09c0...162d`).

## Fixtures (runs/fixtures.log, runs/fixtures.json, runs/merge_sim.log): 26 of 26 as registered

- F+1: PR fragments `p00901-fixture-alpha` and `p00902-fixture-beta` applied alpha then beta and beta then alpha. Both rows survive in all three aggregates, the bytes match between orders, and render, `--check`, check-claims and ledger-diff all exit 0. A real `git merge` of two fragment-only branches in both orders (merge_sim.sh) produced no conflicts, gave identical aggregate SHA-256 values and passed every check.
- F-1 to F-6 were all refused (exit 1, offending file or row named): duplicate ID, deleted prior row, renamed prior row, a prior metric's changed commit, changed source, changed name or removed metric, changed evidence list, PR or ID mismatch in the filename, null PR on a `p*` row, a new `a*` row, an unknown file, a `p*` fragment with an extra blank line.
- F-5: a stale render with an invalid source exits **1**. A pure render lag (valid source, stale aggregates) exits **3**. The two are distinguished.
- F-7: a lost separator after row 001 and an added blank line after `client-envelope-9` or `qwen-served-refusal-target` each fail bootstrap parity, and the first differing byte offset is reported.
- F+2 (runs/checks.log): the real tree passes host-path, `update-results --check`, check-claims, `check-ledger-diff --base 91ea6241` (bootstrap), inventory and the inventory self-test.
- F+3 and F-8 (selftest_checker.py): `P1` (`OP-R-qwen_ops`, first site in `research/operators/qwen_ops/`) gives 0 faults. `M15` (new numeric `OP-R24`), `M16` (`OP-R-qwen_ops` with its first site in `qwen_ops_followups`) and `M17` (an existing row renumbered) are each refused.

## Moving base (runs/moving-base-12ad7696.log): snapshot correctly refused

During the run, PRs #289 (row `inkling-expert-input-q8`), #294, #295 and #297 merged to main. Results for the merge with `12ad7696`:
- `git merge` conflicts only in the README stamp line, a generated aggregate.
- `update-results --check` exits 3 (render lag): the 93-row fragment store renders 93 rows.
- `check-claims` FAILS: there are 93 fragments, while `results.yaml` and the README have 97 rows.
- `check-ledger-diff --base 12ad7696` FAILS: the four new main rows are reported as deleted and bootstrap parity breaks at byte 852785, the end of the 91ea6241 ledger.

No stale snapshot can pass. Note: in `12ad7696`, `inkling-expert-input-q8` is followed by no blank line either, so the re-cut has **three** no-separator rows, not two. The fragment format already keeps this verbatim, and the PREREG names only the two rows that existed at the base.

## Before merge (required; not done in this run)

1. Re-cut at the current main M: remove `research/results.d/`, then run `migrate.py write` with `ledger.MIGRATION_BASE` set to M and `LEGACY_COUNT` set to the row count at M. Rows that main added after the base become `a094+` (frozen legacy rows, since they are already on main as aggregate rows).
2. Re-run `migrate.py prove` (P-A to P-D) against M's blobs, then re-run fixtures.py, merge_sim.sh and run_checks.sh. Add the inventory FROZEN_IDS from M if M added inventory rows.
3. Record M, the new hashes and the new no-separator list in a PREREG amendment (date it; the registered base `91ea6241` stays on record).
4. Two-family review on that exact head. If main moves again, repeat steps 1 to 3; a stale green check is not enough.

## Activation / rollback checklist

Activation (maintainer, after merge; separate from this PR):
- [ ] The publishing job (results sync) writes only `research/results.yaml`, `README.md` and `CLAIMS.md` from `research/results.d/` with `scripts/update-results.py`, and treats exit 3 as "regenerate", exit 1 as "stop".
- [ ] The stale-render monitor compares content (`update-results.py --check` exit 3), not age. The stamp no longer has a date.
- [ ] The first fragment-only result PR is accepted only after both jobs above are live. Until then, result PRs keep committing regenerated aggregates next to their `p*` file.
- [ ] Experiment `add_results_row.py` helpers that append to `research/results.yaml` are not used for new rows. New rows go into `research/results.d/p<PR>-<id>.yaml`.

Rollback:
- [ ] Revert the scripts and workflow to the pre-migration versions, **but keep the current generated `research/results.yaml` minus its banner line** as the new hand-edited source. It contains every row added since the migration. Never restore the 91ea6241 snapshot.
- [ ] Re-run the old `update-results.py --check` and `check-claims.py`. The README stamp returns to the dated form on the next regeneration.
- [ ] Keep `research/results.d/` in history only (remove it in the revert commit) so no two sources of truth exist.

## Limits

- Values are still not matched to sources (unchanged from #29). `check-ledger-diff` freezes metric **identity** (name, commit, source) and the evidence prefix. A prior metric's value or prose can still change and is left to review.
- A `_head.yaml` change is refused unless `--allow-head` is passed after review. The flag relaxes only that rule.
- The merge-ref CI job was exercised locally (merge_sim.sh, moving_base.sh), not on GitHub Actions. Its first real run is on this PR.
- The CI frozen-metric step runs the base's own `check-ledger-diff.py` once the base has one. In this migration the base has none, so the PR's copy bootstraps it against base blobs (independent byte comparison).
