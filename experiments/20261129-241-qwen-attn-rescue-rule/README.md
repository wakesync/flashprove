# 20261129-241-qwen-attn-rescue-rule

Issue #241: which single scale rule would fix the three attention layers (31, 35, 39) that miss the per-head fidelity bar under upstream's integer attention on Qwen3.8-27B, chosen only from in-sample evidence and written down with its exact admission arithmetic.

## What this directory is, in plain language

- **A rule on paper** (`RULE.md`): one extra bit on the value cell, q and k at the narrow 1,665 clamp, a headroom margin on every exponent. It was selected by a procedure registered before any number was computed (`PREREG.md`), from PR #178's committed in-sample records.
- **Exact arithmetic** (`n4_arith.py`, tested): at head size 256 the no-overflow checks pass for all 182 shapes at the largest admitted C. A2 is partly met: the kFD occupancy and C policy rows were checked at (lt, S) = (10, 12), not at the other 181 shapes.
- **The text of the one run that would test it** (`FUTURE-PREREG.md`).
- **What it is not.** Nothing here proves anything, and the verifier recomputes nothing here: no proof, no verifier, prover or parameter-file change. **The rule has not been run on any model.** No fidelity number exists for it. Read `RESULTS.md` sections 5, 6 and 9 before quoting B PASS (prediction only): layer 23 exceeds the value margin but fits the clamp, a known miss as registered in step 5. Only the headroom computation for this finding was post hoc. A run on PR #206's prompts cannot test the margin.

## Files

| file | what |
|---|---|
| `PREREG.md` | registration (first commit, alone) and amendments A1 through A4 |
| `RULE.md` | the rule: integer definition, frozen exponent table, admission arithmetic, what would change for the verifier, the alternative |
| `FUTURE-PREREG.md` | draft registration text for the one run that would test the rule |
| `RESULTS.md` | verdict per registered item, the description of the failing layers, the prediction, the headroom finding, what is not established |
| `ENV.json` | commits, toolchain, hardware, input hashes |
| `n4_arith.py`, `test_n4_arith.py` | exact integer arithmetic for the attention conditions (issue milestone item 4) and its 29 tests |
| `describe.py`, `test_describe.py` | D1, D2, D3, the decision procedure, the rule table, the prediction; 18 tests on synthetic records only |
| `headroom.py` | post hoc (A2): the headroom the rule really leaves per layer and tensor |
| `implied_clamps.py` | post hoc (A3): whether the rule's clamp count on PR #206's prompts is already implied |
| `runs/` | one output file per run, each written once with its UTC start time |

## Reproduce every number

From the repository root. Python 3 standard library only; small scripts on committed JSON (not timed). The scripts refuse to overwrite an existing output, so write to a new directory (here `OUT`, any empty directory outside the repository) and compare with `runs/`; only the `t_start` field differs. The exact command lines of the first three registered runs were not recorded when they were made; these are the commands the scripts' own usage text gives.

```
E=experiments/20261129-241-qwen-attn-rescue-rule
python3 $E/test_n4_arith.py $OUT/unit-tests-n4.json
python3 $E/test_describe.py $OUT/unit-tests-describe.json
python3 $E/n4_arith.py report $OUT/n4-report.json
python3 $E/describe.py run experiments/20261113-176-qwen-int-attn/runs experiments/20261114-204-int-attn-heldout/runs/locations.json $OUT/describe.json
python3 $E/headroom.py experiments/20261113-176-qwen-int-attn/runs experiments/20261114-204-int-attn-heldout/runs/locations.json $E/runs/describe.json $OUT/headroom.json
python3 $E/implied_clamps.py experiments/20261113-176-qwen-int-attn/runs experiments/20261114-204-int-attn-heldout/runs/locations.json $E/runs/describe.json $OUT/implied-clamps.json
```

Inputs read (all on main, none modified): PR #178's `runs/layers.jsonl`, `runs/cells.jsonl`, `runs/prompt-rows.jsonl`; PR #206's `runs/locations.json` (only its five reported clamp locations).

## Where each number in the write-up lives

| number | file and key |
|---|---|
| decision, one-bit ratios, margins | `runs/describe.json`: `decision`, `D2_summary`, `D3`, `margins` |
| per-layer description | `runs/describe.json`: `D1`, `D2` |
| rule exponents | `runs/describe.json`: `rule.exponents` (`narrow-1665` is the rule; `wide33` is a second table) |
| predictions and the verdict of B | `runs/describe.json`: `prediction`, `B` |
| condition tables, largest clamps | `runs/n4-report.json`: `layouts`, `max_qk_clamp_n4`, `max_v_clamp_n6`, `n6_left`, `site_o`, `fc_row_max` |
| headroom, seen overshoots | `runs/headroom.json` |
| implied clamp count | `runs/implied-clamps.json` |

## Limits, stated once more

Counted and predicted, not built and not measured. Passing the evaluated arithmetic checks is not admission: Qwen's attention is still refused elsewhere (dq != d, partial rotary, theta0, dh > 128). The prediction for layers 31, 35 and 39 is an extrapolation from other layers. The full list is `RESULTS.md` section 9.
