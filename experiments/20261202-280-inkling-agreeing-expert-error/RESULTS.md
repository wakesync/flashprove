# HOLDS (PASS): the expert-input step clears half on each of the four frozen Inkling layer-0 prompts

HOLDS: the expert-input step exceeds the registered 0.5 median on each of the four frozen prompts only (p02-ordinary-paragraph 0.7291; h02 0.7391; h07 0.7454; h08 0.7501). Inkling layer 0 only, one fixed substitution order. A signed projection can be negative or exceed one; not a causal fraction, not a repair. Five deterministic runs, not independent samples. Measured, unreplicated. The smallest prompt median is p02. No other individual step meets the same bar on all four.

## Measured shares by prompt

| Prompt | Tokens | Weighting | Down | Activation | Projection | Expert input | Matrix sum | Error median | Error max |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| p02-ordinary-paragraph | 109 | 0.00395881 | 0.00954482 | 0.14021348 | 0.11304482 | 0.72913643 | 0.12168578 | 0.01004932 | 0.01327028 |
| h02 | 17 | 0.00184275 | 0.00867021 | 0.12498550 | 0.12078624 | 0.73909676 | 0.12690959 | 0.01069238 | 0.01268686 |
| h07 | 16 | 0.00337100 | 0.01003224 | 0.12790513 | 0.11382521 | 0.74538386 | 0.12382605 | 0.01010968 | 0.01194197 |
| h08 | 9 | 0.00410450 | 0.01123924 | 0.12708841 | 0.11107902 | 0.75014307 | 0.12062027 | 0.01040987 | 0.01223241 |

Source: `runs/summary.json` (`prompts`, `verdict`, `other_common_stages`), from `runs/path-1.json` through `runs/path-5.json`. Entries are rounded for display; decisions use the unrounded medians. Error median and max are token relative L2 norms. Each remaining numeric column after Tokens is dimensionless. Matrix sum means add down and projection **for each token** before taking the median. No positions were removed; each prompt has zero exact-zero errors. The rows are not pooled and their separate medians need not sum to one.

## Registered checks

- **Inputs PASS** (`runs/inputs.json`): SHA-256 verified in place for the 655,588,670-byte base. All 94 missing rows returned the exact requested ranges (433,152 bytes). No base download or new copy. Private input view and frozen operands removed after use.
- **Baseline PASS** (`runs/baseline.json`; compare `../20261202-262-inkling-router-input/runs/candidate-1.json` and its `RESULTS.md`, Deviation). The unchanged #267 candidate and float reference reproduced every recorded endpoint, choice, and integer/table hash and all mismatch positions: 26/2426 original and 2/199 held-out. #267 stopped at an erroneous expert midpoint fixture; its registration had no resumption rule. Its coordinator authorised the corrected expectation and continuation outside that registration. At each of these four prompts there were zero differing top-eight sets, yet the token-error median exceeded 0.01. No reselection.
- **Signed control PASS** (`runs/fixtures.json`): the genuine scalar path closed at one; reversing its second share gave two and was rejected by the same closure predicate.
- **Endpoint, closure, original ratios PASS** (`runs/path-1.json` through `runs/path-5.json`, `stages.py`): reconstructed integer output matched Y0 exactly, Y5 met scaled L2 tolerance 1e-12, and every nonzero-error token closed within 1e-8. Recomputed original token-ratio medians and maxima matched the historical values exactly; the ratios themselves are retained as hashes, not raw vectors. Each prompt receipt includes hashes of all six path vectors, independent reference, ratios, sorted IDs, float weights, shares and per-token combined diagnostic.
- **Five fresh processes PASS** (`runs/summary.json`): all per-prompt result records and hashes match. For every displayed statistic the across-run median, minimum and maximum coincide at its unrounded value; sample SD is zero. This measures determinism on the registered positions, not sampling uncertainty.
- **Hypothesis PASS** (`runs/summary.json`): all four expert-input medians reached 0.5 in all five runs.

## NOT established

The change from six-fractional-bit expert input to its float64 precursor was tested only as the last step, with the other four substitutions retained. Its signed share is not an order-free causal fraction of squared error. No change was made to the candidate: these observations neither repair it nor establish a magnitude of improvement from changing its input in isolation. No new prompt, native activation-quantized fidelity, other layer, proof or model-wide claim. No independent replication. No amendments or continuations for this experiment.
