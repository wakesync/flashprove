# inkling_contract: Inkling 2 Mini text contract v1 and CPU fixtures (issue #253)

What this is: a written contract (`contract.py`, frozen in `experiments/20261202-253-inkling-contract/PREREG.md`) for one Inkling 2 Mini text request at two pinned Hub revisions, plus seven tiny synthetic fixtures. Of the 131 sites, 88 compare against a separate plain-Python reader (`oracle.py`) written by the same author, 34 check one reader against itself (25) or a literal (9), and 9 use the shared tokenizer (`text.py`). The oracle and candidate share `contract.py` and `fixtures.py`. The oracle's row labels follow the llama.cpp converter and consumer at `4c734444`, read as text. The candidate imports #230's `Experts.get`, `rn32_gain` and `inkcore` helpers; the arm and router glue is retyped. F4/F5 use new NumPy readers informed by transformers PR 51050 at `6173a2f6`.

Six controls, 30 checks, 18 of them the stale-cache control. The stale-history half is true by construction when the flag seeds the second request with non-empty state; its numeric output is compared separately. The gate/up control detects an exchange relative to the chosen label, not a label wrong in both outside readings. Lowest-index router ties and the generation prefix are our choices.

What it is not: no proof, no relation, no verifier, no model port, no real weight bytes. It enforces nothing and constrains no prover (see `research/coverage/inventory.yaml`, `excluded`). The native activation quantisation of the checkpoint (per-token NVFP4 activations in layers 0-19, MXFP8 in 20-23) is not implemented. The oracle's row labels come from a second external implementation, not from a publisher trace.

Files:
- `contract.py`: constants of `inkling2-mini-text-contract/v1`.
- `fixtures.py`: fixture inputs (fixed LCG, `variant` 0 = registered, 1 = debug). No expected values.
- `oracle.py`: expected values. Imports nothing from #230 and nothing from `candidate.py`.
- `candidate.py`: imported #230 helpers, local arm/router glue and NumPy readers; flags for the registered controls.
- `text.py`: F0 rendering and token IDs.

Reproduce (numpy 2.3.5 and tokenizers 0.22.1 in a venv; no torch, no transformers):
1. Put the 7 pinned files of each revision (`contract.PINNED_FILES`) into `<hub>/stock/` and `<hub>/edit/` and check their SHA-256 against `experiments/20261202-253-inkling-contract/pinned-inputs.json` (the 14 values from `runs/summary.json`, `expected_values.F0_pinned_file_sha256`).
2. `python experiments/20261202-253-inkling-contract/run.py 0 <hub> <out.json>` in five separate processes, writing `run-1.json` through `run-5.json` in a new directory (refuses to overwrite).
3. `python experiments/20261202-253-inkling-contract/summarise.py <new directory>` writes `summary-v2.json` there. A per-run comparison PASS does not certify the registered five-run set. Run `python experiments/20261202-253-inkling-contract/test_summarise.py` to exercise the verifier.
4. From the experiment directory, `python traces.py check runs/post-review-trace.json` checks all saved site pairs against run 1. `python traces.py export <hub> <new-file>` recreates the post-review artifact without overwriting it. In its F5 traces one toy scalar stands in for both KV and convolution history.
