# inkling_contract: Inkling 2 Mini text contract v1 and CPU fixtures (issue #253)

What this is: a written contract (`contract.py`, frozen in `experiments/20261202-253-inkling-contract/PREREG.md`) for one Inkling 2 Mini text request at two pinned Hub revisions, plus seven tiny synthetic fixtures. Each fixture's expected values come from `oracle.py` (scalar Python, standard library only, written from the contract text and from the llama.cpp reading at `ggml-org/llama.cpp@4c7344447cb1727f1e2f982febc99a8f88dcb77f`, read as text). The candidate (`candidate.py`) is PR #230's code on main, imported unchanged (`experiments/20261121-228-inkling-layer0-fidelity/inkcore.py`, `run.py`), plus small numpy readers written from the transformers PR 51050 reading at `6173a2f6` for the parts #230 does not cover. `text.py` renders and encodes the request with the pinned `tokenizers` package.

What it is not: no proof, no relation, no verifier, no model port, no real weight bytes. It enforces nothing and constrains no prover (see `research/coverage/inventory.yaml`, `excluded`). The native activation quantisation of the checkpoint (per-token NVFP4 activations in layers 0-19, MXFP8 in 20-23) is not implemented. The oracle's row labels come from a second external implementation, not from a publisher trace.

Files:
- `contract.py`: constants of `inkling2-mini-text-contract/v1`.
- `fixtures.py`: fixture inputs (fixed LCG, `variant` 0 = registered, 1 = debug). No expected values.
- `oracle.py`: expected values. Imports nothing from #230 and nothing from `candidate.py`.
- `candidate.py`: #230 code + numpy readers; flags for the registered controls.
- `text.py`: F0 rendering and token IDs.

Reproduce (numpy 2.3.5 and tokenizers 0.22.1 in a venv; no torch, no transformers):
1. Put the 7 pinned files of each revision (`contract.PINNED_FILES`) into `<hub>/stock/` and `<hub>/edit/` and check their SHA-256 against `experiments/20261202-253-inkling-contract/pinned-inputs.json` (the 14 values from `runs/summary.json`, `expected_values.F0_pinned_file_sha256`).
2. `python experiments/20261202-253-inkling-contract/run.py 0 <hub> <out.json>` in five separate processes, writing `run-1.json` through `run-5.json` in a new directory (refuses to overwrite).
3. `python experiments/20261202-253-inkling-contract/summarise.py <new directory>` writes `summary-v2.json` there. A per-run comparison PASS does not certify the registered five-run set. Run `python experiments/20261202-253-inkling-contract/test_summarise.py` to exercise the verifier.
