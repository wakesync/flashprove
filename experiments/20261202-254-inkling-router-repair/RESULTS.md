# STOP: baseline not reproduced; candidate not tested

The new input loader rejected its own embedding lookup before the baseline could run. This was a loader error, not a discrepancy in the checkpoint, PR #230's arithmetic, or the candidate's output.

| Registered item | Verdict and evidence |
|---|---|
| Header and non-embedding tensor integrity | PASS for this subset only. `runs/original-inputs.json`: 30 cached objects (length prefix, header, 28 tensors), 627,949,256 bytes in total, matched the expected SHA-256s. For each tensor the header shape, dtype and byte range matched the original manifest. Measured, unreplicated. |
| Original embedding binding | STOP. `inputs.py` required exactly one suffix match; there were two: `model.llm.embed.weight` and `model.llm.unembed.weight`. Both end with `embed.weight` and have the same shape and dtype, but different offsets (`ENV.json:stop`). Neither was selected. |
| Decode, tokenization, original baseline A/B | STOP before these stages. No hash or measured error to compare with PR #230. The earlier baseline's numbers are not a replication. |
| Registered router fixtures, original-set and held-out historical B1/B2/B3 | STOP, not run. No prompt errors, set differences or range measurements. |
| **New, stricter per-prompt gates**, both sets; independent candidate hash equality | STOP, not run. No token median, max, flip rate, margin or hash to report. |

## Why the exact name matters

The pinned header, identified by SHA-256 in `runs/original-inputs.json`, has BF16 shape `[201024,2304]` for **both** tensors (`ENV.json`). The input embedding's start in the file is 8 + 148408 + 991392 = 1139808. ID 1 therefore starts at 1144416, the first registered embedding request's start in `../20261121-228-inkling-layer0-fidelity/runs/requests.jsonl`. The output embedding starts elsewhere. A future loader should bind the complete `model.llm.embed.weight` name and check the range against that manifest; taking the first suffix match or filtering by shape would not verify identity. This diagnosis used verified header metadata only. The guard was not changed and the stopped run was not repeated.

## Reproducing the stop

In this experiment directory, `python3 inputs.py original CACHE NEW_DATA NEW_RECEIPT.json`, where `CACHE` has the layout of PR #230's raw cache (`hdr8.bin`, `header.json`, `t/<tensor>.bin`), `NEW_DATA` is outside the checkout and does not already contain `t/`, and the receipt path does not exist. See `runs/original-inputs.json` for digest, URL, range, dtype, shape and timestamps. The old request provenance is in PR #230's `runs/requests.jsonl`. No tokenizer, embedding row or held-out input was read by the stopped run. No new weight requests were made. There is no verifier or proof in this experiment.

## NOT established

Whether a finer router passes or fails on either set is unknown. The stop neither refutes the baseline nor supports integrated CUDA work. It establishes nothing about other layers, native parity, whole replies, proof soundness, or hardware cost. No alternative candidate, rerun or preregistration amendment.
