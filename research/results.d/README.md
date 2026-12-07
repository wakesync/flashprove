# research/results.d: the results ledger, one file per result

This directory is the source of truth for the results ledger (issue #290). `research/results.yaml`,
`CLAIMS.md` and the README results block are generated from it by `scripts/update-results.py` and stay
committed on `main`. Do not edit them by hand.

- `_head.yaml`: header comments (the schema), `schema_version` and `hardware`. It ends with `results:`.
- `a<NNN>-<id>.yaml`: a legacy row, NNN its position in the ledger at the migration base
  (`91ea6241`). These 93 files are frozen in name, id, evidence and metric identity; two of them
  (`client-envelope-9`, `qwen-served-refusal-target`) have no trailing blank line, as in the original
  file. Do not "fix" that: it would change the aggregate bytes.
- `p<NNNNN>-<id>.yaml`: a row added by PR NNNNN (five digits, zero padded). The mapping's `id` equals
  `<id>` and its `pr` equals NNNNN. Write the mapping at column 0, end it with one newline.

A result PR adds its own `p*` file and nothing else in the ledger. Check it with:

```sh
python3 scripts/update-results.py --check   # exit 1: invalid source; exit 3: valid, aggregates stale
python3 scripts/check-claims.py
python3 scripts/check-ledger-diff.py        # prior rows kept, prior metric identities unchanged
```

`python3 scripts/update-results.py` regenerates the three aggregates; once the publishing job is
switched over (see `experiments/20261207-290-ledger-row-migration/RESULTS.md`), it does that on main.
