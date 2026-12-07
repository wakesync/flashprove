# PREREG: split the results ledger into one file per claim (issue #290, option A)

Issue: #290. UTC: 2026-12-07. Class A infrastructure migration: scripts, inventory checks and CI. No model operator, no weights, no GPU, no spend. This migration adds **no scientific row**.

This file is committed alone, before any generator, checker, fragment or fixture code exists on the branch.

## Base

Base main: `91ea6241fc7275968a2de1f954615e04ec940e94` (merge of PR #288; PRs #245 and #234 are ancestors of it). Every parity statement below is against the Git blobs at this commit, not the working tree. If `origin/main` moves before merge, parity is rechecked against the actual merge tree before merging (step 6 of the checklist in RESULTS.md); a snapshot taken at this base is not accepted for a different base.

Frozen blob hashes at the base (SHA-256 of the exact blob bytes, `git show <base>:<path>`):

| path | bytes | SHA-256 |
|---|---|---|
| `research/results.yaml` | 852785 | `0b68d5f615dbe10563faaf6b2ebe6c3cb78dc3fec0bd63e55d982481d7c76a8e` |
| `CLAIMS.md` | 127941 | `654f566dec1f46f98c6c78e7464a10808a918a6d9927d1920f4cf5e65bb3917c` |
| `README.md` | 148125 | `26ceda02d64e4b6a851182a1dd0e012a388d6844cd086b480f07a3e41c1cba84` |

Structure of the base `research/results.yaml` (read before registration, the only reading done): lines 1 to 78 are the header (comments, `schema_version`, `hardware`, ending with the line `results:`); 93 rows follow, each starting with a line `  - id: <id>` and every other non-empty row line starting with four spaces; there are no whitespace-only lines, no tabs, no CR bytes. Every row is followed by exactly one empty line **except** `client-envelope-9` and `qwen-served-refusal-target` (no blank line after them) and the last row, `inkling-agreeing-expert-error`, which ends the file with one newline. These two exceptions are preserved, not normalized away.

## Frozen legacy rows and metric identities

93 rows, 1365 metrics. Metric identity = the ordered list of `[name, commit, source]` of every metric of the row. Column `identity SHA-256` is SHA-256 of `json.dumps(list_of_[name,commit,source], separators=(",", ":"), ensure_ascii=False)` encoded UTF-8. Aggregate identity digest over all rows, in order, of `id + "\n" + that JSON + "\n"`: `aa02dedd72e2b2a2c3b5d91e6d723e36ff4bc20d533c8ea701e10fb1d73fcd4a`.

The legacy fragment for row number NNN below is `research/results.d/aNNN-<id>.yaml`.

| # | id | pr | metrics | identity SHA-256 |
|---|---|---|---|---|
| 001 | `cpu-reader-dense-table-parity` | 184 | 2 | `f7af239eba0e0d752d780c336084ac96ed61a8c963f6fda5b8dfd45a04b4a053` |
| 002 | `cpu-reproduction` | null | 5 | `31c710c27698647c932cba9246fb236f19ca3d376b7ac5550f35d20245e00c8d` |
| 003 | `cpu-full-suite` | 31 | 6 | `f8084f32ae3a6b36bab5e5ba62be2823d88642f91901ba12b054e9b8957896f9` |
| 004 | `cpu-verifier-baseline` | 18 | 2 | `737fac5e96b5c0ee404715227df412cf87498d88661495c03965efe8d24eeba7` |
| 005 | `cpu-accounting-reuse` | 18 | 2 | `cf994b7708c5040eb96727409c2d5be98162795b0b13b30fb9899733ea127c2e` |
| 006 | `gpu-small-proof` | 23 | 8 | `2548aa10a738173eac54efd41a79615079816d9bdf0bbd653609f80ef0bac411` |
| 007 | `gpu-replication-1` | 26 | 7 | `09d6a80e95ee82aa103a33aeb777de6a2206237ec9bc3a955b2994fd5a87baea` |
| 008 | `cpu-verifier-inline-limbs` | 27 | 9 | `a2268619a78a92e2579e20f433df15d597601890a25e5d545b2e1e9afbd0f0af` |
| 009 | `kda-fixedpoint-slice` | 19 | 4 | `a254be5c2e2a41e3eea4fc357f6571e6842175e74d9ab028fce95ce822b3910d` |
| 010 | `operator-adoption` | 20 | 5 | `2d5764bbe43479ca7bc4d9c3004df3e48b642abf5373f1fa39d972c2d51cf013` |
| 011 | `host-path-redaction` | 21 | 0 | `4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945` |
| 012 | `clipped-gap-rejection` | 45 | 7 | `e0b2d80b6703231799e4cf107fe7ae4e013dfc452b56bda50c5c6075053ab6f6` |
| 013 | `fiat-shamir-binding` | 41 | 5 | `873d90c6d73823e7474fc85570c12bb4b853a213a88349b933d3d7e7060ae731` |
| 014 | `qwen38-27b-port-feasibility` | 28 | 6 | `489a1f1420e46d41edbac765fb49980c72ccb93f8cfe4f6b1d54ca9079115982` |
| 015 | `cpu-commit-profile` | 40 | 2 | `0ac7d2cc15acb8f28d4d79988608d09616fcbf2109d3c0da4cf5eb957caceda7` |
| 016 | `model-identity-steering` | 46 | 2 | `ab37dd6fe2afd7987af2beb688a655294607164dff83da9b4fa0a625c76930ee` |
| 017 | `steering-real-proofs` | 50 | 8 | `faca1692bbfd83474a592c3c22971b3ee541fa892247a317bbeb10f9b9087ff6` |
| 018 | `qwen-deltanet-m1` | 47 | 8 | `8fa554a4090e361c7343579161b81ba4fa6cbbdd1cb1be2f34b86172537a6cf4` |
| 019 | `qwen-deltanet-m1b-lookup` | 63 | 6 | `dd387786f09df6cd943f4b8918cf68f45b7e0556b86f9ac3fe7667fa8269ddc3` |
| 020 | `qwen-deltanet-m2-design` | 66 | 6 | `ef2ff60fae6177c6cf60bb3128c2b6bd4b2a84efd5499f59db492ba6969f6bd3` |
| 021 | `qwen-deltanet-two-lookup-build` | 73 | 20 | `e75233d5f777bdde56846e82d7408e0233fa8d53371c99dcb61e7bccc85750df` |
| 022 | `qwen-state-commit` | 71 | 75 | `2cd103e9f5ff7b550a7858c02d86aa0728086ec682ad8f5537f9c10f0777be55` |
| 023 | `sb-unique-floor` | 114 | 18 | `fd1a8bf640cca03c6fb648d5b725921e1206c1ea1501e6b943f3b0bff45333f1` |
| 024 | `swap-at-verifier` | 51 | 10 | `410ea0992f214ef558466a887021e38fe5d4b7f4f92cc228337145f0307a6814` |
| 025 | `qwen-m3-design` | null | 7 | `4192a6320b90a7d490807218def00c402211c4f610dbdaeabebde73edbd06dee` |
| 026 | `signed-manifest` | 59 | 6 | `8c951b4aade9082641c8d2ea1c8ded495be89838b4f5f8dc3c0db1023d8bbcd0` |
| 027 | `qwen-real-weights-layer0` | 68 | 13 | `73d2d6eb1eb49ea03be5ac350c12a2d0d961c9649d902537866bab583dac8e9d` |
| 028 | `qwen-served-reply-agreement` | 133 | 6 | `f6a7b658d063a1fc72048cddd78dd96df01e811be52032f4fd84c1625a6699fd` |
| 029 | `qwen-deltanet-decay-tables` | 146 | 10 | `86ca18b63000463b3c3816f3e7a39a208ae42082a4ee3c8f5d1ac05fdbcb2a46` |
| 030 | `qwen-deltanet-decay-tables-r2` | 159 | 16 | `4f15bba1d1d3f80123202cb0495621bc03cd330722234900b2ec310f960eceeb` |
| 031 | `qwen-decay-e2e` | 174 | 1 | `f4e8a3a7847737bbf4bfecdc515625bc7d5c8235abc7c70ae9d2627415419d08` |
| 032 | `qwen-e2e-agreement` | 124 | 12 | `e4895fe22182f0566b65f69ce3c8554cb877bbe9ab6296bc826a65ff94b18a90` |
| 033 | `qwen-int-mlp-e2e` | 138 | 4 | `7b26f12d3e89cb0ef13201439d4fa9bf151d37d7ea4544bbf886e84d7f195348` |
| 034 | `qwen-norm-class-148` | 152 | 9 | `f1268e8d71c972fb09becfbe32060e11d568a36cd0fd1b0f6d38c0cbe78e7279` |
| 035 | `qwen-q1-deep-fidelity` | 88 | 12 | `6095370ca8362b4fb99dcffb6de299bc32cc110136c4551349d9d8eb6d8a5311` |
| 036 | `qwen-norm-scaling-layer0` | 74 | 35 | `cac20129d43d06a26ef72daff2f1c7f1c81b4180603a577c5b2064f3aebdca55` |
| 037 | `qwen-weight-binding-q2` | 87 | 6 | `8be1a05b6c0eb98f9cfff9cccc044fa89b59d0c9c179d6ae19b3b1b94c323886` |
| 038 | `qwen-weight-binding-conversion-id` | 100 | 6 | `dfd017a0449cae865924201060a6b278a0b0a97c044413b5dfd85334e7b66185` |
| 039 | `qwen-weight-binding-leaf-v2` | 151 | 8 | `c7200228529d1c3f92b245d8df61682af1503807a190a1b56dd706926a35b185` |
| 040 | `glm-kda-model-scale` | 42 | 20 | `21167f1a77d49e6753075867a23072523d1ce2c9cf9e21868ed7838edeae2208` |
| 041 | `h200-memory-lever` | 44 | 14 | `976618bfdf5fdf8313f9ae1c8bc96bb6b69b9d58e145097f30664e0318755626` |
| 042 | `open-studies` | null | 0 | `4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945` |
| 043 | `qwen-bounded-operators-1109` | 67 | 208 | `f7e10169c193ff95e695f3ed3199c02c0133ce62373e172f8f54145e65a46b43` |
| 044 | `sampled-audit-coverage-q4` | 84 | 91 | `9c1f547192d0e52aa4debe4eef824673b5693b3c3fc046387016dffc54d51d88` |
| 045 | `coverage-inventory-6` | 97 | 7 | `0ad8c834180ddf0fc4b06165643957e62db65b2281f9b27dea54a58b0b053b01` |
| 046 | `qwen-joint-handoff` | 98 | 45 | `00b594031e5a2367a99dc7f2e4b671d5d55f3769fd719db52c573a009154c584` |
| 047 | `qwen-hidden-root-handoff` | 123 | 35 | `24fbd9b48eae2382e444c35b6b51817c9863f06d7c497860d3375e24b9151001` |
| 048 | `qwen-conv-history-binding` | 101 | 16 | `dd51eebe649cc1372a605906388dff041258ee6d2e49b26111004384892111eb` |
| 049 | `substitution-suite-6` | 108 | 6 | `fc1c313ad41039d1ff5dd6569a60b48ab981e2a1882cd190503d59b885ef3740` |
| 050 | `cpu-phase-cost-7` | 106 | 15 | `fc1b34f2d5c9e8ed48f156fcaa2fb0e9a35890c6ac16433bb489e2c02734de44` |
| 051 | `ref-divergence-ops` | 110 | 17 | `1ad06803b7234bf44157afdbe1037a017460a9bed815ff43be3ec3202731adbd` |
| 052 | `qwen-qk-rmsnorm` | 109 | 32 | `d8ff633bc3e509d2a7ede1c9a0405782ca37bbfd281295d7f1c2e89e0ead3e9c` |
| 053 | `fs-grinding-weakest-round-95` | 113 | 9 | `3095ca5a38ca17c201054f73fa466c834c72811875b59bd8692598800803a682` |
| 054 | `qwen-ops-followups-94` | 115 | 20 | `08ec1e6e2fa66680d546f6186ef2bd99ae5edcd6a0b2c2d831f63cbff5fdcdac` |
| 055 | `keyfile-tensor-binding-36` | 121 | 93 | `3db4f52dc9759c0de7a471045994b0c2d68f0636922290b5b588f6c8fb8e2e60` |
| 056 | `client-envelope-9` | 122 | 21 | `34fd1acecdbadbf7faaed3f967e07ffd57582e224699a49d3c2302bd4f4a9fc9` |
| 057 | `plain-inference-baseline-7` | 137 | 13 | `03a4293cc0e9e7b817417b870f08d4c92e6defa98aafc2fd6550e16dc39d7018` |
| 058 | `qwen-u1-margin` | 139 | 5 | `b770fad780e6c4f2392188c5c66f05a8d98fb157fb37683a597830779430daab` |
| 059 | `dense-standard-form-135` | 145 | 4 | `2ff69fd3a3f8853a67f7baa101bd90569bf10625e47908ac3d5fe603d40fe51f` |
| 060 | `dense-table-digests-156` | 158 | 6 | `f42907d91c644e6b77e396f0419adf0bc5aeb5a75859e880b2daf4f153686b6e` |
| 061 | `qwen-u1-margin-full` | 162 | 9 | `6126dc3a6ee43b0b3f55fdd92e4d5fb07d2d57a86d2092fef6cf4c031024b422` |
| 062 | `qwen-int-mlp-e2e-resume-l30` | 167 | 3 | `139829922ca9e961cbb1cf429e29a986edc9bd7a204efec1605eee60008ffd89` |
| 063 | `qwen-int-mlp-e2e-resume-abl-bar` | 173 | 8 | `6b767e4b9349dd3233bc38187b4703983338840262b5de0b2937460ceefce913` |
| 064 | `qwen-int-attn-176` | 178 | 6 | `f096345940e922a9940b7bb05a2db792557f9eb60259365c6c1b3a6e64660818` |
| 065 | `qwen-served-refusal-target` | 179 | 5 | `504ccd5adf989fac351c32b01a1cf11d6b6184a99f318c8178d7dcf89f4323b5` |
| 066 | `independent-e2e-aggregation-181` | 186 | 16 | `9b61249ce3c4d19f980da7b5229c817e7cfa61f44268dbd50a15d8e392028cf5` |
| 067 | `leaf-v2-missing-metadata-boundary` | 191 | 36 | `158c1bb35446f139efbb4d7dae7f2486b1d783dffd5cda663c8bc11c81eae14f` |
| 068 | `qwen-mlp-stage-attribution-201` | 202 | 19 | `412bc4c59874a032effd5081ed2f220352287efb4387de46925864b17b60a154` |
| 069 | `dq-ne-d-verifier-admission` | 199 | 11 | `6e85543f93be0f0efba0711ae3cb7d817f917d6e48745b96c0afcc6eacbab797` |
| 070 | `qwen-int-attn-heldout-204` | 206 | 6 | `91912faae282d3d42d9a1cabc09c840f6c1fec04c2aec2243420ccc2caa0dfc9` |
| 071 | `moe-at-layer-ne-212` | 216 | 4 | `10b88e44cc46dd88b1b84502042ad8d4b6aace051d5a10f90d47494b389008f1` |
| 072 | `sampling-worksheet-211` | 220 | 11 | `1f65fc46554ecdd07f833673eae6b9771a87585b4eb4aab789e24f3d0fedc938` |
| 073 | `qwen-m3a1-weight-side` | 231 | 7 | `cb6d472a906f2a37f62e7c9ced2a7d7e7df6793ac8d5c08dd9d030c6d4d27b5f` |
| 074 | `inkling-layer0-mlp-fidelity-228` | 230 | 4 | `3a74da1858244cd68ec858fe2cc0a27c8d51f66e030c372edc602c61b300f81a` |
| 075 | `qwen-silu-step-vs-clip-221` | 224 | 16 | `42356777d494b2900b31cfe95f318b3d4d4cae3929192c206fbfddc470093059` |
| 076 | `qwen-weight-cell-classes-239` | 243 | 6 | `d8fd4c93f699b228152b4c81c57870a15bcbd39ab23dfeaa40cf06e54b8bb9a7` |
| 077 | `qwen-silu-stage-repairs-222` | 235 | 7 | `b02c24def4ac66849f072f2030fde9a1cee0581b28d08147e18c4cd0b8587398` |
| 078 | `qwen-attn-rescue-rule-241` | 246 | 9 | `3d34dade28b174b936430c35f680904f1c6ea29c7cea0cbb212be39b3a32b6f9` |
| 079 | `qwen-m3a1-inproj` | 242 | 8 | `a205113a81a24bf928eb05670ffd2e1616358d566ad4a0a7bade06eec68b9ab5` |
| 080 | `qwen-packed-trace-ref-240` | 247 | 4 | `0a08d2210f2b17f60b658910dc1a01bf9250fb01d592864e3e147cebd25aa23e` |
| 081 | `inkling-router-254` | 256 | 18 | `d3556f73a964ac0fe924c12e2ba4887c018b464b4a21eb036046c026969ab909` |
| 082 | `inkling-text-contract-fixtures-253` | 258 | 3 | `5186e94b8252e49c7d61123c99e0d70fcbf4bdad58f0dd13426fabafe383ab31` |
| 083 | `qwen-m3a1-layer17-238` | 244 | 6 | `200f851518eba42c71545dfdb5729292518e8d166683fc6386d6b9ce5df71532` |
| 084 | `qwen-m3a1w-wf-head-table` | 245 | 13 | `b5e94764fbb1d1cfca12e0ac4be1e01131765efe44db1b8e51bd6ff616a3e588` |
| 085 | `fold-constants-214` | 234 | 2 | `0746006969f97462755d1bcb26edf9290c8af7be93ff71ac6de06327673deb34` |
| 086 | `qwen-gain-first` | 266 | 2 | `5258764604818e700d059db4c8e19c274a51e63f70f3605474869cddd5fcd5c1` |
| 087 | `sink-denominator` | 268 | 6 | `52e5873bde833e16639939afec479c162a3749958e9908b0d87df898b596ff08` |
| 088 | `inkling-router-input` | 267 | 18 | `66ddfb0ddf0363ac23ce8c97d4c3472bd4c9101c128849680e3cdaa92c13af15` |
| 089 | `prefix-index-support` | 271 | 4 | `1379c8074fd408735a185f77cf0fcc9295485caa7c4857e07a0bdb47109a3533` |
| 090 | `qwen-rounding-attribution` | 276 | 2 | `289028991bc1f10c52984385075b9c137441f98b7d1ec8120aa276479c08ad9c` |
| 091 | `expert-asymmetric-cap` | 275 | 6 | `4779872b84dc9c12edcc98943192999064072454eb898c6d629aad6379a05d48` |
| 092 | `sink-exp21` | 279 | 7 | `823a20264f5d5fa8fbc1df207359ef4492daf519080f29e54e0bccfe4b5bedcb` |
| 093 | `inkling-agreeing-expert-error` | 282 | 32 | `35d48bdf76e301e54512b1d5db9821b7cd714feb7bf38df67886940be86253b6` |

## Fragment layout (option A)

- `research/results.d/` is canonical. `research/results.yaml`, `CLAIMS.md` and `README.md` stay committed on main and are generated from it.
- `research/results.d/_head.yaml` = the base header bytes, lines 1 to 78 verbatim (ends with `results:` and a newline). It owns `schema_version` and `hardware`.
- One mapping per file. A row slice is the bytes from its `  - id:` line up to (not including) the next row's `  - id:` line or end of file, so it carries its own trailing separator (or none). The fragment is the slice with the first line's leading `  - ` removed and four leading spaces removed from every other non-empty line. Empty lines stay empty. Re-indenting is the exact inverse.
- Legacy rows: `a<NNN>-<id>.yaml`, NNN the 1-based legacy position, zero padded to three digits. New rows: `p<NNNNN>-<id>.yaml`, NNNNN the PR number zero padded to five digits, `<id>` equal to the mapping's `id`, and the mapping's `pr` equal to that number. Null `pr` only on an `a*` row. A new `a*` row is refused.
- Order: filenames sorted by Unicode code point. A `p*` fragment must end with exactly one newline; the generator puts exactly one empty line before each `p*` fragment if the text so far does not already end in an empty line. Legacy fragments are concatenated verbatim, so the two missing separators stay missing.

## The two permitted presentation changes (frozen)

1. **Generated-file banner on `research/results.yaml`.** In normal mode the generated file is exactly this one line plus a newline, followed by the parity bytes:
   `# GENERATED FILE: rendered by scripts/update-results.py from research/results.d/ (one file per result); do not edit by hand.`
2. **README stamp line.** The single line matching `^_Last regenerated .*_$` inside the results markers becomes exactly
   `` _Last regenerated from `research/results.d/`, ledger digest `sha256:<HEX>` (flashprove-ledger-v1)._ ``
   where `<HEX>` is SHA-256 of the encoding `b"flashprove-ledger-v1\n"` followed, for `_head.yaml` and then every `a*`/`p*` fragment in code-point filename order, by `utf8(filename) + b"\n" + ascii(decimal byte length) + b"\n" + bytes`. Filenames cannot contain a newline (they match the patterns above), so the encoding is unambiguous. No clock, branch tip or merge base enters it.

Nothing else may change: `CLAIMS.md` byte-identical including its final newline; `README.md` byte-identical outside that one line; `research/results.yaml` byte-identical after the banner line.

## Parity proof required (all must hold, else FAIL)

- P-A: re-indented legacy fragments concatenated after `_head.yaml` (no banner) equal the base `research/results.yaml` blob byte for byte; equal SHA-256. On failure name the first differing byte offset and row.
- P-B: every fragment parsed alone equals the base row mapping (`yaml.safe_load` equality, 93 of 93), and its filename, id and order match the table above.
- P-C: normal render: generated `research/results.yaml` equals banner line + base blob; `CLAIMS.md` equals the base blob; `README.md` equals the base blob with exactly the stamp line replaced (one line differs; diff printed).
- P-D: five shuffled directory enumerations (seeds 1 to 5) give the same digest and the same three output byte strings.

## Registered fixtures (before implementation)

Positive:
- F+1 two simulated PR fragments `p00901-fixture-alpha.yaml` and `p00902-fixture-beta.yaml` (valid rows) applied in order alpha then beta and beta then alpha: both validate, both rows survive in all three aggregates, the three outputs are byte-identical between orders.
- F+2 the migration tree itself passes `update-results.py --check`, `check-claims.py`, `check-ledger-diff.py` (bootstrap mode against the base blobs) and the inventory checks.
- F+3 an inventory row `OP-R-<dir>` whose first site is under `research/operators/<dir>/` passes.

Negative (each must be refused, with the offending file/row named):
- F-1 duplicate ID in otherwise valid files (`p00901-dup.yaml`, `p00903-dup.yaml`, id `dup` with pr matching each).
- F-2 deletion of a prior row (one `a*` file removed).
- F-3 rename of a prior row's file (same content, different name).
- F-4 changed evidence: a prior metric's `commit` changed to another valid ancestor commit; separately its `source` changed; separately its `name` changed; separately a metric removed.
- F-5 stale render with an invalid source: an invalid fragment plus stale aggregates must exit as a validation failure, distinct from the exit of a pure render lag (valid source, stale aggregates).
- F-6 filename/PR mismatch, filename/ID mismatch, null PR on a `p*` row, a new `a*` row, an unknown file in `results.d/`.
- F-7 parity: a lost separator (blank line removed after row 001) and a normalized exception (blank line added after `client-envelope-9`) must each fail P-A with an offset.
- F-8 inventory: a new numeric research ID (e.g. `OP-R24`) and an `OP-R-<dir>` row whose first site names another directory.

## Inventory rule

Existing inventory row IDs are frozen as they are at the base; none is renumbered. A new numeric ID is refused. A new research operator row uses `OP-R-<operator dir name>` and its first site's file is under `research/operators/<that dir>/`. Obligation membership (G-OB1..3) unchanged.

## Stop rules

A lost separator, changed evidence pointer, nondeterministic order, false acceptance in a negative fixture, or a byte difference outside the two presentation changes fails the migration: name the first file/offset or row, stop, do not activate. Running out of time is an incomplete migration, not a pass by parsed equivalence. Resources: CPU only, at most 2 cores, 1 GB RAM, 0.3 GB temporary disk outside the repository.
