**FAIL: five of the seven differences fit the registered gate-only explanation; the bar was all seven.** The first counterexample is token 314, channel 37: M2 gives −1435, rounding the gate alone still gives −1435, and rounding the gain alone gives the actual wrong output, −1436. At token 14898, channel 51, either rounding alone gives the actual wrong output. Measured, unreplicated, on the stock layer-0, head-0 fixture only. [Seven sites, exact output labels and first counterexample](runs/run-1.json); [five-run summary](runs/summary.json); [registration](PREREG.md).

### Registered items

- **Input provenance: PASS.** [Fetch receipt](runs/inputs.json) records 13 verified ranges totaling 168,888,768 bytes. [Environment](ENV.json) records the resolved pin, current revision from refs metadata and source digests. Both revisions agreed. No weight file on the default branch was accessed.
- **Baseline: PASS.** [`historical_replay`](runs/run-1.json) matches #266's historical state, pre-norm, M2 output, decoded legacy output, stored gain-first bytes and decoded gain-first hashes at every token. Legacy counts `[24,2,25,18]`, maxima `[10,3,10,9]`; gain-first counts `[2,1,2,2]`, maxima `[3,2,3,1]`; first `(760,113,-3,0)`. These replay the same upstream projection and recurrence. They are not independent weight projections.
- **Hand checks: PASS.** [`controls`](runs/run-1.json) contains the gate-only, no-change and gain-only examples, negative floor, signed ties, and rejection of the truncated quotient with negative remainder. Synthetic control values are not real weights or intermediates.
- **Endpoint reconstruction: PASS.** At all 512 coordinates both precision enclosures decided the same integer factors and coefficients. The rounded factors equalled the trace inputs. Unrounded and doubly rounded coefficient/output pairs equalled respectively actual M2 and actual #266, including the latter's signed-byte decode. The comparison uses the same read-only M2 `w` throughout. [`table.all.positions` and `array_sha256`](runs/run-1.json) are emitted only after these gates pass ([measure.py](measure.py)). This reconciles the two groupings on this fixture, not as a binary64 identity.
- **Attribution: FAIL.** Rounding only the gate reaches the actual wrong output at six of the seven. Rounding only the gain preserves M2 at five, and reaches the actual wrong value at the other two. Five satisfy **both** conditions. No single-factor departure on the original seven landed at an intermediate output distinct from both endpoints. Source for this and the table: [`table.sites`, `table.seven`, `table.all`](runs/run-1.json).

| Token | Channel | M2 | Gate rounded | Gain rounded | Both rounded (#266) | Which alone changes output? | Which alone changes coefficient? |
|---:|---:|---:|---:|---:|---:|---|---|
|760|113|−3|0|−3|0|gate|gate|
|760|118|−51|−50|−51|−50|gate|either|
|6511|113|−22|−20|−22|−20|gate|gate|
|314|37|−1435|−1435|−1436|−1436|gain|either|
|314|113|−6|−9|−6|−9|gate|gate|
|14898|51|−293|−294|−294|−294|either|either|
|14898|113|−64|−63|−64|−63|gate|gate|

**All positions, including where both endpoints agree.** In [`table.all`](runs/run-1.json), the single-factor output departure counts are gate only 5, gain only 3, either alone 1, neither alone 503. Of the 503, none changes only when both factors round. For **coefficients**, the corresponding counts are 178, 34, 275, 25; of those 25, eight change only with both factors rounded. Among the original seven sites the corresponding coefficient counts are 4, 0, 3, 0. A changed coefficient need not change the final integer. With both factors rounded the coefficient matches M2 at just 43/512, but the output matches at 505/512: the final floor hides 462 coefficient differences. These are measurements from this lane. The [#266 reviewer's earlier 43/512](https://github.com/wakesync/flashprove/pull/266#issuecomment-7346259001) was a PR-comment observation, not a committed #266 measurement or an acceptance bar.

**Determinism: PASS.** Five fresh processes returned identical substantive hashes. Satisfying sites per run: median 5/7, sample SD 0, min/max 5/5. Every other classification count is summarised with the same statistics in [summary.json](runs/summary.json), computed from [run 1](runs/run-1.json), [2](runs/run-2.json), [3](runs/run-3.json), [4](runs/run-4.json), [5](runs/run-5.json). No warmup, exclusions, debug runs, amendments, interruptions or retries.

### NOT established

No general cause across other inputs, no independent replication, no replacement coefficient rule, no exact M3 handoff, no model-output or BF16 fidelity claim, no commitment, range proof, verifier or GPU result. The seven sites were selected by replayed historical endpoint disagreement, not by whether a diagnostic predicted them.
