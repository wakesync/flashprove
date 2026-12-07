PASS: the finite Q24 multiplier matched all 512 packed and decoded M2 outputs on the stock Qwen3.8-27B layer 0, V head 0, four-token fixture. Each of five fresh serial processes gave the same result. Only 510 distinct fixture addresses were needed; at each, the 80- and 160-digit enclosures independently determined the same integer. [Five-run summary](runs/summary.json) · [first process receipt](runs/run-1.json) · [registration](PREREG.md).

| Token | Legacy differences | Gain-first differences | Q24 packed / decoded differences | Q24 max absolute output difference | Matching coefficients |
|---:|---:|---:|---:|---:|---:|
|760|24|2|0 / 0|0|128/128|
|6511|2|1|0 / 0|0|128/128|
|314|25|2|0 / 0|0|128/128|
|14898|18|2|0 / 0|0|128/128|

**What changed.** The Q24 rule stores one gain-independent word per signed gate address. It multiplies that word by the gate integer and the channel's original BF16 gain before rounding the coefficient. Unlike the separately rounded gain-first rule, this matched the actual M2 coefficient at every position here. Coefficient equality was diagnostic, not required. The acceptance test was equality of the four signed-byte planes and their decoded integers, with a zero high digit and a valid floor/remainder at every coordinate.

**Baseline and controls.** Before forming any Q24 words, each process replayed #276, including all historical hashes and seven site labels, and separately froze an unchanged execution of M2. The first historical gain-first discrepancy was token 760, channel 113, M2 −3 versus decoded 0. No Q24 discrepancy occurred. All registered hand answers, signed ties, endpoint addresses, rejected out-of-domain addresses and rejected negative remainder passed. The receipt includes frozen-array and plane hashes, product maxima and magnitude widths. The largest observed pre-shift product magnitude needed 50 bits, versus the 54-bit **signed** layout proposed for the domain. No key or output fell outside the registered layout.

**Repeatability.** Differences out of 512: n=5, median 0, sample SD 0, min/max 0/0. Distinct fixture words: median 510, sample SD 0, min/max 510/510. Five repeats of the same tokens, no exclusions, interruptions, tuning or retries. The [environment](ENV.json) and fresh [acquisition receipt](runs/acquisition.json) identify the run. [inputs.json](runs/inputs.json) is the byte-identical historical manifest, not a second transfer. All 13 ranges were verified, 168,888,768 bytes total; the private copy was removed.

**Boundary.** This supports testing an authenticated lookup in an M3 handoff. It does not certify the other table addresses, prove a lookup or verifier, measure proof cost or performance, or establish a full M3 handoff. Shared projection and recurrence, zero initial state, only these four tokens and this stock head. No BF16 model-output fidelity, edited checkpoint or cross-head claim. Measured, unreplicated.
