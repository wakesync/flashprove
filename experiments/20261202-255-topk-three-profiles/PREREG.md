# PREREG: 20261202-255-topk-three-profiles

Issue: #255. Base: `ac66e434d1fb1bbf4e8ea60bbffce3483f5592a1`. CPU, one public synthetic token per proof. Registered before implementation.

## Hypothesis

One CPU committed-product research verifier, given a verifier-selected profile, can check an ordered list of public expert IDs and their associated integer weights against public scores and selection biases, exactly on these fixtures, within 32,768 allocated product columns per token for each profile.

## Metric

Profiles `(E,k,a,b,q,half,score_max)` in run order: Inkling `(128,8,8,1,13,1,65536)`, DeepSeek `(384,6,3,2,12,0,65535)`, GLM `(288,8,5,2,12,0,65535)`. Only these profiles. All arrays have exactly the declared length, all entries integers. Public admission: unsigned scores up to the inclusive maximum M, biases in [-32768,32767], distinct IDs in [0,E), weights in [0,C] where C = 2^q a/b (integral here). No truncation or field reduction before admission. No epsilon. Bias bound here is a **synthetic input restriction**, not a range claim for real Inkling bias.

The verifier specializes wiring to the *claimed public* IDs: indexed score wires are direct references, not private one-hot gathers. It does not choose winners or calculate their quotients. Bind public score/bias and ID/weight pairs; bind a verifier-selected profile identifier/version. For `K_i=E*(s_i+bias_i+32768)+(E-1-i)` require successive selected keys strictly decreasing and each unselected key below the last selected key. Require `S=sum selected original scores` positive. For each slot define `N=2^q*a*s`, `D=b*S`, and constrain `(2*D)*w+r=2*N+half*D`, `r>=0`, `2*D-1-r>=0`. Use Boolean decompositions for the nonnegative differences, S-1, r and its slack. This is one division regardless of rounding. An independently written Python reference sorts on `(-(score+bias),id)`, uses exact fractions for C*s/S, adds exactly 1/2 for half-up, then rounds down. Commit its expected outputs before using the verifier on any fixture.

Integer lifts: `0<=K<=U=E*(M+65535)+E-1`; a strict difference minus one is in `[-U-1,U-1]`, range width `bit_length(U)`. `0<=S<=k*M`, `S-1` width `bit_length(k*M-1)`; `D<=b*k*M`; `2*N+half*D<=2*(2^q)*a*M+half*b*k*M`; `0<=2*D*w<=2*b*k*M*C`; `r` and slack have width `bit_length(2*b*k*M-1)`. Bounds follow from public admission, distinct IDs, bindings, sums and the one product per slot, not the prover's word. Check these bounds (including the bit-reconstruction side of each equality) fit strictly below the Goldilocks prime in magnitude. A comparison's negative lift must not land in its bit interval after field reduction.

Count actual column allocations by purpose: profile tag, input and output bindings, order and threshold bits, positive mass, division products, remainder bits and slack bits; include any additional allocated columns. Also report power-of-two padded table length. One token per table, no amortization. Dispatch excluded. Record ordinary proof verification, exact IDs/weights against reference, and full candidate-table constraint evaluation (including products); the latter is diagnostic and not a substitute for proof verification.

## Acceptance threshold

For each profile: every valid statement has the exact reference outputs and an accepted CPU research proof in every repeat. Every invalid control is refused by the same admission/verification path; a candidate filled to match the wrong public outputs (or S=0) must also violate the registered relation. All bounds hold and all allocated columns fit <= 2^15 per token. PASS requires all three profiles; else STOP with first exact fixture, bound or layout failure and outstanding entries. Publish a negative with the same records as a positive, marking unrun items.

## Kill criterion

Stop on first accepted wrong claim, invalid positive, reference mismatch, bound/column failure, or required model-specific arithmetic; do not fix and rerun. No run after 2026-12-02T06:21:44Z. Shared CPU, no paid resources, maximum process-tree RSS 10 GB; stop writing below 10 GB available disk. One serial registered suite (budget 9 minutes after compute slot, no extension).

## Runs

Deterministic, no seeds for the data, no warmup or debug runs. Five serial passes (fresh proof process per fixture, deterministic research coins, not independent replications); in each pass run profiles in listed order, cases in order below. Report n, median, sample SD and min/max of allocated counts across passes. No timing bar or exclusions. The relation's verifier is selected by a profile name, not constants in the submitted witness. Valid prover computes its own ordering and weights separately from the rational oracle. An invalid control is checked with an ordinary valid proof from its named baseline and the changed public statement; separately evaluate a table built for that wrong claim, masking out-of-range bit decompositions to width so a negative is tested rather than thrown away. No modified verifier, no claim of exhaustive testing.

All unspecified scores/biases are zero; indices are zero-based:

1. `uniform`: all scores M, all biases zero (also maximum S).
2. `straddle`: scores 0..k-2 are 10, scores k-1 and k are 5, rest zero.
3. `bias`: as straddle except s[k]=4 and bias[k]=2; ID k must displace k-1.
4. `below`, `half`, `above`: total T=2*C+d with d=+1,0,-1 respectively. s[k-1]=1; distribute T-1 over IDs 0..k-2, quotient `floor((T-1)/(k-1))` each, plus one at the first `(T-1) mod (k-1)` IDs. Thus the last slot has C/T below, exactly at, and above one half. Both floor and half-up must be distinguished at equality; keep the positive denominator on both sides.
5. `dominant`: s[E-1]=M, bias[E-1]=32767, bias[E-2]=-32768. One nonzero selected score gets exactly C, including the Inkling score and weight endpoints 65536 together.
6. Controls in order: on `straddle`, replace the last ID by k (same original score); on `bias`, use the entire weight vector computed from selected *corrected* rather than original scores; on `half`, flip only the last weight to the other rounding policy (exactly one quantum); on `uniform`, change public inputs to all zero except s[E-1]=1 and bias[E-1]=-2, IDs 0..k-1, weights all zero. The last case has positive total input mass but zero **selected** mass. Check the first three answers actually differ from the reference; the rational reference rejects the fourth.

## Prior art

Checked at the base above: `research/operators/moe_topk/{README.md,reference.py}` and `experiments/20261105-11-moe-topk-routing/{PREREG.md,RESULTS.md}` record T11's two floor profiles, 24,689/20,537 allocated columns (DeepSeek/GLM) and the separate dispatch limitation. Those counts include private one-hot gathers and are not counts or speed baselines for this layout. `experiments/20261121-228-inkling-layer0-fidelity/PREREG.md`, integer lowering steps 3-4, explicitly specifies 128 experts, top 8, Sig at scale 2^16 and half-up weights at 8 times Q13; the document does not impose T11's signed-16 bound on Inkling biases. This test takes these as research profiles, not publisher contracts. As filed, #255 names no Hub repositories/revision SHAs or external source lines; the cited prior experiments, not this issue, name pins. No external model file or source is needed for, or used to validate, this integer test.

Not part of this step: gate projection, score nonlinearity or representability, checkpoint fidelity or repair, actual expert weights, lookup, dispatch or output aggregation, GPU, production verifier/security or production cost. Public outputs make index-specialized wiring possible; this does not show private routing at the same cost.

## Amendments

### Amendment A1 (2026-12-07)

The parked branch was resumed on Opus per the Shadow/coordinator unpark at 2026-12-07 09:16Z. The base is synced by a clean merge of `origin/main` from `ac66e434d1fb1bbf4e8ea60bbffce3483f5592a1` to `91ea6241fc7275968a2de1f954615e04ec940e94` (no rebase, no force-push). The original wall-clock deadline in the kill criterion (`2026-12-02T06:21:44Z`) is superseded for this run only. No change to the hypothesis, profiles, fixtures, bounds, controls, or pass/stop criteria. This amendment is committed alone, before any implementation code or fixture run.
