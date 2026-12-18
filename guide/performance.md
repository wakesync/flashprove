# Performance

All figures are of whole models with public weights, on machines with eight H100s of 80 GB. They are best cases: full batches, requests of full length, and a prover that stays loaded. *Other formats* are I to III of [HISTORY.md](../HISTORY.md#timings). Figures under "What real traffic costs" are theirs, unless they say counted, IV or V. All else is of format IV, unless said, and V had other circuits. Timed under this tree's keys, in one start of 11 batches each, are fastest at 1K and its key for 8K (under 1% less than before; a small job ran beside), bf16 alike (up to about 1% more), hidden at 1K (2% more and 1% less), hidden-bf16 there on Nemotron (1% less, beside other work), and long bf16 (below); other rows weren't timed again, and proofs kept their sizes. Accuracy was read on their builds, whose functions this tree is built to keep (in fastest past 8K III's alone). Equal scores tie format IV to them on about 3,500 lines, and V's keys to IV on about 3,000; past 8K fastest and bf16 rest on equal programs and files (in V; bf16's window has moved since, and is tied mostly on the texts that it was picked on). A quarter of these have no bound, and some keys have no such lines (run/RATES.md has the counts, also of one batch a key that ties most new keys to V).

## The prover alone

| Spec | Model | Tokens/second per H100 | Overhead A | Overhead B | Requests in a proof | Proof | Fetched once | Check on one core |
|---|---|---|---|---|---|---|---|---|
| fastest, 10 bits, under the published PRF key | Maverick | 3,680 | 2.8 | 5.2 | 344 | 23.2 MB | 6.2 MB | 0.3 s |
| hidden, 12 bits | Maverick | 2,900 | 3.6 | 6.6 | 288 | 23.6 MB | 7.3 MB | 0.3 s |
| hidden, 12 bits | Nemotron 3 Super | 2,260 | 4.0 | 12.2 | 288 | 23.6 MB | 7.3 MB | not timed |
| bf16, exact sums, under the published PRF key | Maverick | 852 | 12.1 | 22 | 104 | 23.9 MB | 15.4 MB | 0.6 s |
| hidden-bf16, exact sums | Maverick | 738 | 14.0 | 26 | 104 | 24.7 MB | 13.1 MB | not timed |
| hidden-bf16, exact sums | Nemotron 3 Super | 627 | 14.5 | 44 | 104 | 24.7 MB | 13.1 MB | 0.6 s (one token) |

hidden-bf16's rows are of its lone key (Maverick's in V, on a quiet machine), in one start of 11 batches each, with secret PRF keys, seen texts and requests of 995 tokens, so 17.5 seconds a batch against 20.6 (Nemotron by words that leave no room for a sleeping vLLM, run/README.md; a build between IV and this tree made 718 and 622 to 629, beside other work). Under V's length keys and build, in one start of 11 batches each, on seen texts, Nemotron made 630, 589, 467 and 367 from 1K to 8K, and Maverick 735, 658, 483 and 255, under fits without room for a sleeping vLLM, which can fill a card to its last MB (a start's last batch took 8.5 s more, off the clock). With that room they made 355 and 214 at 8K (Maverick on a close build, beside other work). A rate is the machine's tokens of prompt and reply a second, divided by eight. A batch of the others takes 12 to 16 seconds. Fetched once are the commit proofs, the packed verifier key and the verifier's programs (0.7 to 1.1 MB, in hidden-bf16 1.7; this tree has those of fastest, hidden, hidden-bf16 and bf16). A check is of one greedy reply under V's keys, on a shared Xeon 6975P-C, by the verifier's fastest build, without the commit proofs; [its page](../proved/README.md) has the other builds and browsers. 1 MB is 10^6 bytes.

**Overhead** says how many times slower proving is than vLLM's prefill of the same model on the same GPUs, from separate runs with prompts of 1,024 tokens, or of a length key's.
- **A** is the layout that FlashProve 0.16.0 was timed against: vLLM 0.29.0 with FP8 experts, at 10,340 tokens/second per H100 on Maverick and 9,090 on Nemotron.
- **B** is the fastest layout that we found at that precision, at 19,140 and 27,600. A faster one may exist. With all layers in FP8 Maverick read 22,645.

## The terms

- **What has run.** These rates, but hidden-bf16's, were read, unless a table's note says otherwise, (but those named at the top) on one machine a spec, by a close build (equal proofs and times within about 1% on a few batches, not of hidden on Maverick up to 8K; past it see Long requests; spec/LIMITS.md, "What has run"). Each rate is of batches 1 to 9 of one run of 15 (1 to 13 read within 0.3%), and a run's end takes 3 to 9 seconds more (another format). The machines weren't compared, and beside a large download batches once took twice as long (another format). Fastest and bf16 ran on sites under the published PRF key, which hides no weights. Their copies and batches had secret ones, and do the same work.
- **On the clock:** the model's pass, the proof, fresh secret PRF keys, the second draw of secrets, the wipe ([Weight hiding](weight-hiding.md)), the sampling noise and the placeholder safeguard.
- **Off the clock:** loading, trials, committing and writing the replies. The provider checks each proof before it leaves, on CPUs beside the next batch. The service now checks twice (its tool, then the clients' verifier); timed runs had one check.
- **Load.** Each request has 1,001 tokens, or 996 in hidden. The prover is given the reply, which in these runs wasn't the model's own, and was mostly greedy and short. It works the last layer, the head and the noise for all tokens, and in another format single batches of long sampled replies took as long.
- **Padding is skipped** in all but fastest, so the time follows the model's true shape: in hidden 12.4 seconds a batch against 15.8. A common pace hides that in part ([Weight hiding](weight-hiding.md)).
- **Sources.** The settings were picked on these models and GPUs. [RESULTS.md](../RESULTS.md) says how to time a site, and has bits and sizes. The runs' logs and texts and vLLM's baselines aren't in this repository, and the baselines weren't run beside these proofs.

## What real traffic costs

- **Shorter requests.** Each request takes a whole slot of 1,024 positions, so the rate falls with the fill. Long chats fill slots to 75% on Maverick and 86% on Nemotron. With `--packed`, and always in hidden up to 8K, requests share slots. Chats then ran at 3,450 in fastest and 781 in bf16, 7% under the full rate (one run each, in IV, with the layout fitted to each batch), and in hidden 8 to 11% under it (another format).
- In fastest at 1K a classifier took the rate to 44%, on requests of 904 tokens, and further probes, patterns and a policy cost nothing that showed (one run each, in IV). A judge of the same size costs as much, counted from two runs in format III under unlisted keys, and besides doubles the proof and takes two starts of 80 s a turn.
- **One request.** It takes a whole batch, with filler. Up to 8K the smallest has eight slots (examples/fastest-single.par, bf16-single.par; unlisted keys on the same commitments), with 14 to 19 MB in fastest and 18 to 24 in bf16 (counted on other builds; Lean passed their schedules, without index records, and none was proved; clients make and keep them). No theorem has such a key beside the listed files on one commitment. It still reads all weights, counts as one of a copy's proofs, and its time tells of that request. Classes take from 16 slots (hidden-bf16 8), unlisted and untried; keys past 8K have no such example.
- **Chats and agents.** The overheads hold for full slots. A longer request pays for its key's whole length, by prompt and limit, so 5K tokens cost 8K and 9K cost 16K. A chat's history is proved again with each reply, while vLLM keeps it. Counted for ten bits at another format's rates, on made-up examples, against a busy vLLM in FP8 (layout B) and with each length's prover loaded, proving takes 9 times the serving time for 1,200 tokens with a reply of 300, and 7 times for five turns of 100 and 400 (under the default limit; 3.5 and 4 to 6 with tight limits or `--seating length`). An agent's 30 turns from 22K on take about 60 times (scaled from a faster function's 38). Starts of the prover can nearly double that. The agent's figure is counted for lengths up to 64K only. Measured under V's keys (proof time with starts, one run each, over the serving time of stock vLLM with FP8 weights and its default bf16 cache, at one setting; in brackets over the counted one): 133 turns of made-up sessions up to 123K, with long turns of the service, took 163 times (187), and 40,000 turns of made-up chats up to 8K 12.9 (16), or 6.4 (7.9) with `--packed` and settings tuned to that load. With an FP8 cache (unscaled, about twice as far from float32 in English, these replies unscored; the service's writer with FP8 weights and cache passed 98 to 100% on such turns, 14 to 97% on documents, 34 to 98% in other languages, and 0 in three thin languages against 2 to 71 with a bf16 cache, see the [rates](../run/RATES.md#short-requests)) vLLM served fresh draws of such loads faster, chats in 804 seconds for 1,027 and sessions in 692 for 797 to 824 (one run each, at the rate of full seats), which scales these factors to about 190, 16.5 and 8. The chats' proofs fell behind 12 turns a second, so batches were full, and half came after 45 minutes or more. Checks of these proofs had no home, so gave no pass.
- **Links.** A copy of the commitment serves nearly 16,000 batches, in hidden, hidden-bf16 and bf16-alone 17,000 (beside a twin in bf16 about 10,300, in hidden-bf16 7,900), or two to three days of proving. A new copy with its links and trials took 12 minutes in fastest and in hidden on Nemotron, which is under 1%, and 42 in bf16 (45 at 16K), 1 to 2% (once each, in format III; calls with one took 22 to 77 minutes in IV). All replies wait meanwhile.
- **Faults.** A rejected proof halts the service and its group of sites until a person looks. A batch that is given up costs two further starts of the prover.

**The service.** vLLM and the prover take turns on the same GPUs, so writing the replies and changing over come on top. Loads were served mostly in another format. There long chats on Maverick made 1,247 to 1,570 tokens/second per H100 in their turns, and 800 to 1,265 over whole calls. Prompts repeated, and in hidden no client checked the load and each call left over 5,700 requests unproved ([terms](../HISTORY.md#timings)). On Nemotron vLLM's 64 requests at a time, at 10 replies a second, set the pace. IV has served one load, in fastest up to 8K (3,000 made-up prompts at once, unpaced, without clients' checks, single runs, in part on another build): proving took 5 to 8 times as long as writing. A start takes 4 to 8 minutes.

## The client

A client fetches the whole proof of each batch that holds one of its replies. Places are drawn at random, so 30 replies may lie in 30 batches.

| | fastest | hidden | bf16 |
|---|---|---|---|
| first check: key, programs, commit proofs and one batch | 29 MB | 31 MB | 39 MB |
| links, once a copy has changed (counted) | 3.3 MB | 3.9 MB | 10.8 MB |

Twin and root add 7.8 MB to a first check, in hidden 9.6 and in bf16 25 (counted). The tokenizer comes on top, and Lean's files (0.8 to 165 MB) too. In V a first check of about a hundred sampled replies up to 8K took 4 to 6 s on eight cores, and 11 to 16 in the page; in IV, by sources before these, long groups took up to 59 and 183 s and 6 GB. The check is fast, not succinct: its work still grows with the batch's, at a small rate. Sampled replies, browsers and narrower vectors take longer ([proved/README.md](../proved/README.md)). [run/README.md](../run/README.md#the-verifier-key) has the costs of Lean's verifier.

## The setup

Minutes on Maverick, of one run each ([run/README.md](../run/README.md) has the steps, and [RESULTS.md](../RESULTS.md#the-listed-keys) the time for deriving). Builds and vLLM's copy of the weights take about 21 more (another format). The table leaves out emit, whose files for clients take up to 200 GB of memory and add 20 to 150 minutes a key (35 with the keep for all of fastest up to 8K). Each index takes about 70 GB of disk, once (one for each key, each total program and both commit programs), and each tree of the safeguards 9 (counted).

| | fastest | hidden | bf16 |
|---|---|---|---|
| the one command, from released weights to a verdict with Lean | 82 with builds and vLLM's copy, with four length keys | 62 from converted files and vLLM's copy, Nemotron 64; up to 8K 67 in two calls behind the part without cards, and 72 | 120 behind the part without cards, with four length keys |
| also made ahead | Lean's programs | the prover key and Lean's keeps | the prover key and Lean's keeps |
| committing alone, without the indexes (format III) | not timed | 9 | 36 |

## Up to 8K tokens

Full attention ([limits](known-limits.md#long-requests)), on joined texts that fill unshared slots, under the published PRF key. Each rate is of batches 1 to 13 of one run, with sizes picked among a few trials and no vLLM asleep beside it. Loading a length's prover, 75 to 150 s served in fastest and about 150 to 190 in bf16, is off the clock, and in bf16 vLLM and all provers start anew in each turn. Proofs have 22 to 24 MB (at 8K 22.3 in fastest and 24.0 in bf16). For all lengths a client fetches 7.8 MB once in fastest, 19.3 in bf16, 19.1 in hidden-bf16 and 8.3 in hidden. A check up to 8K took up to 0.6 s on one core in bf16 (1.4 in shared slots), and 0.05 to 0.1 s more for each 100 sampled tokens (another format). Hidden's keys for 1K, 4K and 8K, in shared slots and under a secret PRF key, made 2,820, 1,890 and 1,300 on Maverick (overheads at 8K 7.7 and 13.1), and 2,270, 1,850 and 1,440 on Nemotron (no base at 4K and 8K), so time tells them apart. [run/ROOMS.md](../run/ROOMS.md#what-has-run) has the served calls.

| length key | to1K | to2K | to4K | to8K |
|---|---|---|---|---|
| vLLM, A | 10,340 | 10,224 | 10,055 | 9,980 |
| vLLM, B, at least | 19,140 | 18,690 | 18,190 | 16,990 |
| fastest, tokens/second per H100 | 3,690 | 3,190 | 2,500 | 1,630 |
| overheads A, B | 2.8, 5.2 | 3.2, 5.9 | 4.0, 7.3 | 6.1, 10.4 |
| bf16, tokens/second per H100 | 840 | 751 | 544 | 374 |
| overheads A, B | 12.3, 23 | 13.6, 25 | 18.5, 33 | 27, 45 |
| requests in a proof: fastest, bf16 | 344, 104 | 152, 48 | 64, 16 | 24, 8 |

bf16's rates at 2K (V) and 8K are read on another machine and other texts, under fits that want 84.5 GB free a card. IV's fit left room for a sleeping vLLM and made 322 at 8K; on one machine the fit alone gave 13%. Audits, blind tests and most served calls ran under the older fits (equal proofs on trial batches).

## Long requests

The rates of this section, but bf16's, were measured on format IV's build. On quiet machines, under V's keys, this tree's prover took as long at each length, within about 2%, in trials and served batches (no timed runs of their own; served ones in part 65 to 80% full). Served batches of long bf16 were the exception, 4% slower at 32K and 6% at 64K (38.6 s against 36.4; alike in IV; on part-filled batches of long chats 18%, and 25% at 128K, by a close build, this one alike on four batches; there an empty chunk costs most of it, else the cause isn't known). Beside other work batches took up to 5% longer, and on a busy host 6 to 25% (one call of fastest).

**Fastest,** with every token scored. Each rate is of the middle two or three batches of two starts, on trees that III made, under a secret PRF key, without Lean, on texts used before and replies that weren't the model's own. Rates are up to 2% under what was read, and a start's last batch took 5 to 10 s more ([terms](../functions/planes/WHOLE.md)). Served batches took about 41 s at 128K and 131 at 256K, beside other work (in V 17.2, 23.9, 37.1 and 130.0 from 32K on). A client of an unlinked site fetches 11 MB once (0.2 more with the fitted numbers, 7.8 if linked, 2.7 with Lean's files), and the verifier took 0.3 to 2.2 s on one core for one reply (V's keys, another machine). Places were 88% full at 16K and 97 to 99% beyond, and at 256K vLLM's layout A ran lone requests. One served turn a length made 180 to 290, from a fifth of these rates (32K) to three quarters (256K), on shorter prompts, with loading, first tests and other work beside, and without the time for writing (in V 453 at 32K, 78% full; [history](../HISTORY.md#timings) has more).

| length key | to16K | to32K | to64K | to128K | to256K |
|---|---|---|---|---|---|
| tokens/second per H100 | 1,030 | 915 | 675 | 430 | 247 |
| vLLM, A | 9,605 | 9,252 | 8,611 | 7,642 | 6,227 |
| vLLM, B, at least | 15,090 | 14,160 | 12,900 | 10,440 | 7,905 |
| overheads A, B | 9.3, 14.7 | 10.1, 15.5 | 12.8, 19.1 | 17.8, 24 | 25, 32 |
| requests in a proof, and its MB | 8, 29.3 | 4, 33.3 | 2, 34.9 | 1, 47.3 | 1, 100.7 |

**Hidden,** by its third class. Each rate is of the middle three of five batches in one start, without Lean, under secret PRF keys, 88 to 90% full at 16K and 97% or more beyond, on texts used before and greedy replies that weren't the model's own. The last batch of a start took 3 to 8 s more. Maverick's rates are 24 to 26% under fastest's (another machine). A client fetches 9.4 MB once, and the verifier took 0.3 to 0.7 s on one core for one greedy reply, under V's keys. One served turn over all four lengths made 242 on Maverick, with loading and trials, 70 to 75% full and without the time for writing (V). Time tells the two models apart (1.3 to 1.4 to one). Nemotron's vLLM (0.32.0, also for A) ran once in each of four layouts, without a search for its step, and A on another machine and without fused all-reduce ([terms](../functions/menu/FUNCTION.md#the-class-far)).

| length key | to16K | to32K | to64K | to128K |
|---|---|---|---|---|
| Maverick, tokens/second per H100 | 761 | 687 | 515 | 321 |
| overheads A, B | 12.6, 19.8 | 13.5, 21 | 16.7, 25 | 24, 33 |
| Nemotron, tokens/second per H100 | 1,070 | 950 | 694 | 427 |
| its vLLM, A; B, at least | 8,890; 27,000 | 8,730; 25,700 | 8,470; 23,400 | 8,020; 18,600 |
| overheads A, B | 8.3, 25 | 9.2, 27 | 12.2, 34 | 18.8, 44 |
| requests in a proof, and its MB | 8, 26.8 | 4, 29.8 | 2, 35.1 | 1, 45.2 |

**bf16,** by another function, which is faster at 16K than the exact one at 8K. Each rate is of the middle three of five batches under this tree's keys, in the slower of two starts, on the published commitment, without Lean, 88% full at 16K and 97 to 99% beyond, on replies that weren't the model's own ([terms](../functions/far/FUNCTION.md)). Receipts add 0.7 MB a batch, and verifier key and commit proofs took 23.3 MB at one door, the verifier's programs 13 more, and Lean's files 165. A refused batch, of up to 185 MB, is proved again three to four times as slowly, which under V's keys met 8 of 33 batches at 64K and 40 of 69 at 128K in one run of a close build on chats of many turns, about 70% full, and in a trial 10 of 14 batches at 32K (a window moved since left 14 of 196 other made-up texts refused, one of them newly, for 48; 56 were at 16K, many cut from prose or code). First tries took 37 to 47 s against 36.4 and 51 to 78 against 48.5, and the turn made 97 and 56, with loading and trials; overheads grew alike, and the rows count no refusal. Under the new keys, whose window was picked on that run, its batches all passed (at 128K on the tool's yes alone), as slowly as those first tries, at 274 and 188 without loading; of the 196, 11 of 42 at 128K were still refused, of dialogues 10 of 24. On fresh made-up chats of many turns these keys refused 3 of 12 batches at 64K and 12 of 21 at 128K (one start each, 78% full), which, with the slower program's time, leaves about 77 at 128K, by estimate, without loading (67 to 35 with it). One served turn over all four lengths made 156, without the time for writing: its 57 proofs took 85 minutes with loading and first tests, where these rows sum to 39, on shorter prompts (IV; in V a turn of 30 at 128K made 216, a third of it loading and trials, and one of 62 at 32K and 64K 129, with first tests). In another format served turns, part-filled and with loading or first tests, made 112 to 190 ([history](../HISTORY.md#timings)).

| length key | 16K | 32K | 64K | 128K |
|---|---|---|---|---|
| tokens/second per H100 | 534 | 518 | 439 | 331 |
| overheads A, B | 18.0, 28 | 17.9, 27 | 19.6, 29 | 23, 32 |
| requests in a proof, and its MB | 8, 41.5 | 4, 42.4 | 2, 44.0 | 1, 47.3 |

## Accuracy

A token's *error* is the largest difference between the function's next-token probabilities and those of the released model in float32. The table has its 99.5th percentile on Maverick's replies to 1,584 texts of up to 1,000 tokens. Lower is better, and vLLM ran on H100s.

| 12 bits | bf16 | 10 bits | vLLM in bf16 | emulated bf16 | vLLM in FP8 |
|---|---|---|---|---|---|
| 0.090 | 0.104 | 0.105 | 0.112 | 0.119 | 0.185 |

So ten bits is about level with vLLM's bf16 (one start, with a float32 head), the bf16 spec 8% closer and twelve bits 20%. Ten bits is finer in this tail alone: up to 8K its median error is 4 to 18% over vLLM's bf16 (on replies up to 1K 14%, the mean 5%), and its first choice differs from float32's on 0.86% of tokens, against 0.79%. The other two are finer at median, mean and tail, and FP8 is about twice as far at the median (counted afterwards, without a bar).

A second read took fresh replies that vLLM 0.32 sampled in bf16, with logits in bf16 (one run, without proofs or bars). Against float32, on 320 replies up to 1K ten bits and bf16 had 0.174, twelve bits 0.146 and vLLM's decoding 0.187, and on 200 from 1K to 8K 0.146, 0.141, 0.131 and 0.168. All three were finer than that decoding, with its rounded logits, at median and mean too, and ten bits tied with bf16, whose lead over it at the median in the first read (9 to 24%) didn't show on these texts. About 2% of tokens lay 0.1 or more from vLLM's decoding (float32 1.7%), against 0.3% (past 1K 0.8%) for its own prefill under heavy load, so on Maverick none is within vLLM's own noise; hidden on Nemotron was (317 replies; 40 at 8K, pooled).

- The recipes were picked after many tries, and the texts had served before. A close variant of the ten-bit recipe read 0.162 on 300 unseen chats. No proofs were made for these reads, and none is a task benchmark. The integer figures are of the files that run/convert.py lists, and the twelve-bit ones were picked on this read, as the second of two. Twelve bits and Nemotron were read outside hidden's class for 1K, which gave the same 7 million tokens and log-probabilities in a test.
- Past 1K ten bits and bf16 were measured once, without the safeguard's question, on prompts and replies of reused, mostly English texts (249, 69 and 69). Up to 2K, 4K and 8K they had 0.110, 0.096, 0.095 and 0.112, 0.103, 0.094, and vLLM 0.121, 0.109, 0.103. On 43 other texts ten bits was level with vLLM on average (6% over under 1K), and bf16 read 4% over under 1K, within the noise.
- Hidden's class for 8K was read once on Maverick, with bars set ahead, by a model of the function and without proofs, on reused, mostly English texts. Up to 1K it had 0.092: about 3% coarser than the class for 1K (up to 8%), 18% under vLLM's bf16, and half of its FP8. Up to 2K, 4K and 8K (355 texts) it had 0.092 to 0.096, or 0.78, 0.84 and 0.93 of vLLM's bf16 (up to 0.99), so its lead shrinks with length, to the level of ten bits. On 48 Python tasks, 41 with one opening, it had 0.116, against 0.038 in the class for 1K, 0.048 in vLLM's bf16 and 0.089 in FP8 (no bar; likely a flip of routing, not shown). With experts forced, 2 of 60 odd texts lay over the line, as in the class for 1K. Nemotron's outputs were equal in both classes on three samples, so its reads carry thinly past 1K (against float64, 0.90, 0.95 and 0.91 of vLLM's bf16 up to 2K, 4K and 8K, on 69 to 170 texts, without intervals), though the error of its scan grows with length. Phi-4 is unread.
- These texts lack thinly known languages, where honest greedy scores at ten bits lay 14% and 5% over those of its variant for 1K on two sets (the second within the noise), and sampled ones level ([What a score tells](scores.md)).
- Ten bits had 1.2 times vLLM's error on one set of maths. On 48 Python tasks it was level, perhaps by luck, as close settings had 2.4 times vLLM's.
- Nemotron's function lay 10% under vLLM's bf16 in one read, and missed its bar against a finer variant, by 3 to 4% on average.
- Nemotron in hidden-bf16 was level with vLLM's bf16 up to 1K (0.98 of its gap to float64 on 1,112 texts; 1.01 to 1.03, within 10%, on 576 fresher ones), and 9% farther than in hidden. That was read on another format, tied by grades to later builds, on reused sets, some of which served the picks of its forms, without the safeguard's question or a count of floors and clamps. Past 1K one read, under bars filed ahead, had it level too: 1.01 of vLLM's gap from 1K to 2K, 1.01 (to 1.06, so within 10%) to 4K and 0.97 to 8K, on 239, 69 and 69 reused texts, 7 to 9% farther than in hidden and 21% closer than FP8 experts. It used a close build's programs without the question, and is tied by grades to proofs of V's programs (48, 96 and 96 lines at 2K, 4K and 8K; few long ones at 2K). The step sat at its floor rarely, but more often with length (0.0008 of places past 4K), and the weight of dropped keys isn't counted. Maverick has bf16's figures up to 8K, by equal grades under a close build's keys (16 lines at 8K).
- Fastest past 8K was measured once, on an emulation and samples of places in the prompts of English texts in their ninth use, without proofs and against one start of vLLM: 0.12 to 0.14 on 43 texts (12 past 32K), level with vLLM's bf16 up to 256K, though not shown at 64K (1.01 of its error, up to 1.13; single texts up to 1.45), and about 40% under its FP8 (17 to 35% on 14 made-up texts, where at 32K it lay 10% over a close function, for no known cause). It recalled planted facts in 16 reused texts about as well as vLLM, and a little worse than float32 ([terms](../functions/planes/WHOLE.md)).
- Hidden past 8K was read once, by the prover's calls, on prompts alone. On these 43 texts, in their tenth use, Maverick had 0.106 to 0.126: 0.77 to 0.92 of vLLM's bf16 (up to 1.03 at 64K, at 90%, where code had 1.5 on 3 texts), and about half of its FP8 (that code 0.87). That was in a variant, whose compared outputs were equal. Nemotron had, in III, 0.86 to 0.97 of PyTorch's bf16 on 18 texts in their second use (6 past 32K; upper ends up to 1.05, and 1.13 from 4K to 8K). Recall is unread ([terms](../functions/menu/FUNCTION.md#the-class-far)).
- On those 12 texts long bf16 read 0.105 to 0.129, within 10% of PyTorch's bf16, and 19% over it on code (one try, no proofs). Pooled from 8K to 128K it was no coarser than vLLM's bf16 (open at 16K, within 10% at 32K and 64K), and its recall lay 0.5 to 0.8 points under float32 ([terms](../functions/far/FUNCTION.md#limits)).

[functions/](../functions/README.md) has the terms.
