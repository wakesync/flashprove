# The exact writer
It writes replies token by token, and each token is the proved function's own choice under the request's noise. So every reply gets G = 0 and reads "exact", unless it is cut at a control token (spec/ENDS.md, section 3). It is cut from the prover key, whose author so steers replies too. It is much slower than vLLM. Runs that name no format are of IV (../HISTORY.md).

    make -j CUTLASS=/path/to/cutlass build/write
    python3 run/step.py PROGRAM STEP [ROWS]
    build/write STEP OUT --weights DIR [--requests FILE] [--ends FILE] [--padding skip] [--seats N] [--parked SHARE] [--chunk N] [--pool GB] [--pages N]

run/exact.py does the last two for a site, for service.py --exact, and run/reply.py for ./fp run, also without commitments (in long bf16 it starts vLLM instead). A request is a line {"prompt", "seed", "temperature", "limit"}. OUT gets {"number", "reply"} for each, as it ends: at its limit, or at a token of the list in --ends. OUT may be -, the standard output. Without --requests these come on the standard input. At its end the writer stops, and tells unfinished replies under "begun", which a request may bring back.

**A step.** step.py cuts the calls that lead from tokens to logits out of the program that will prove the replies, with their arguments, for ROWS rows a card. The writer repeats them. Each text in a *seat* gets a row for its newest token, and prompts fill the other rows, at most --chunk each. All sums are exact, so a token doesn't depend on how rows are dealt.

**Memory.** Weights are read once. A card keeps an eighth of the matrices that all cards use, and collects the rest in each step. Experts stay on their card, packed without loss if they wouldn't fit (prover/packed.cuh). If they still don't, as in bf16, a share of them (--parked) waits in pinned host memory and crosses the link in each step. What is left of the card (or of --pool) holds the texts' keys and values, in pages of 32 positions (at most --pages), and Mamba's states (in bf16, 20 KB a position and block instead). If pages run out, the latest text gives up its seat and is read again later. A prompt of over 1,024 tokens is seated only if the pages for its limit are free. Cards and pinned memory are wiped at the end, as far as the prover's wipe goes.

**Length keys.** The step is cut from the program of the longest one that is served, whose function is that of all.

**Long requests.** Each card keeps some heads of all texts, so one prompt fills the rows of all cards, and --seats counts for all. A text gets a seat only if the pages for its limit are free. In the class far ints runs so too, and super keeps each text on one card.

| file | kernels, all plain CUDA without tensor instructions |
|-|-|
| held.cu | count pairs of bytes; pack |
| ints.cu | keep k and v; attention of one row, by four-byte dot products |
| exact.cu | the same in doubles, rounded both ways, with long numbers where the ends differ; logits from the prover's product |
| hybrid.cu | the state-space block in bf16, in long numbers: the last three inputs are multiplied again, and the scan goes over all kept x and B |
| super.cu, super_experts.cu | convolution, walk and scan on kept states; attention of one row; rows go to their experts' card |
| whole.cu, dealt.cuh | for long requests: keep k and v; attention of 16 rows by segments, by dot products of bytes and halves |
| joined_super.cu, warm.cu; finerNotes and scanFiner in super.cu | for the class far: super's attention of one row by segments; the factor on late queries; the finer scan, on states of 64 bits |
| pick.cu | the first largest of logit plus noise |

All other work runs in the prover's kernels. These files follow this tree's specifications, models and kernels. Paged caches, prompts in chunks and experts that stay on their card are published ideas (Kwon et al. 2023, Agrawal et al. 2023, Lepikhin et al. 2020).

## What has run
On eight H100s, in format IV (hidden-bf16 on a later build), at most once each, on short replies:
- ./fp run wrote 32 replies in under 2 minutes in fastest, and 36 each in bf16 and on Nemotron; all read exact.
- Sites served 16 replies of up to 100 tokens with --exact, half of them sampled, in fastest (9 minutes), bf16 (22) and hidden on each model (7, 8), under keys up to 8K, and all read exact.
- Past 8K a site of fastest served 9 sampled replies of up to 60 tokens (eight at 16K, one at 256K), and ./fp run wrote two. All read exact, with Lean, as did 8 of up to 300 across position 8,192 in format III (HISTORY.md). None ran from 32K to 128K. In V 9 and, twice, 2 passed too, as did eight a model in the class far.
- In the class far, with Lean (IV's keys, by a close build), ./fp run wrote nine replies on Nemotron and seven on Maverick, of up to 400 tokens and mostly sampled, and a site of each served eight (two a key, 96 tokens). All read exact. In a variant four took 83 s on Maverick and 471 on Nemotron ([history](../HISTORY.md#hidden-past-8k)).
- In hidden-bf16, on a close build, it wrote 32 replies of up to 64 tokens on Nemotron, half of them sampled, in 109 s (0.49 s a step), outside the service, and all read exact. In V a site of each model served 16 more.

Times are of other builds ([HISTORY.md](../HISTORY.md#the-exact-writer)): a step took 0.22 to 0.35 s in integers, and 2.1 in bf16, which pinned 290 GB, and took 3 minutes to load and 2 to wipe.

## Limits
- It serves functions/ints, super, hybrid and exact, and a class's members of these families and of wide (tried on four layers of Phi-4 alone), the class far and functions/planes. It refuses wide logits and all other functions.
- It skips a bounded shape's padding, so its time tells of the model, unless the service has a pace. It loads anew in each turn, and reads begun texts again.
- It reads its curves at places that follow the scores, and bf16 takes longer where a sum lies near a rounding's edge.
- In bf16 it stops at a score from 2^40 on (functions/exact) or a logit from 2^20 nats, which the function allows. A stop halts the site and its group.
- It can't avoid unused control tokens, as run/write.py does. A reply that draws one is cut there, and doesn't pass.
- A reply with G = 0 shows the function's own choice at each token, which tells more of the weights, and of a hidden model, than one that is only near.
- On builds of other formats, whole.cu passed NVIDIA's check of memory on four layers, in a step for 128K (by another build) and on one text at 256K. Barriers and unwritten memory were checked on toys alone, and races not at all.
- For the class far test builds of III, with the same kernels, passed that check alone, on toys and on four layers: Nemotron at 16K and, in super.cu, at 128K. With the variant's build, where these files are the same, Maverick passed at 16K, and joined_super.cu was clean at 128K but for about 47 of 262 steps, which are unchecked.
- Nothing proves it equal to the function. Only each reply's score shows that, and tests/written.py tries it.
