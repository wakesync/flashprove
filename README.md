# FlashProve 2

Version 0.20.0 · Released as research: it isn't maintained, and takes no contributions · Apache 2.0, [with exceptions](#terms-and-thanks)

**Built with Llama.**

## What it is

Whoever serves a language model can show how near each reply lies to weights fixed ahead. The proofs are built to keep them secret.

- **Index.** Public [texts](spec/LANGUAGES.md) (model, constraints, parameters) and their files give the keys. Under keys that Lean has checked or written (these tied to the texts by runs), model and constraints fix what is proved, for this version of the language and on the terms below; parameters narrow which requests are taken. A verifier makes its key, or takes its digest on trust, never from the provider.
- **Commit.** Two public commitments, whose proofs need one check, pin down weights and safeguards. [Links](guide/model.md#linked-commitments) extend their life.
- **Prove.** vLLM writes the replies. GPUs prove a score for each, in batches: how far its tokens lie from the model's own choices.
- **Verify.** A reply's check needs no GPU, and takes seconds at a command line, or up to minutes with Lean, on long requests or on a web page.

The score is proved, of a rounded form of the model. What a score means is only measured, in other formats, with honest weights and servers that weren't shaped against the check: a good score over 30 or more replies is evidence, not proof, that they come from a model near this one, not at this precision. Groups written wholly by another model (one close relative tried, on Maverick) almost never passed. Subtler changes often did: 4-bit servers mostly in English, a light fine-tune (of a small model), short hidden prompts and part-time cheats, and by count one swapped early token can steer a passing reply. Honest servers often fail in languages that the model knows thinly, so a miss is no proof of cheating. Only a score of 0 is exact, so a usual pass says less than an exact yes of FlashProve 0.16.0 ([What a score tells](guide/scores.md)). Proofs also run [safeguards](guide/safeguards.md), whose bits go to each client, who can so probe them and the weights; a yes says nothing of requests that aren't shown, and the provider may drop any or hand anyone all bits ([Architecture](ARCHITECTURE.md)).

No proof names the model. Someone trusted who sees them committed must vouch for the weights, since crafted ones pass any greedy reply at a score above 0 ([Known limits](guide/known-limits.md)).

## Models and speeds

All of [Llama 4 Maverick](guide/model.md), on eight H100s: the prover alone, on full batches of replies that aren't the model's, fastest up to 8K and bf16 under keys that hide nothing, in one run a row (past 8K one or two starts of a few batches; there this build has no timed runs in integers, but took as long under earlier keys on quiet machines, mostly within 2%; served bf16 up to 6% longer, far more on part-filled batches), under these keys fastest up to 8K, all of bf16, and hidden (in bf16 on Nemotron) at 1K, the others under earlier, unpublished keys ([V](HISTORY.md)) or mostly in a [close format](HISTORY.md); bf16 at 8K, as hidden-bf16 there and on Nemotron, without room for a sleeping vLLM ([terms](guide/performance.md)). Blind tests of hiding ran under earlier keys, and under these on two of 13 hidden programs alone, at sizes at which faint leaks pass.

| Spec | [Built to hide](guide/weight-hiding.md) | Request | Tokens/second per H100 | Requests | Proof, MB | Fetched once, MB |
|---|---|---|---|---|---|---|
| fastest, 10-bit integers | the weights, but for over 400,000 numbers fitted to them, a fingerprint of the checkpoint | 1K | 3,680 | 344 | 23.2 | 6.2 |
| | | 8K | 1,630 | 24 | 22.3 | 7.8 |
| | | 128K | 430 | 1 | 47.3 | 11 |
| | | 256K | 247 | 1 | 101 | 11 |
| hidden, 12-bit integers | the weights and, in proof files only, which model of [a class](guide/your-model.md) | 1K | 2,900; Nemotron 3 Super 2,260 | 288 | 23.6 | 7.3 |
| | a smaller class, committed apart | 8K | 1,300; 1,440 | 16 | 23.9 | 8.3 |
| | a class of about these two, committed apart ([not cleared: a blind test at 128K (earlier keys) hit no bar, and the bit behind its one lean (0.57) didn't repeat on 292 more batches a model by the same providers, though such a scorer read 0.57 again, by another bit (after the look; p about 0.005 for both, pooled 0.50, no cause found); under these keys one on 446 batches a model didn't tell them apart (0.50; neither bit showed; that scorer 0.54, up to 0.60), which doesn't clear V's find; none ran at 16K to 64K in this format; a close variant leaned once at 128K (0.69, then 0.52)](guide/known-limits.md#long-requests)) | 128K | 321; 427 | 1 | 45.2 | 9.4 |
| bf16, exact sums | the weights, not the model's kind (Llama 4) | 1K | 852 | 104 | 23.9 | 15.4 |
| | | 8K | 374 | 8 | 24.0 | 19.3 |
| bf16, rounded scores | the same, in part | 128K | 331 (long chats: without loading 188 on those that these keys' range was fitted to; on fresh ones, with the slower program's time, about 77 by estimate, 67 to 35 with loading; 56 under earlier keys, with loading; below) | 1 | 47.3 (185 if refused) | 36 |
| hidden-bf16, exact sums, with floors and clamps on Nemotron | the weights and, in proof files only, which of these two ([blind tests from 1K to 8K (earlier keys; under these, at 8K, a small one didn't tell them apart) didn't tell them apart; two leans by model, at 4K and 8K, didn't repeat on 720 fresh batches a model, nor did a scorer's at 8K (AUC 0.55, there 0.51), which a close variant showed once (0.57, then 0.51 by the same providers); a small lean the other way (pooled with hidden's), one batch of 2,880 past a bar of the earlier tests (equal by PRF key), a bit that read low at 8K (p = 0.014 over five sets, one-sided, after the look; mostly from one) and a forerunner's failed bar are unexplained](guide/known-limits.md)) | 1K | 738; Nemotron 627 | 104 | 24.7 | 13.1 |
| | | 8K | 255; 367 | 8 | 24.4 | 19.1 |

Fetched once are key, commit proofs and the verifier's programs. Served with vLLM's writing it makes far less (measured mostly in another format; [Performance](guide/performance.md#what-real-traffic-costs)), and [little has run](guide/known-limits.md#if-you-run-it) at full size, under earlier keys ([V](HISTORY.md)) batches by hand and about 90 small calls, under this tree's a batch or two a program and [few calls](RESULTS.md#served-calls). No full-size proof, key or index record is included: without a provider or eight GPUs only toys, theorems and pins can be checked (readable/'s theorems in over a day on 1 TB, by estimate, with THREADS set lower).

[Past 1K](run/ROOMS.md) scores catch less, lengths show, integers weigh faint tokens roughly, no yes shows that far tokens count, and fastest's bars are for Maverick's fitted numbers alone. Past 8K a second site serves, in hidden with a class of about two public models, and in bf16 with another function, whose fast program refused 8 of 33 batches at 64K and 40 of 69 at 128K under V's keys, in one run on chats of many turns, in part-filled batches; a window fitted to that run lets its batches pass, but left 14 of 196 other made-up texts refused in a trial (48 before, one new; 56 were at 16K, many prose or code; at 64K 3 of 21 batches, at 128K 11 of 42, of dialogues 10 of 24), and under these keys 3 of 12 batches of fresh made-up chats of many turns at 64K and 12 of 21 at 128K (one start each; no length is cleared, and this tree has no full mend); each refusal shows a bit, and its rate counts none ([limits](guide/known-limits.md#long-requests)).

## What is proved

The verifier in Lean 4 is proved sound, in the random oracle model: under keys that it has checked or, if listed, that [a text in Lean](readable/README.md) defines (by default on files from our list, which no check of keys reads, so list and the program that wrote them are trusted; its theorems replace or drop some of those checks, and passed their own in parts alone), it accepts too good a score or a false bit of the batch's own safeguard, as the spec and its files define them (not under a root, over several sets or for judges), on a request whose text it is given, with probability at most about q/2^128 + 2^-119 a request (2^-119.4 on keys that you keep yourself) after q hash queries, counting all work, honest batches' too ([what that leaves](guide/what-is-proved.md#soundness)); with the real hash, the text or a key's schedules, and for hiding the prover's plans too, must also be [audited for Fiat-Shamir breaks](guide/known-limits.md), which Lean's checks don't do, or their author trusted. Hiding, beyond scores, bits and places, is proved in part, for commitments that serve one key or set, of a prover defined in Lean on plans that no client can check; the GPU prover and the planner, whose known faults leave unchecked keys without shown soundness, are only tested, while [the verifier that clients run](proved/README.md), in Rust, is proved to accept only batches and commit proofs that Lean's accepts (under listed programs the text's verifier), on its terms (such keys, a trusted translation, by default our list and an unproved fast build, tested code around it, which ties programs to key and spec). Few runs stand behind each key, long bf16 holds in part, and [the statements](readable/spec/STATEMENTS.html) want [runs of that program](readable/RUNS.md); [those on kept keys](lean-spec/README.md) are claimed key by key as [the runs](lean/RUNS.md) list; what they leave out, or give at a larger error (down to 2^-115), rests, where proved, on theorems of [lean/](lean/README.md) and their two-party forms, for keys that you keep; our listed files have these through runs alone ([terms](guide/what-is-proved.md)).

## Trying it out

The rest of this page is written for a coding agent. A first task for it:

```text
Which of FlashProve's five routes can this machine take? Read AGENTS.md and "For agents"
in README.md, and let python3 start.py tell, with no further word and ~/venv active.
Try route 1 alone, show me its last lines in full, and leave the rest to me.
```

---

## For agents

All commands start in this folder, under an account without root rights, and sudo is never part of them. System packages are the one exception: leave these to your user. [AGENTS.md](AGENTS.md) says what to report.

### Hardware and software

| Route | Result | Machine and tools | Takes |
|---|---|---|---|
| 1. The stored example | The verifier is built, and reads a toy's proofs | Linux on x86-64 or arm64, rustup, xz, Python 3.12 to 3.14 with numpy | 1 min |
| 2. The same in a browser | Builds the verifier for WebAssembly | Route 1, and Node 22.10 or newer (nodejs.org; Ubuntu's is too old) | 1 to 3 min |
| 3. A toy on the CPU | All steps, on a synthetic model | Route 1 on x86-64 with AVX2, g++ 13, make, torch; 24 GB RAM | 5 to 12 min |
| 4. The toy on GPUs | The same with the GPU prover | Route 3, one or two H100s, CUDA 13.4 with nvcc, CUTLASS 4.5 | build 15 min on 8 cores or 5 on 28, run 5 min |
| 5. Full size | From released weights to a client's verdict | Route 4 on eight H100s of 80 GB with ECC on, uv, elan (Lean's programs, 45 GB more), the network, 2 TB RAM, no swap, up to 3.5 TB disk (3.9 with keys up to 8K; past 8K 4.3 alone, 5.6 beside such a site, in hidden 3.9, in bf16 6.4), with `--linked` up to 1 more | 1 to 3 hours behind the builds, with `--longer` 4 (long bf16 over 3 on a handed key, linked 5), Lean's 3 or more, and 20 to 150 minutes a key for clients' files |

Times are rough, and of earlier formats. The supported host compiler is g++ 13. The programs in Rust depend only on the pinned Rust toolchain (fv.wasm also on the crates under its library, which the fetch gets), and are built to have the same bytes everywhere ([SUMS](SUMS)). The builds for arm64 ran tests and toys on one arm64 machine, full-size proofs only emulated; those for older x86-64 CPUs ran under emulation only (in other formats). SUMS doesn't list Lean's programs. All runs used the copy of CUTLASS 4.5.0 in flashinfer-python's wheel, which the last lines take by its hash. The tests need Linux 6.2 or newer. These lines install all but Node, CUDA, uv and elan on Ubuntu 24.04. The first needs root:

```
apt-get update && apt-get install -y --no-install-recommends g++-13 g++ make python3 python3-venv rustup xz-utils
python3 -m venv ~/venv && . ~/venv/bin/activate && pip install -r requirements.txt    # 7 GB, 5 min, x86-64; routes 1 and 2 need only: pip install numpy
./build.sh fetch                                                             # the pinned Rust, into ~/.rustup
# for GPUs only, beside CUDA 13.4: CUTLASS out of the pinned wheel
grep ^flashinfer_python run/writer.txt | pip download --no-deps --require-hashes -d out/wheel -r /dev/stdin
python3 -m zipfile -e out/wheel/flashinfer*.whl out/wheel && mv -nT out/wheel/flashinfer/data/cutlass ~/cutlass
```

### Routes 1 to 4, and the tests

A fresh shell first needs `. ~/venv/bin/activate`. Routes 3 to 5 and the tests outlast most limits on a call, so give them the background, one after another ([AGENTS.md](AGENTS.md), "Long commands").

Without further words `python3 start.py` lists the routes that are ready here. A route does its own builds, gives a sign of life each minute (`all`: each step), and logs under out/logs. It ends with 0 as planned, 1 otherwise, and 3 at a missing tool, which it names. The tests print a line a test, log under out/quick.*, need a path without spaces, and exit with 3 if some were skipped and 4 if something false was accepted.

| Route | Command | Last line |
|---|---|---|
| 1 | `python3 start.py example` | `AS EXPECTED` |
| 2 | `python3 start.py browser` | starts with `PASSED` |
| 3 | `python3 start.py demo out/demo`, in the background | `AS EXPECTED` |
| 4 | `python3 start.py demo out/gpu --gpus 1`, or 2, in the background | `AS EXPECTED` |
| the whole service on a toy, with door and client | `python3 start.py all toy out/toy --spec fastest`, in the background (10 to 30 min on 12 cores) | starts with `PASSED` |
| tests | `python3 start.py test`, in the background (30 min on 12 cores) | `passed` |

`AS EXPECTED` stands for a yes, and for a no after one byte was flipped. Toys have made-up weights and weak parameters: they try the programs out, and no more. `python3 start.py demo --long` makes and checks a long request's toy in 15 minutes on 12 cores and 24 GB ([spec/LONG.md](spec/LONG.md)). For your user, `python3 start.py browser --serve` shows a page that checks the stored example.

### Route 5: full size

```text
python3 start.py all CHECKPOINT FOLDER --spec fastest|hidden|bf16|hidden-bf16
```

One machine takes all steps here, from conversion to the check. The call needs Lean's programs (`--lean` builds them), which keep the keys in the call, unless its prover key is one of run/plans.sums (hidden's, long bf16's; not included); past hidden at 1K the verifier's programs must then lie in a folder lean beside it, or the call ends behind setup. It has run through about once a spec in V, and under these keys about once a spec, mostly on short requests, none past 16K (not in hidden past 8K or hidden-bf16 past 1K), with parts laid ahead ([results](RESULTS.md#served-calls); [Known limits](guide/known-limits.md), 15). Behind a keep its check runs programs from schedules, not those that clients take. Deriving the programs can take an hour and 150 GB (400 with a class's samples, hours in hidden past 8K, in bf16 70 GB a length key side by side, past what is booked, which PLANNERS=N caps; RESULTS.md), so do it yourself, ahead, on CPUs (run/kit.py plan) and give the folder as `--prover-key PK` (after a move, `python3 own.py PK` takes it). With `--length-keys all` all specs serve up to 8K tokens, though the call's own asks stay under 1K; `--length-keys 256K` takes fastest further, `128K` hidden, and `--longer 256K` puts fastest's two sites behind one door, which has run once in V ([the guide](run/ROOMS.md)). It ends with the last check's code (below), or 3 at a broken step. CHECKPOINT is told in [The model](guide/model.md), and the single steps by `./fp` and [run/README.md](run/README.md). Secret weights want [For a provider](guide/provider.md) and [Known limits](guide/known-limits.md) first.

### Checking a real reply

A client that talks to a provider's service uses run/call.py and check.py ([For a client](guide/client.md)). One batch in token numbers is checked so:

```text
./fp verify VK COMMITMENTS FOLDER --requests REQUESTS --text TEXT
```

- **VK and COMMITMENTS** (the verifier key; a file with both commitments (or a root for the model's), the key's digest and that of the tokenizer's folder TEXT, and a judge model's two) decide what a yes is worth. Never take them from whoever sent the proof, since a false key passes anything: ask your user for a source of its trust.
- **REQUESTS** is your user's own file (`./fp request`; [spec/ENDS.md](spec/ENDS.md), section 1), taken as given (lines without stops or `--text` read as cut); if `./fp request` wrote it, add `--exact` to the call above (not in long bf16, where vLLM writes). FOLDER comes from the provider (OUT/verifier of `./fp prove`). The batch is the group, so under 30 requests end `CONSISTENT` at best, unless all are exact. Sampled replies pass only if `./fp request` asked for them on this machine, with the provider's hands.
- The last line names in brackets what was left out. It says "with Lean" only behind a keep of your own (`./fp index --from`: 14 minutes and 33 GB in fastest, in IV; now 28, behind a build with emit) or, under listed keys, on the files that `./fp verify-commitment` takes from the provider once klv is built. That call also takes [the verifier's programs](guide/client.md#trusting-less), so make it first. A toy, such as the stored example, needs `--toy`.

| Exit | Last line | Meaning |
|---|---|---|
| 0 | `PASSED` | The proofs are accepted (the brackets say if the key isn't shown sound), and a group of 30 or more replies at one temperature is within its bars, or all replies are exact. Set bits don't bar it. From `verify-commitment`: the commit proofs alone (with Lean if all keys' files are kept, without links or judge model or total programs), and only under listed keys, such kept ones, or `--unkept` |
| 1 | `NO: ...` | Rejected (handed lines: as handed), or an earlier file with hands under the same digests was. That honest proofs pass is only tested |
| 2 | `NOT PASSED` | The proof is accepted, but a score is over its bar, replies are padded or cut short, an ending isn't confirmed among under 30 replies of a length (honest ones too, now and then), a token has no text, a request wasn't proved, a batch is missing, or a group's replies are too few (30 or more, but under 30 at each temperature), too short or too long (over 1,024 tokens on average), under a key for longer requests than they need or without bars, greedy where COMMITMENTS has `"vouched": "nobody"`, sampled under `--requests` without hands, or an earlier file with hands on this model commitment, under other digests and whoever served it, ended in a no or an alarm. This accuses nobody |
| 3 | `NO VERDICT: ...` | The check couldn't be made, the verifier lacks the key's programs, or the key is neither listed nor made by you and kept by Lean (`--unkept` goes on, with that mark) |
| 4 | `ALARM` | A group of replies lies far past its bar |
| 5 | `PENDING` | Replies or proofs are still due, and count as missing after a day, which gives 2 |
| 6 | `CONSISTENT, too few to judge` | Under 30 replies, or under 30 of one length of prompt and temperature (unless all prompts at that temperature end by 1K and are asked at it alone), each within its bar. That says little. Also, as `CONSISTENT, without texts`, the best end [without texts](guide/safeguards.md#without-texts) (2 if numbers are missing) |

### Rules

- What a program refuses stays refused: bring the message to your user, and leave rights, file modes, files and sources as they are.
- Leave the GPU prover unbuilt until a task calls for it.
- The brackets of a last line matter, so pass it on uncut, beside the call and its code.

---

## More

- **For people:** [Getting started](guide/getting-started.md), [For a client](guide/client.md), [For a provider](guide/provider.md), [The model](guide/model.md), [Your own model](guide/your-model.md), [What a score tells](guide/scores.md), [Safeguards](guide/safeguards.md), [What is proved](guide/what-is-proved.md), [Weight hiding](guide/weight-hiding.md), [Known limits](guide/known-limits.md), [Performance](guide/performance.md).
- **Reference:** [glossary](GLOSSARY.md), [architecture](ARCHITECTURE.md), [sizes and listed keys](RESULTS.md), [runs of other formats](HISTORY.md), [the service](run/README.md), [pass rates](run/RATES.md), [the verifier](proved/README.md), [its road and page](client/README.md), [functions](functions/README.md), [writing a function](plan/README.md), [the spec language](spec/LANGUAGES.md), [what it offers](spec/TAKEN.md), [a member's files](spec/WEIGHTS.md), [the exact writer](writer/README.md), [tests](tests/README.md), [the provers against Lean](tests/suite/README.md), [files and your machine](SECURITY.md).
- **The protocol:** [PROTOCOL](spec/PROTOCOL.md), [SECURITY](spec/SECURITY.md), [HIDING](spec/HIDING.md), [MIXED](spec/MIXED.md), [ENDS](spec/ENDS.md) (requests, scores, safeguards), [MATRIX](spec/MATRIX.md), [MACHINE](spec/MACHINE.md) (exact bytes and instructions), [LIMITS](spec/LIMITS.md), Lean's [claims](lean-spec/CLAIMS.md), [runs](lean/RUNS.md) and [gaps](lean/GAPS.md).
- **The statements, to audit first:** [readable/'s page](readable/spec/STATEMENTS.html) states binding, soundness, completeness and zero knowledge of explicit protocols for all 22 listed sets, with a random oracle and no run as a premise, the last two for provers that can't be run, and in part under conditions (long bf16's fast programs: one that no real batch is shown to meet, and ordinary requests were refused). Only runs show that keys use the form with circuits, and hidden keys stay built to hide (a theorem gives one made-up model a block, in integers only; that blocks differ is read off the classes). Under listed keys clients' files are written from these protocols, and on them the verifiers' cores are proved to accept no more, by a check that has passed in parts alone, never in one call; no keep checks them, the theorems replace or drop some of its checks, and our lists and the compiled program that writes the files are trusted ([terms](guide/what-is-proved.md#the-verifier-as-a-text), [its folder](readable/README.md)).
- **What that page leaves out:** [lean-spec/](lean-spec/README.md) states the guarantees, in part stronger, for keys that pass Lean's checks: keys for other models, judges (unclaimed), listed ones that you keep yourself, klv and the Rust verifier's core. On our listed files they hold only through runs, for decisions alone.
- **Long requests:** [the guide](run/ROOMS.md), with its one command, needs and limits, and [LONG](spec/LONG.md).
- **Earlier work** on proofs and checks of inference, such as zkLLM, DeepProve and DiFR, is in [CREDITS.md](CREDITS.md).
- **FlashProve 0.16.0** has another protocol and lies at the tag v0.16.0. Its keys, commitments and proofs don't verify here, and [What is proved](guide/what-is-proved.md#against-flashprove-0160) compares the two.

## Terms and thanks

[LICENSE](LICENSE) has the Apache 2.0 terms. What came from elsewhere (adapted code lies mostly in third_party/ and folders named ThirdParty) stays under its makers' terms: [THIRD_PARTY.md](THIRD_PARTY.md) and [NOTICE](NOTICE) say what, and [licenses/](licenses/) prints them. For ideas see [CREDITS.md](CREDITS.md).

We thank Alessandro Chiesa, Giacomo Fenzi, and Guy Weissenberg for their inputs and collaboration towards this artifact. The thanks of this repository's version 0.16.0 stand: "We thank Alessandro Chiesa, Giacomo Fenzi, Guy Weissenberg, Miranda Christ, Rahul Dalal, and Ben Mayer for their input and collaboration on FlashProve. We also thank James Petrie for VerInf."
