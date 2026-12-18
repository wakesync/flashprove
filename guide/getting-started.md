# Getting started

Five routes lead from a check on one CPU to serving the whole model, and [README.md](../README.md), "For agents", lists their needs. All calls start in the tree's top folder, under an ordinary account. Times are rough, and at full size of [earlier formats](../HISTORY.md).

## Who does what

| Party | Holds | Learns |
|---|---|---|
| Provider | the weights and the GPUs | its clients' texts and bits, which it can hand to others without the texts |
| Client | its own prompts, and from someone it trusts both commitments and two digests | its replies, how near each is to the committed model, the tokenizer, which names the model, and the bits that the safeguards reveal of its requests |

The commitments are to model and safeguards, and the digests of the *verifier key* (the programs that the verifier runs) and the tokenizer.

Anyone can make the keys, from a provider's index records or on GPUs (steps 1 to 3 of [ARCHITECTURE.md](../ARCHITECTURE.md)). The provider commits once, with a proof of the weights' format (4), which clients check once (5). vLLM then writes replies, greedy or at temperature 1, with noise from a seed that both sides fix. The prover runs the committed model over a whole batch in one pass, and proves each reply's [score](scores.md) (6). Each client checks the batch's proof with a receipt of its own (7). `./fp` lists one command for each step.

## What this machine can run

```
python3 start.py
```

After the version, each line names a route, and says `ready` or what is missing.

## Route 1: check a stored proof

```
python3 start.py example
```

This builds the verifier and checks examples/stored twice. The end reads:

```text
client: PASSED (the safeguard on trust, without Lean, with the proved verifier on all proofs, its programs taken on trust, its theorem leaves out toys, its fast build in part unproved, tokens, seed and limit as given, one by one, toys allowed)
client, with one byte of the proof changed: NO: ...
AS EXPECTED
```

The brackets say what the check left out, and what [the verifier](client.md#trusting-less) trusts (a plain build lacks the words on the fast one). The example is a *toy*: a small model with synthetic weights and little security. It takes its verifier key and commitments from its own folder, which is fine only for a demonstration.

## Route 2: in a browser

```
python3 start.py browser
python3 start.py browser --serve
```

The first builds the verifier for WebAssembly and runs the page's check of the toy under Node. Its last line starts with `PASSED`. The second serves a page on this machine alone, and says which files to give it.

## Routes 3 and 4: make proofs of a toy

```
python3 start.py demo
python3 start.py demo --gpus 1
```

Both derive a synthetic model's keys, commit to it, prove one batch, on the CPU or a GPU, and check as route 1 does, but by the provider's tool, so the line says "without the proved verifier". Each prints its folder, and the same call with that folder goes on where it stopped.

The whole service can be tried on a toy too, with setup, door and client. Its keys have no spec, and lines that the clients' verifier wasn't asked are usual here. This takes 10 to 30 minutes on 12 cores and 24 GB, or with `--cards` about six minutes on two H100s. Run it in the background if calls have a time limit ([AGENTS.md](../AGENTS.md)). The last line starts with `PASSED`:

```text
python3 start.py all toy FOLDER --spec fastest
```

The single steps, on the CPU, take 17 minutes on 12 cores and 13 GB (run index and commit in the background), and end with `PASSED`. Without Lean's programs these toys too go by the provider's tool. "AUDIT FAILS" and "UNCERTIFIED" behind index, and commit's note on --log, are usual for a toy. The file trusted, commit's last line, stands for what a verifier takes from someone it trusts:

```
d=out/steps; mkdir -p -m 700 $d; echo Hello > $d/text
./fp toy $d/toy
./fp index examples/toy.model examples/toy-served.constraints examples/toy-served.par $d/keys --toy --settings $d/toy/work
./fp commit $d/keys $d/toy/maverick $d/site --safeguards $d/toy/guard --mark $d/mark | tee $d/said
tail -n 1 $d/said > $d/trusted
./fp verify-commitment $d/keys/verifier $d/trusted $d/site/public --toy
./fp request ask $d/site/text $d/trusted $d/text $d/asked --limit 3
./fp run $d/site $d/asked $d/replies
./fp request take $d/site/text $d/trusted $d/asked $d/replies $d/requests
./fp prove $d/site $d/replies $d/proved
./fp verify $d/keys/verifier $d/trusted $d/proved/verifier --requests $d/requests --text $d/site/text --exact --toy
```

The toy's replies are nonsense. The same site serves through its door in 5 minutes more. The first line lays the hands, `--drain` ends behind what waits, and the last line starts with `PASSED`:

```
./fp serve $d/site $d/spool --drain
./fp door $d/site $d/spool --add client c $d/c.token
./fp door $d/site $d/spool > $d/door.txt & door=$!; sleep 3; set -- $(grep -o '[0-9a-f]\{64\}' $d/trusted)
./fp call $d/client open http://127.0.0.1:8471 $d/c.token $1 $2 $3 $4
./fp call $d/client ask $d/text --temperature 0 --limit 8; ./fp serve $d/site $d/spool --drain
./fp verify $d/client $(./fp call $d/client fetch) --show --toy; kill $door
```

## Route 5: full size

Fetch the model's files ([The model](model.md)). Then one command converts, derives the keys, commits, lets vLLM answer some prompts, proves the replies, and checks them as a client:

```text
python3 start.py all CHECKPOINT FOLDER --spec fastest|hidden|bf16|hidden-bf16
```

All take Llama 4 Maverick. Hidden also takes Nemotron 3 Super and [models of its class](your-model.md), and in bf16 others need [other keys](model.md#other-models). Both need transformers. So does `--spec hidden-bf16`, which puts Maverick and Nemotron in bf16 under one key, built to hide which in proof files only; blind tests from 1K to 8K (earlier keys; under these, at 8K, a small one didn't tell them apart) didn't tell them apart, and two leans by model, at 4K and 8K, didn't repeat on 720 fresh batches a model, nor did a scorer's at 8K (AUC 0.55, there 0.51), which a close variant showed once (0.57, then 0.51 by the same providers); a small lean the other way (pooled with hidden's), one batch of 2,880 past a bar of the earlier tests (equal by PRF key), a bit that read low at 8K (p = 0.014 over five sets, one-sided, after the look; mostly from one) and a forerunner's failed bar are unexplained ([limits](known-limits.md), 9).

FOLDER must be new, empty or begun by this call. Build Lean's programs first, or on the way with `--lean`: without them, or a prover key of run/plans.sums (hidden's, long bf16's), the call needs `--unkept`. Plan on CPUs first (README.md, route 5), and take no prover key from others. The call lets Lean keep any other prover key, also of listed keys, and those too with `--lean`, or if the verifier's programs are lacking (7 to 128 minutes more, up to 124 GB a program; in hidden past 8K 140, and nearly two hours on 90 cores and 700 GB; emit then writes clients' files, in 20 to 150 minutes and up to 200 GB a key, with the cards idle). It ends if that fails, and its checks ask Lean only behind a keep, and then run programs from schedules, not those that clients take. With `--length-keys all` all specs serve up to 8K tokens, hidden by another class ([run/ROOMS.md](../run/ROOMS.md)). The last line should start with `PASSED`, and rests greedy replies "on the word of this machine". `--unkept` spares the keep (a listed key still needs the verifier's programs), and on keys that aren't listed adds "an unlisted verifier key: not shown sound until Lean keeps it". Under this tree's keys it has passed about once a spec, mostly on short requests, none past 16K (not in hidden past 8K or hidden-bf16 past 1K) ([results](../RESULTS.md#served-calls)). Under V's it passed about once a spec, with parts laid ahead, in fastest and bf16 with --length-keys all and --published or --linked, and in fastest in one call of 82 minutes from the released weights, with Lean's programs handed ([results](../RESULTS.md#served-calls)). As printed, under a listed key for 1K, it ran in V in hidden and hidden-bf16 alone, with plans handed. [run/README.md](../run/README.md) has the disk space, the single steps and the standing service.

## What these routes show

Honest proofs are accepted, and a damaged one is rejected. They don't show that a proof of something false is rejected, nor that weights stay hidden. Read [Known limits](known-limits.md) next.
