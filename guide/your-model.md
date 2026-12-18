# Your own model

The spec hidden is the class "round" (examples/hidden.model), one program for many models, built to hide which of them answered ([functions/menu/FUNCTION.md](../functions/menu/FUNCTION.md)). Who made the model, and whether you may use it so, is yours to check. A member of the published class takes its listed keys. Keys of your own want Lean's keep (`run/lean.py keep PK --own`), by you and by each client ([Known limits](known-limits.md), 2 and 4). Conversions, scores and counts were made on builds with [other formats of proofs](../HISTORY.md#planning-keys-and-other-steps).

## Three calls

| Call | Needs | Says |
|---|---|---|
| `python3 start.py member CHECKPOINT` | config.json, tokenizer.json and the chat template; under a minute | whether sizes, words and chat form fit |
| `python3 start.py member CHECKPOINT FOLDER` | the weights as safetensors, one H100, host memory for the model; at 3 to 14 B weights under 10 minutes and 56 GiB of disk | whether the values fit, and how far the integers lie from the model in float32 |
| `python3 start.py all CHECKPOINT FOLDER2 --spec hidden --converted FOLDER/converted` | eight H100s, and Lean's programs (`--lean` builds them) or the listed prover key ([run/README.md](../run/README.md)) | the client's verdict on served replies |

The first two end in a line that begins with FITS (exit code 0) or REFUSED and the reason (1), FAILED if a step broke off (2), or MISSING (3). The third makes the same tests on its way, also without --converted. Each call goes on behind its last finished step; in the third a person first moves away what a broken step left, which can hold PRF keys. All need the packages of requirements.txt, and the last two the GPU build. None writes into the checkpoint, or runs its code but the chat template, in a sandbox. Requests have up to 996 tokens, with thinking off. The class "rooms" takes up to 8,163: give the first two calls `--class hidden-8K`, and the third `--length-keys all`. One converted folder serves both if the bounds pass. It holds 40 of the 56 models below by sizes, has a commitment of its own, and has accuracy (without proofs) and rates on scores for Maverick and, thinly, Nemotron alone ([its limits](../run/ROOMS.md#up-to-8k-tokens)). The class "far" (`--class hidden-128K`, `--length-keys 128K`) goes from 8K to 128K, for Llama 4's and Nemotron's kinds, and has met Maverick and Nemotron Super alone ([its limits](../run/ROOMS.md#from-8k-to-128k-in-hidden)).

## What fits

- **Types:** those that functions/ints/known.py lists, as transformers 4.57 defines them, beside Llama 4's and Nemotron 3 Super's.
- **Sizes:** 48 layers, 5,600 channels, 262,144 tokens, heads of up to 256 channels, 256 experts of up to 8,192 neurons with 8 chosen, and a budget for each layer that a dense model of 24 B weights in 40 layers fills.
- **Not:** windows under 1,024 tokens, norms on the outputs of attention or neurons, caps on scores or logits, sinks, gates on attention, latent attention, Mamba outside Super's type and sizes of heads, shared experts beside several chosen ones, and quantized files.

Of a list of 218 open models 56 fit by sizes and words (the further counts were made without the fixed tables of angles), and 50 pass the first look as released. 43 have a chat release whose template fits too (10 judged from recall, without their files). Seven fit only as base models, which the safeguard may rule out (below); among them are Llama 3.1 and 3.2, whose chat forms are too long or write the date. A fit by sizes can still fail on trained values, as Llama 4 Scout did: its head allows larger logits than the class. That leaves three of the 71 over 30 B weights: Maverick, Super and Phi-3.5 MoE.

Never edit config.json or the weights to get past a refusal. The folder is then another model.

## The score

Sample texts steer the converter's units and rounding, and others are scored ([run/samples.py](../run/samples.py)). `--samples FILE` takes your own, a JSON string a line, in turn a prompt and its reply: a third steer in place of the stock ones, and the rest are scored. Give texts like those that you serve, with the model's own replies.

The print has the 99.5th percentile of the largest gap between a token's probabilities, and the mean KL, with bf16's beside them. A model is refused if the gap is over twice bf16's or the KL over three times, or on one kind of text three and eight times. Under 0.01 and 0.0001 all pass, and over 0.3 and 0.02 none. The rule on [scores](scores.md) is another, set on Maverick, and can be too kind or too harsh. The bar is a net for wrong conversions: a model that breaks on rare texts, or on texts unlike these, can pass. Of a wrapped config.json only the inner words are tested. The reference is the library's class, so a model whose makers run other code than that class isn't covered.

Empty places of a batch hold a filler text, which the safeguard must clear. A model that doesn't answer No to the question behind either filler is refused too; `--safeguards` names another question (run/guard.py), also for the third call. Five of six base models fell here, so one without a chat template is asked ahead of the conversion.

## What was tried

At full size both Maverick and Nemotron have commit proofs and batches by hand. Under V's keys (RESULTS.md has the new ones) the third call, on a handed prover key and 32 replies, passed about once a model and class (in far the group at 16K; with the longer asks the calls ended CONSISTENT, and once NOT PASSED) ([results](../RESULTS.md#served-calls)). No other member has been proved, but two in [format I](../HISTORY.md#planning-keys-and-other-steps).

Thirteen further models were converted, and read against float32 on 32 fresh texts of 1,024 tokens each, 24 of them with the model's own words. bf16 is the library's, with the head in float32. The converter's rules were fitted on most of these models, and five rows are of a second or third try. Seven joined. With the fixed tables of angles only Phi-4 was filled again, and fits.

| Model | Gap | bf16's | Outcome |
|---|---|---|---|
| Phi-4 | 0.014 | 0.020 | fits |
| Phi-3.5 mini | 0.024 | 0.052 | fits |
| Phi-3.5 MoE | 0.113 | 0.128 | fits |
| Mistral 7B instruct v0.3 | 0.016 | 0.024 | fits |
| Granite 3.3 8B instruct | 0.032 | 0.056 | fits, after a change to the converter; texts read once before |
| Granite 3.1 3B-A800M instruct | 0.095 | 0.111 | fits; an earlier try on other texts had 0.136 and 0.139 |
| Salamandra 7B, base | 0.012 | 0.021 | fits |
| SOLAR 10.7B, Mistral Nemo, Falcon3 3B, OLMoE, Granite 3.1 1B-A400M, all base | 0.50 to 0.87 of bf16's | | refused at the safeguard's question |
| Llama 4 Scout | 0.088 | 0.098 | refused for its head |

Other CPUs may give other files.

## A spec of your own

A spec in one of the four schemes is meant to go to keys by the same steps as a listed one, if it keeps to [what is offered](../spec/TAKEN.md). **Expect refusals.** In V an AI system wrote three sets of specs apart, from these pages. Of those named ahead none of four got from text to accepted proofs, then one of six that we named, mostly for rules that no page had, and then, behind mends that mostly refuse sooner, four of four that their writer named. The last were plain specs on made-up weights, and the writer could ask about gaps ([results](../RESULTS.md#specs-written-blind)).

Write a source in standard words ([section 6](../spec/MODELS.md)) with constraints, let `./fp lower` write spec and files (`--numerics` picks the scheme, `--context` a shorter context, as 1024 for the sources in examples/, and `--like` a class; a class in int_general has no source), read them, add parameters, and take the single steps of [Getting started](getting-started.md): `./fp check`, which refuses by name most of what isn't offered, also in what lower wrote, `index --cards` (or a second call with `--from SITE/public` behind `commit`), which gives no keys unless Lean keeps them, `commit`, `run`, `prove` and `verify`. Each client must make and keep these keys too, and all need the whole `run/lean.py build`, with emit (three hours, 45 GB of disk). The bars on scores weren't read on them, and past 1K only exact replies pass.

| Spec | Programs | Example |
|---|---|---|
| int_transformer with range_check = keygen | hold all numbers, which are public, as in fastest | fastest.model |
| other specs in integers | are sized by the bounds, in the formats of hidden; the commit proof holds each public value by an equality ([Derive](../spec/COMPILER.md)); a public architecture runs at a class's speed | hidden.model, maverick-public.model, nemotron-public.model |
| bf16 | the same, in bf16 | bf16-alone.model, maverick-bf16.model |

- **Hiding.** Keys show all that the spec makes public, so a spec written around one model names it, and so do fitted numbers; check prints notes on some of this. A model hides among the spec's members at best, which may be few ([terms](weight-hiding.md#the-protocol)). Lean shows hiding and completeness only if `index --hiding` passes, which not all texts do. No blind test has met such keys.
- **A yes of check** doesn't promise keys: planner, audit or Lean may refuse, and cards may lack the memory. A public Maverick in hidden's formats filled them (80.8 GB, format III). A class without budgets is sized for its largest member, and one with fewer kinds of blocks wants its own file of constants.
- **Converters** (`./fp convert WEIGHTS DIR MODEL`). int_transformer takes any shape of the type llama4_text, int_hybrid any nemotron_h in its forms of layers, and bf16 those that fit the text. Other shapes than the two releases were tried on made-up weights alone: logits 0.3 to 6% off floats, and toy proofs on CPUs, but not in int_general. In hidden's formats narrow models clamp (5% off at a width of 2,048, 20% at 1,024, 40 to 60% at 512). One narrow member of int_general missed the bar above by a fifth, and near ties of a router that picks one expert can miss it in int_hybrid. Dense Llama, Mistral, Phi and Granite have no converter for public numbers, and go into int_general or bf16. `python3 -m statement.source CHECKPOINT` prints a source, but has no words for norms of q and k, LayerNorm, yarn, longrope or sizes by layer.
- **Members.** The GPU prover serves fewer than the ranges admit, and the keys may admit others than the converters write, from a provider's [own files](../spec/WEIGHTS.md) (commit takes these under keygen, else only as made-up weights). The test ahead of the commitment skips files over 2 GiB, so a miss there shows only at the commit proof.
- **A trial on CPUs,** without weights or proofs, for a key without a name: `./fp draw TEXTS D`, `index TEXTS K --prover --unkept`, `commit K D SITE --drawn --bare --unkept --mark M` and `eval MODEL CONSTRAINTS SITE/private/weights REQUESTS` (specs in integers but keygen add `--words`).
- **Runs.** A close tree, under an earlier mark of Lean's build, planned and kept one key of one's own at full size, on fastest's model (26 minutes; two batches by hand were accepted, on cut replies without a pass; under its root --once gave no verdict). The rest is of [V](../HISTORY.md). Four small specs of our own, one a scheme and three with equalities, went from text to verdict with made-up weights (tests/unseen.sh; eight H100s, with Lean, two exact replies each, a close tree and build, no check of hiding). We had used them while mending. Of trained models Nemotron served 32 replies once under nemotron-public.model, which passed with Lean (32 minutes behind the part without cards, on handed keys). So did one call of Maverick, under a key with all its numbers public (49 minutes, on a handed keep, the file cache emptied by hand). For maverick-public.model Lean passed schedules and hiding (54 minutes; no crowd, no index records, no proofs). Other formats have [a few more](../HISTORY.md#planning-keys-and-other-steps), under tolerances. See the [claims](what-is-proved.md).

## A type that isn't listed

1. Read the library's class. Each of its steps must be one that functions/ints/FUNCTION.md ("The wide frame") lists. If one isn't, the class can't prove it.
2. In functions/ints/families.py, let `sites`, `modules`, `paired`, `turning` and ROUTERS find its norms, neurons, rotary pairs and router.
3. In functions/ints/known.py, list the type, each of its words as read, idle or allowed at some values alone, and the names of its tensors.
4. Add it to FAMILIES in tests/families.py with every word at an unusual value, and run `python3 tests/broad_families.py TYPE`. The logits must be within 5%; a misread is off by 10 to 140%.
5. vLLM must serve the type (run/write.py).
