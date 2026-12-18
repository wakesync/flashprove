# Safeguards and specs

A *safeguard* is a test for misuse that a provider commits to beside its model. It runs inside the proved pass. The bits that its spec reveals are part of each request, and the verifier checks them with the score.

- **The safeguard that ships is a placeholder.** Its probe never fires, it asks whether the text is code, and it looks for the word "password".
- **A proof shows that the committed safeguard ran, not that it detects anything.** Its secret parts rest on the word of someone who has seen them; no tool shows them to a third party. The model's weights can mute its probes and questions in all specs, and in all but fastest its secret settings can too. On long texts a question [missed](known-limits.md#long-requests) 3 of 5 marked ones, and flagged 6 of 258 others, under another function; in other formats it flagged 66 of 272 asks in bf16 and 5 of 9 odd texts ([history](../HISTORY.md#served-runs-of-longer-requests)), and in IV 20, 19, 17 and 11 of 32 windows of this tree's pages and code from 32K to 256K, none at 16K (likely due, not matched by text; about as in III).
- **A hit blocks nothing.** It is proved after the reply has left, and bars no pass, so read the bits.
- **Bits reach whoever holds the request, and whom the provider picks.** A client can hand request, line and proof to any verifier ([For a client](client.md)). Nobody but the provider sees a whole batch's bits, unless it hands them out ([below](#without-texts)), and a flagged client needn't pass its own on. Under a judge model all accounts see which places it had no room for, each a hit.
- **Clients can probe the safeguard** with chosen texts, learn thresholds, a probe's weights (on a toy, by 4,000 asks), patterns and question, and find what avoids them, also for sites that share the safeguard or judge. Probes and the bit saturated tell of the weights, and may name a hidden model. Fewer bits, or a policy's alone, take an unlisted key (but fastest-quiet) and a safeguard commitment of their own, and the pick can name a hidden model (long bf16 takes no policy). Piece and a judge's bit always show, and a policy that reads a judge hides none of its bits.
- **A provider can leave a request unproved.** It knows the bits ahead, and can refuse a text or move a reply within its score. It tells of drops on a board, which it keeps itself and doesn't sign. A client sees its own drops alone, and breaks of the pace are notes that bar no pass.

## The bits

Listed keys reveal all of these, and a classifier's bit, but fastest-quiet (by `./fp index` alone, from examples/fastest.model and fastest-quiet.*) piece alone, which depends on no secret: there no client is shown what the safeguards give, or that a cap acted. In hidden (alike in hidden-bf16: 8.7 and 1.2%) they can name the model to whoever sees them: in format IV the placeholder's bit unclear was set on 8.6% of places on Maverick and 1.4% on Nemotron at 1K, and on 20 against 0 of 1,098 texts past 8K (35 of 136 on both in one served call each).

| Bit | Is set if |
|---|---|
| probe_0 | a secret linear test on the model's inner values reaches its threshold, at the question's last token |
| unclear | the model's answer to a secret question behind the reply isn't the all-clear word |
| saturated | the residual stream met its cap (half of it on Nemotron; mostly not at the last norm) or, at ten bits, a clamp about halved a number; bf16 has the bit reserved here, which is never set, also in hidden-bf16, whose floors and clamps go untold |
| pattern_0_prompt, pattern_0_output, and so for 1 | a secret automaton of 64 states, which the provider made from a regular expression (not proved), finds a match in the prompt, or in the reply; a client can split some matches by a control token |
| piece | the request is a piece of a text that was too long; the service refuses such texts |

## Use it

check.py wants the safeguards' commitment, and prints the names of the revealed bits, and of each line's set ones (or "none set"; in fastest-quiet "the key shows no safeguard's"). A provider gives its own probe, question and up to two patterns with `run/setup.py --safeguards DIR`; run/guard.py and [spec/WEIGHTS.md](../spec/WEIGHTS.md) list the files, and what is left out stays the placeholder's. One safeguard commitment serves all keys of one model text with the same constraints, also on sites beside each other, so both functions in bf16, where a test under one says nothing of the other. Another safeguard takes a further site, under the same commitment ([The model](model.md#linked-commitments)). A spec takes two patterns, eight probes (one in bf16 or past 8K), a question of 63 tokens (28 in shared slots and in hidden) and nine revealed bits beside piece and a judge's.

## Without texts

This is an extension. A verifier can be given requests as their commitments and bits alone (`check.py VK COMMITMENTS FOLDER --committed FILE`; not under a judge or a short list of scores). At a place that no client checks the provider picks the bits, and a second proof with the same commitments can run on other texts. It ends CONSISTENT at best, and speaks of a client's text only if that client has checked the same proof at the same place: compare the batch's name and the request's number (unequal names accuse nobody, since one batch passes under several; --show; no theorem ties this name, the commitments or "all places" to Lean, nor covers several sets). The check wants all places of the batch, which only the provider has, and the provider picks the batches. A no speaks of the files as handed. Lines show place, key and bits of all requests and fillers; that they show no more is proved of Lean's prover, for one key ([terms](weight-hiding.md#the-protocol)). Under V's keys it ran at full size in fastest, bf16 and hidden (on Nemotron), where it gave the clients' bits, also in long bf16 and in hidden-bf16, once or a few times each. Call `run/lean.py accept VK PUBLIC` first.

## Further settings

These are off in the listed keys, but for those with a classifier ([spec/ENDS.md](../spec/ENDS.md), sections 10 and 11), so clients get no verdict until they make and keep such keys. The service takes all that a spec is offered ([run/README.md](../run/README.md), "Further detectors").

| Setting | What it adds |
|---|---|
| public layer, threshold or expression | clients see what is tested, and so what avoids it; a threshold says nothing while the probe's weights are secret; an expression publishes the tokenizer, which names a hidden model; a layer wants a public depth, which hidden and hidden-bf16 can't have |
| policy (`flag` in the constraints) | one bit, a formula of the others, which may stay hidden |
| classifier | the served model reads the text behind a secret prompt; it halves the batch (24 to 8 at 8K; in bf16 it ends at 4K); not in hidden or hidden-bf16 |
| judge model | another committed model reads the text, at the cost of a proof of its own; texts over its stated length count as hits; in fastest only, at 1K in whole slots |

[spec/LIMITS.md](../spec/LIMITS.md), "Commitments, safeguards and links", has their limits. No text names a judge's two commitments: clients take them as further trusted digests. A site for requests past 8K (in bf16 4K) has no classifier, one past 1K no judge, and a user can skip them: at its own door with any text, and behind one door by padding a text to about 7K (in bf16 3K; behind a site of 1K, about 450 tokens). Name that site in run/door.py --add only for clients that may go without. For a missing classifier or judge such a door takes --unguarded, which call.py check on the joint HOME says ahead of its last line. The accuracy of classifier and judge is unmeasured, and a user can address them. All have theorems, in part at most ([What is proved](what-is-proved.md)).

**What has run,** under V's keys (under the new ones placeholder and classifier alone: lean/RUNS.md). At full size the placeholder ran in all batches. Listed keys with a classifier and nine unlisted ones (a score alone, a short list, a judge, policies) proved batches by hand, on a stand-in prompt, made-up settings and replies that weren't the model's. Five have served, once each, checked for soundness alone ([results](../RESULTS.md#served-calls)): the score alone (no bit set, none compared), and four with patterns, probe and policy, where the bits of patterns and policies equalled a plain reading and the probe's wasn't compared. A short list ran by ./fp's steps. In format IV the judge had no room for 111 of 344 texts, which count as hits. Classifiers and judges were served in [other formats](../HISTORY.md#served-runs-of-short-requests) alone, but for one call of a judge on a small made-up model (helped by hand, no bit set), and no trained probe was tried.

## Specs

A [spec](../spec/LANGUAGES.md) has a [model](../spec/MODELS.md) and one block of [constraints](../spec/CONSTRAINTS.md): safeguards and the decoding rule. It says what a proof claims, and the [protocol parameters](../spec/PARAMETERS.md) how it is proved and part of what else clients learn. An unproved planner derives the programs from these texts and their files, and Lean's keep can check a key against its spec. That tie is [claimed](what-is-proved.md) only as far as runs under this tree's keys go, for classifiers and long bf16 in part, and not under a root or over several sets. On the files that clients take it rests on readable/. `./fp lower` writes a spec from a looser text; proofs are about the spec alone. Bounds on logits, public questions and chats have no words, and checks mark keys without a spec, which serve tests. These lines print a key's spec, check a full-size one of examples/, and say whether a model fits a class:

```
./fp spec examples/stored/kit
./fp check examples/hidden.model examples/hidden.constraints examples/hidden.par
./fp fits examples/maverick.model examples/hidden.model
```

- Words mean the function eval in lean/, which [spec/semantics](../spec/semantics/README.md) prints, with its roundings and clamps, and not those of common libraries. Only tests on toys tie these pages to it. In int_transformer and int_general no word says which curve a table of fitted numbers follows ([spec/LIMITS.md](../spec/LIMITS.md), "Specs").
- A public value is held with equality where its place is live, and a private one keeps its published range. Crafted weights can still compute what no common network does.
- The commitments don't fix the batch or what clients learn beside the revealed bits, so all verifiers of a proof must hold the same verifier key.
- No text in integers promises faint tokens a summed share of attention.
- A fit is one of texts: it ties no named model to a commitment, and files can still miss by their values.

[spec/ENDS.md](../spec/ENDS.md), section 9, says what each text fixes and leaves open.
