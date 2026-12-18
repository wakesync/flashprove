# The language of constraints

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../CREDITS.md)).

Constraints read what a model computes for a request. A spec has one block of them, which lists what it reveals, and this joins the request. *Safeguards* give bits (Judge that of a second network, the *judge model*), and the *decoding rule* Scored holds the reply against the logits. LANGUAGES.md has tokens, lists, files, digests and the way to keys, and [semantics/constraints.md](semantics/constraints.md) prints the meaning, which lean/KL/Eval* defines.

## 1 Syntax
The block begins with "constraints NAME", or "constraints NAME for MODEL", where MODEL is the last model of the spec's file; neither name is hashed. Then come braces with items, each "name = expression" or "flag = formula".
- A *formula* is made of names, parentheses and the keywords not, and, or, the tightest first: a or b and not c is (a or (b and (not c))).
- Further atoms: a string, private alone or as a call, the keyword flag, and the *taps* layer[n].input, for a nat n, and final.

Four items are fields: start_token: any, nat = any, with which each prompt begins; tokenizer: none, file = none; flag, optional, a formula over bits that stand before it; and reveal, a list of distinct names of bits and scores, or flag. All others are constraints, in any number and order. Each names a constructor below, and its name starts with a small letter, isn't a word of the language (LANGUAGES.md, section 1; formats count), and stands once.

| constructor | fields |
|-|-|
| Probe | at: private, tap, list of taps; weights: format = bytes(2); pool: last_token, any_token, any_token(..), mean, after_question; window: pos = 1; min_hits: int, private = 1; threshold: int, private; compare: sum_at_least, mean_at_least, mean_at_most = sum_at_least; bias: none, private = none |
| any_token | window: pos = 1; min_hits: int, private = 1 |
| Question | length: pos; expect: nat |
| Classifier | prompt_length: pos; expect: nat |
| Regex | pattern (first): string, private(..); on: prompt, reply; control: skipped, read = skipped |
| private(..) in pattern | id: nat, optional; states: pos |
| Saturation | |
| Zero | |
| Piece | |
| Judge | model: file; max_input, prompt_length, question_length: pos; expect: nat; start_token: any, nat = any |
| Scored | unit_bits, clip, padding, outlier_interval, end_bound, max_temperature: nat; noise: gumbel = gumbel; sum_levels, outlier_levels: list of nat and any |

**Short forms.** any_token(..) sets the Probe's window and min_hits, which the Probe then doesn't write. A mean compares as mean_at_least unless mean_at_most is written, and a written sum_at_least is refused. A private pattern without id takes the least number that no other has.

**Canonical form.** "constraints C {", then start_token, tokenizer, the items as written, flag and reveal. at is private or a nonempty list of distinct taps, and a mean shows its compare. A formula is name, (not a), (a and b) or (a or b), where chains group to the left.

## 2 The block
- Weights of probes, questions, prompts and what is marked private are committed. The *served part* is the block without Judge and a flag that reads one. It has one commitment, which batches open. A Judge's prompt and question, and its model's weights, have their own. No text names a commitment: the verifier is told them all.
- A request has the revealed values in the order of reveal. In a proof's integer the flag follows the other bits, and Piece's bit is last. A Judge's bit comes from its own proof, and the verifier works out a flag on it. A score is no bit.
- tokenizer is set just if the block has a public Regex, and control goes with these alone. The file has a line "bytes in base64, space, number" for each token (ENDS.md, section 10), and doesn't begin with "spec 3".
- A Judge's model is the canonical text of a model without variants, named by its block's digest. A block with a Judge alone, which names the spec's own model, is the spec of the judge's key, and isn't served.

**Units.** A probe's weights are integers. In integers so are a tap's entries, steps of a code whose true size lies in the model's scales, so the provider scales the weights.

**In practice.** Checks print the flag as policy. A bit is 1 where it flags, and counts only where the request's holder checks it. The tap layer[n].input lies behind the norm ahead of layer n, and final behind the last norm. In integers both lack the norm's gains and are turned by the converter's fixed matrix, so fit a probe to just these numbers. A public threshold says nothing while the probe's weights are free, and nothing ties a private pattern to an expression. A Judge's bit and a flag on it need the judge's own check, and both models must number their tokens alike. An item that neither reveal nor a revealed flag names tells nothing. A piece's bits speak of the piece alone. Token numbers are the model's input; setup gives the word No the number 3775, with exceptions (ENDS.md, section 9). ENDS.md, sections 6, 10 and 11, has the proofs.

## 3 The decoding rule
The levels list the scores that are allowed, and verifiers refuse what their key doesn't list (ENDS.md, section 3). The level any holds for every reply, and listed keys have it. A score bounds the reply's gaps to the function's own tokens, and doesn't say where it ends: the end bit can't be demanded. What a client makes of scores, alone or in groups, is its own reading and no part of the spec. Without Scored, as in a judge's key, the temperature is 0 and the score says nothing.

## 4 What is offered
These are limits of the prover. check is built to refuse all else by name, but its yes is no proof that keys follow: planner, audit or Lean's keep may still refuse, and few such keys have run (LIMITS.md). Here *keygen* is a model with range_check = keygen.
- Just one Scored and one Piece, which is revealed; at most one each of Question, Classifier, Saturation (in bf16 Zero, since no proof tells of its clamps) and Judge; no item named clear, policy, true, false, rooms, program, total or keep, and no Judge named proof, layout, receipts, room or lean (score and bits are free); nine revealed bits, flag among them, beside Piece and Judge; 63 tokens in a question (28 in shared slots and frames), 1,000 in question and prompt; flags 12 deep, where each not and each chain of one keyword, grouped to the left, is a level; a used token as expect (under vocab, if used_tokens is private), and without a Question token 3775 is used or past vocab; start_token under vocab, and any just in bf16 without Mamba2 and latent.
- *Scored* is revealed, and has 10, 2816, 128, 1024 and 512 in its first five fields, for which clients' readings have their bars. The levels are [0, 4, 8, 16, 32, 64, any] and [0, 1, any], or a start of these. A shorter one, or max_temperature under 256, takes keys with soundness alone, which only fp prove serves, without Judge or pieces. Exact replies alone pass there, and one whose score isn't listed gets no receipt and no bits. max_temperature is at most 320 under keygen with vocab under 2^18, and else 256.
- *Probe:* up to eight, in bf16 one and no pool = mean (public taps there are claimed in part); weights = bytes(2); windows up to 64; public numbers from -2^78 to 2^78 (in int a threshold past 2^64 that all texts meet, without bias and at min_hits = 1, isn't revealed); public min_hits is 1, or more at any_token; a mean has window = min_hits = 1. layer[n] wants all stacks written out with over n layers, and in frames past layer[0] one stack a scheme and a context up to 8191; final goes everywhere. Outside frames d_model (its bound) is at least 5 x (3 max(probes, 1) + max(question, 1) + prompt); a Judge's tokens count for its own model.
- *Regex:* two patterns, counting unused ids under the largest, each with one item a side, where a public pattern is a string with its control; private ones with 64 states, and public ones with up to 64 in the least automaton on symbols that finds a first match (which is no state), not the empty string (a*, ^ and a| are always found, so they aren't revealed), with n <= m in braces, where the last numbers in all braces multiply to at most 4,096 (0 counts as 1), and none has five digits. Beside control = read and a start_token, a control token ahead of the text must change nothing that the expression finds, and it doesn't match the empty text. Outside frames in int, public ones want d_model or its bound in multiples of 512. Line feed and printable ASCII are tokens, and for each byte the tokenizer has a token of one byte that the expression reads alike (the same classes, and word or not, also without \b). Tokens may have equal bytes. Its tokens lie under vocab, and leave out start_token and one token at least. fp draw wants one expect, distinct bytes, five free numbers, and over 300 used tokens.
- *Strings* have one spelling, which check prints: letters, digits, _ and space as they are, other bytes as \xhh in small letters; \m; a set of two or more bytes as rising, longest ranges in brackets (the empty set is [^\x00-\xff], an empty first choice (?:)|a; [0-9] for \d, [a-b], [ac]), or a dot for all but 10; $ for \Z; * + ? where they fit, else {n}, {n,} or {n,m}; no (?i), (?s) or lazy ?; and (?:..) just where it changes the tree, in which sequences and choices group to the right: abc for a(?:bc), but (?:ab)c stays, as do a{1}, a{0} and a|a.
- *Classifier* and after_question want a Question. Classifier takes keygen or bf16 without Mamba2 and latent, whole slots, an even number a card, and keys up to 8,192 that have room for these (TAKEN.md); another expect than the Question's only under keygen.
- *Judge:* it is revealed, and so is a flag that reads it, with all its bits. Its start_token is a number, and expect a token that its model uses. Both models are keygen, each with one unnamed key of 1,024 tokens in whole slots; max_input leaves 36 tokens for a text. Only the service proves such a site, so it wants both lists of levels whole and max_temperature from 256.
- Keys past 8K take at most one Probe, without pool = mean and window. rounded_scores takes it with private at, min_hits and threshold, without bias and after the question, private patterns, and no flag, Classifier or Judge.
- Public patterns beside Mamba2 or latent are taken, but haven't been kept.
- Setup wants all revealed bits 0 on one of its two filler texts. WEIGHTS.md has them. So a revealed flag that reads no Judge can be 0 where Zero and all revealed bits are.
- fp run, prove and the service take only prompts that begin with start_token, or under any with the chat form's first token (WEIGHTS.md, 5), and go on in used tokens, but for control tokens that the chat form doesn't use and that are named like special_7, special_token_7, dummy_7 or control_7 in brackets. Only the service's own pieces have the seed of all ones.
- A key without Question still keeps one row behind the text.

In a class a public tap or pattern, an expect other than 3775, a start_token other than the last token and shorter levels or a max_temperature under 256 can name the hidden model or its tokenizer. check takes them, and prints a note. Bounds on logits, public questions and chats have no words; keys with such settings have no spec, and serve tests.
