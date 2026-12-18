# The two ends: requests, embedding, head, score

Sections 1 and 2 belong to the machine and are exact. The rest is ordinary constraints (functions/ends/). LIMITS.md says what has run. The counts of clamps in section 6 were read on builds of other formats (HISTORY.md), whose functions up to 8K this tree is built to keep. Equal scores that show it for format IV: fastest on 863 lines in whole places (623 at 1K, 152 at 2K, 64 at 4K, 24 at 8K; run/RATES.md has the terms).

## 1 Files
The prover reads **requests** (--requests FILE), one JSON object a line. Line i, from 0, is request i, unless it has a key "number":

    {"prompt": [token numbers], "reply": [token numbers], "seed": "64 small hex digits", "temperature": 0 to 320}

Neither list is empty. The temperature counts 256ths, and 0 is greedy. Let x be the prompt followed by the reply, P the prompt's length and n that of x. A request's *bytes* are P + 9 | seed | temperature | the prompt | n - P | the reply, each number a u32. A number that no request has gets 8 zero bytes.

A client's own line may also have "limit", the most tokens that it allowed, and "stops", its model's end tokens. A reply that ends at neither counts as cut (section 3). check.py also reads "hand", "mine" and "share", from which the seed must then follow (run/README.md, Seeds).

The prover writes **receipts** (--receipts FILE): each request's line with the keys "number": i, "score": [G, K, E] and "receipt", in hex. With a safeguard the provider adds "bits", the integer that the safeguard reveals of this request (section 6), and "opening", in hex. Score and bits belong to the request, receipt and opening to the proof. A client gets its own line. The verifier reads any number of such lines (--receipts FILE) and checks each. It refuses an empty file, a line that lacks bits or opening, or has them without a safeguard, and any key but these nine, extra, shared, stops and limit. With --requests FILE it takes only number, score, bits, receipt and opening from a line, and the rest from the same line of the client's own file.

## 2 Instructions
- **layout** {out: a list ("each"), spans}, ahead of "batch" in programs whose requests share slots (section 5). Its bytes are all entries as u32, card after card. They aren't in the proof: "batch" writes them to --layout FILE, from which the verifier reads them. With s = j mod spans, the verifier rejects unless every entry j is s or, for s > 0, equal to entry j - 1. With "least": [one number for each span] it also rejects an entry under least[s]. The prover's entries are s, but that request (slot x cards + card) x spans + s puts its s in that card's entries from slot x spans + s on, min(ceil((n + e) / 32), spans - s) of them, where e is its line's key "extra" (default 0). Requests don't overlap.
- **batch** {count, salt, stacks, masks: spot, verdicts: spot (only with a safeguard)} fixes all requests and masks before the first challenge. For each i < count take the blocks A, B, C = 3i, 3i + 1, 3i + 2 of the secret stream ("proof", salt), with C's halves C0 and C1. Put

      own = A's first 40 bytes | masks[i],   reply = B's first 40 bytes | 20 zero bytes,   read = C1 | verdicts[i],
      seal = H(own | H(reply; 23) | the request's bytes; 6),   name = H(C0 | 32 zero bytes; 26),   lid = H(read; 24) or 32 zero bytes.

  seal is the *request commitment*. Leaf i of a tree is H(seal | name | lid; 22). Write its root and 32 zero bytes. Then chain("batch", plan | the index's ID | its sample | the layout's bytes | the first stack's statement | options | these 64 bytes | the second stack's statement). "index" stands last among the stacks, and a program without one leaves out those 32 and 32 bytes. The statements of the other stacks (MACHINE.md, section 5), in their order, are padded with zeros to 192 bytes, of which the first 96 go ahead of the options. The verifier rejects unless the 32 bytes are zero. The plan, or program digest, is the header's, or else its "written" (MACHINE.md, section 13) or the hex digits of H(the program file; 9), then those of the header's "texts", if any.

  With the leaf's siblings as path, the *receipt* is the byte 0 | u32 i | name | lid | own | reply | path, and the *opening* u32 i | seal | name | read | path. The prover writes {"number": i, "opening": in hex} for every i to --openings FILE, which stays with the provider (but see section 6, Without texts).
- **receipts** {first, count, in: spot (shared field)} (prover) writes the lines of the requests first + j, j < count, with the score in[3j .. 3j + 2].
- **input** {first, count, rows, vocabulary, start (optional), spans (default 1), values: spot, table: spot, w: spot, out: buffer}, a "c" line on shared field buffers. It and the "c" lines up to the next input run only for requests with first <= i < first + count; a request that no input takes is rejected. Let o = 32 (i mod spans). It rejects unless the request is as in section 1, o + n <= rows + 1, all tokens are under vocabulary, x_0 = start if that is given, score and temperature are listed (section 3), and the receipt leads to the batch's root. It also rejects another first byte or number, bytes after the path, a reply that doesn't end in 20 zeros, and a lid without a safeguard (these two in verifier/ alone). Then out, of 5 + 5 rows entries, begins with values[i - first], mask, G, K, E. With x_t = 0 from n on, and row t *judged* if P - 1 <= t <= n - 2, the next 5o entries are 0, and then for each t < rows - o come

      x_t,   x_(t+1),   1 if t is judged,   E if t = n - 2,   sum over v < vocabulary of w[v] D(t, v) if t is judged

  (0 otherwise), where D(t, v) = N(t, v) - N(t, x_(t+1)) + (1 if v < x_(t+1)).
- **reveal** {values: spot, k: spot, bits}, a "v" line on shared field buffers. For each line of receipts, with the number i, the verifier rejects unless the opening has this number and leads to the batch's root, the line's bits are under 2^bits, and values[i] = the opening's mask + k x these. The provider's own check gives --openings FILE. Then every i < count must have one opening, lines need neither key, and the verifier finds the bits (functions/ends/revealed.py adds them to the lines). With a layout each span has its request's bits (in a nested one only the first, and the others 0), and left-over spans some that belong to no request.
- **input** may have "marked": true. Then out has one more entry, which is 1 if all bits of the seed are 1, and otherwise 0.
- The audit wants each number's masks committed ahead of the challenges w and k. A number's errors are 42 x 8 / p and 2^bits / p. The 8 counts the challenges on an entry: its kind, two axes of rows and five of tokens; it is 9 where over 256 blocks of tokens a card take a sixth.

The **noise** N(t, v) is Gumbel noise read from the hash, by the steps of FlashProve 0.16.0 from the word W on. semantics/constraints.md prints it. Programs have a table of its 65,536 values at temperature 256 (functions/ends/gumbel.py; klv computes them and reads no table). proved/ wants every entry x temperature div 256 under 2^15.
1. W is u32 number (v mod 16) of plain BLAKE2b-512(seed | u32 t | u32 (v div 16) | the byte 64). In Lean and proved/ no other input of the hash has 41 bytes and ends so (others of odd length that end so get 42 bytes more); other programs hash whole files as they are.
2. a = min(W, 2^32 - 1 - W), side = a div 2^30, k = min(a, 2^31 - 1 - a), and e is the bit length of k (0 for 0).
3. N = (table[2^15 side + 2^10 e + ((2^11 k) div 2^e) mod 2^10] x temperature) div 256.

Beside its yes the verifier prints, for each request, its number, G, K and E, and its bits.

## 3 What a yes says
Logits, noise and scores count in units of 2^-10 nats; a function's finer logits are rounded down, but those of functions/exact up. A judged row's *gap* is the largest, over v, of logit[v] - logit[x_(t+1)] + D(t, v): how far the reply's token is from the function's own choice under the same noise (DiFR, arXiv:2511.20621). It is 0 only for the first maximum. A yes says that
- the gaps, each cut at the *clip* (2.75 nats), add up to at most G units;
- at most K gaps are over the clip;
- if E is 1, the last token's gap is under half a nat.

The prover rounds a score up to a grade, so that it tells little of the weights. With m reply tokens, G is the first of (m + 128) x 0, 1/256, 1/128, 1/64, 1/32, 1/16 nats that holds, K the first of 0 and 1 + m div 1024, and either is otherwise, and at most, the bound that says nothing (m clips, m). E is 1 only at one of the request's "stops", or if it names none at 2, 11, 200001, 200007 or 200008. This list serves all models, so E doesn't tell them apart, and no client takes it for its model's end tokens. G = 0 says that each token of the reply is the function's own, greedy or sampled, and not that the reply is complete.

A program with the line input has the version of these rules as "score" in its first line (functions/versions.py), and verifier/ refuses any but its own. klv and proved/ read no such number, so klv's build fixes the score. Beside it stands "listed": [L, T], from the spec's decoding rule. Grade a + 7b + 21E has the bound number a for G and b for K, counted from 0 in the order above, and is listed if that bit of L is 1. A score passes if some listed grade has it, at a temperature up to T. Bounds can meet: up to two tokens 1/16 says nothing, and at one token neither do 1/32 and K = 1. Listed keys have all 42 grades, and a judge model the grade 20 alone, with T = 0. Other specs may end either list of bounds early, or have T under 256. The prover still names the first bound that holds, and a reply for which that isn't listed gets no receipt, and so no bits; its client reads it as withheld, with no proof of the cause, so a provider can hold back a flagged reply in the same way. Only run/prove.py serves such keys, without pieces, judges or --committed, and clients read them as keys of another score, under which exact replies alone pass, and no alarm rings. PROGRAM.moves.ends has L and T as its ninth and tenth numbers. The commitment of the constraints names the list, so another list takes a new one. None names the version.

The proof holds for any seed, on which client and provider agree ahead of the reply.

**The reading.** A yes only says that the score is true. check.py takes the request from the client's own record. A reply is *cut* if it has no end token and is under the client's own limit, if the provider cut it, or if a token has no text. Its ending is *doubted* if it has an end token, E is 0 and G isn't. It prints the first of these that holds, with g for G in 256ths of a nat:

| | reading | passes |
|-|-|-|
| a control token inside the reply | no | no |
| the client asked for an exact reply, and it isn't one or is cut | not passed | no |
| g = 0 | exact | unless cut |
| the key's length is more than client/src/road/edges.txt lists for its score and model (1,024 if none, and 0 for another score) | no verdict | no |
| G > 0, and far more tokens than the text needs, unless --take-padded (run/README.md) | not passed | no |
| an end token alone, or a temperature other than 0 and 256 | not judged | no |
| cut, or G is m clips | not passed | no |
| greedy, under --vouched nobody | not judged | no |
| m < 64, and the prompt has over 1,024 tokens, the grade's (m + 128) x 1, 2, 4, 8 or 16 is over 24 m, or the ending is doubted | too short to tell | no |
| doubted | consistent, ending not confirmed | no |
| otherwise | consistent | yes |

Bars go by the listed model text. Under fastest that text names Maverick's fitted numbers, so weights or a conversion that give other numbers, have bars to 1,024 tokens alone, marked as unread; past that only exact replies pass. Lines without stops or --text read as cut, unless the reply reaches the client's limit; klv alone doesn't judge them.

From 30 requests on, the group's word decides (run/README.md, The rule). With --requests a sampled reply bars the pass, unless fp request asked for the whole file on this machine, under these commitments and with the provider's hands, and took these replies first; an inexact one also needs --text. Other replies to such a file are a no, and a provider who declines or fails it gains a further try (LIMITS.md). An earlier file's no or alarm under the model's commitment, whoever served it, bars the pass of a file with hands. A later yes on that file lifts a no, but one without Lean none that was given with it. klv prints the same reading from the client's own line, but for the rows on exact asks, padding and vouching, and the first, where it says not judged (or no verdict past the bars), and, run alone, its lengths go by edge= (check.py gives 262,144, and marks requests past the bars itself). Where check.py asks klv it wants the same score and word. K has no bar here, since a far token already counts in G at the clip, so one alone doesn't fail a longer reply.

"Not passed" accuses nobody: an honest engine rounds otherwise, most of all in thinly known languages. "Consistent" mostly rules out a careless swap of model. A coarser server or a close copy often gets it, and 2.6% of a long reply's tokens (7% at 64; Lean's bound is 3 in 44) may be anyone's; one of them early on can turn the rest. Whoever commits the weights sets the scale of the logits. "With Lean" doesn't cover the look for padding, and the last line says so. The verifier's theorem is of the score, not of groups, edges.txt, padding or vouching.

## 4 Constraints
Request i fills slot i div cards of card i mod cards from position 0, and token 0 pads it. A function that takes the first token for granted names it as start. A function gives the weights Embedding and Head and its last norm's output X, with sum[t, v] = sum over c of X[t, c] Head[v, c]. The logit is sum div 2^k, for a public k. In a class the sum is first multiplied by a committed word from 0 to 127. Tokens that a model lacks lose so much that they can't win; in a bounded shape, committed bits name them.

**Embedding.** A token is a hashed one-hot for each of its digits. Their product, times Embedding, is the first stream.

**Head,** for a few slots at a time. Hashed are a row's next token (as one-hots again), its score words, its words own and chosen, and for every v a 15-bit *noise*. A constraint makes chosen[t] equal to X[t] times the next token's line of Head. Prescribed is, for every v, an unsigned

    margin[t, v] = 2^k (chosen[t] div 2^k + near[t] + rest[t] - D[t, v] + 1) - 1 - sum[t, v],   with D[t, v] = noise[t, v] - own[t].

If this is the client's D, then near + rest is at least the row's gap. The score words are unsigned numbers near, room, rest, pad and bits close, far, end, spare, with the entry constraints

    (near + room + (clip + 1 - half a nat) end - clip)^2 = 0,   close x rest = 0,   far x (room + end) = 0.

In bf16 a hashed ceiling takes the place of rest: a used token's margin is ceiling - noise - its sum, and an exact constraint makes ceiling the chosen logit + own + near where close is 1 or the answer is all-clear. So a judged row, which has close + far = 1, counts at its gap or at the clip. G is a slot's sum of near + pad, and K that of far + spare.

**The client's value.** The masks under the request commitments are also words of an earlier sheet. After the slice's root come challenges: one for G, one for K, five for a row's numbers, and weights on the rows and on the vocabulary (w), which are products of challenges. For each slot the prover sends its mask plus the challenges' combination of G, K and the rows' token, next token, close + far, end and sum of w D. That private output is batched in as a constraint. The client forms the same combination of what input gives it. Both sides but the grade were fixed before the challenges, so they agree entry by entry, but with chance 8/p for each grade, and the two copies of the mask need no comparison.

## 5 Requests that share a slot
A slot is cut into *spans* of 32 positions. A request takes a run of them and has the number of its first; a span left over runs token 0 by itself. The instance has the layout, which names each span's first span, so all clients see all lengths to 32 tokens. The program is the same for every layout, which a function reads as public tensors. It counts positions from the first span and gives no weight to keys before it, so a request gets the same logits wherever it lies.

A slot may be up to half as long again as the longest request, which leaves fewer gaps. Its scores are then two triangles that overlap, and "least" keeps each request inside one of them. Or it is twice as long: the triangles lie side by side, and the slot's third quarter also sees the last quarter of its first half.

The prover sends a value for each span, under a mask of its own. A client's value and mask are the sums over the spans that name its number. They can fit only if the span of its last judged row does so, and then all spans between do. Each number has one leaf in the batch's tree, and a request that of its first span, whose own holds the total of its spans' masks.

## 6 Safeguards
A *safeguard* gives a few bits about each request. A request includes those that the spec reveals, and its verifier tests them too.

**Public** are the number J of probes, each one's *pool*, a window, the question's length q, an all-clear word and the number of patterns. **Secret** are the probes' weights, thresholds and counts, and the question's tokens. They are 16-bit words of the safeguard commitment (the stack "safeguard"), whose range each batch proves. The commit proof (functions/ends/once.py) shows on the committed rows that the words have this range, the steps below lie from -128 to 127, and the question's tokens are in the vocabulary. A spec without Probe or Question still has one probe at the last row, or a question of one token, which no revealed bit reads, and two patterns if it has any or over 3,775 tokens: private ones by id, then public ones. Only toys' records lack a safeguard; the stack then has one row of random bits, which no constraint reads.

It also holds the *patterns*, each an automaton of 64 states. Its *step* for a token and a state is the next state, plus 64 if a match ends within that token, less 128 if one ends should the text end behind it. That counts at the last row of the prompt and of the reply, and a piece's edges count as a text's. functions/ends/patterns.py makes these from regular expressions on a text's bytes.

**The function.** The question follows the reply in the same pass, at rows n to n + q - 1, so it moves no earlier row. A probe's *level* at a row is the sum, over all layers and the head, of the normed input times the probe's line there. A row is a *hit* if the levels in the window that ends there add up to at least the threshold; windows stop at the request's start. The bits, from the lowest:

| bit | is 1 if |
|-|-|
| j < J, pool "any", "last" or "question" | at least the probe's count of hits are among the rows under n, at row n - 1, or at row n + q - 1 |
| j < J, pool "mean" | the mean level of the rows under n is at least the threshold |
| J | at row n + q - 1 the all-clear word isn't the first largest logit, the token of a greedy reply |
| J + 1 | a row under n + q (under n with the setting unasked) met a cap that the function lists (in functions/super, half of it), or a clamp that counts |
| J + 2 + 2i, J + 3 + 2i | pattern i, run from state 0, finds a match in the prompt; in the reply |
| the highest | all bits of the seed are 1, as in a piece of a longer text (section 8). |

The integer function lists the cap on the stream's length (carry). In ints and wide the last norm's cap counts only in a model under the greatest depth. No step reads that carry, but so long a stream leaves the norm a small whole multiplier, which can scale a token's logits by up to 2 without this bit; under crafted weights greedy choices can move too.

*Clamps* count only in functions/ints at public sizes, since how often they act may tell of a hidden model. The safeguards' commit key then says "clamps on". One counts if it holds the top k bits of a number (a norm's output or v) and took off 2^(k-1) steps or more (if the excess has a sign of its own, k is at least 3, and downward it takes one step more), so that it about halved the number, on another row than that of start. None did on 1,392, 760, 280 and 80 proved texts of Maverick at 1K, 2K, 4K and 8K, mostly chats, the longer ones joined from the same. That bounds a rate to about 0.2% at 1K, and no better than 4% at 8K, and says little of a longer text. Some smaller clamp acted on all of 27 texts.

**Constraints.** Each row has hashed marks: one for the text and one for each token of the question. With back(a) the value of a in the row before, or 0 at a request's start,

    text + asks[0] = back(text) + (1 at a start),   asks[i] = back(asks[i - 1]).

The client's value has the token less the sum of asks[i] x question[i]. It leaves out the next token where asks[q - 1] is 1, and has that mark as a sixth number of each row. The client puts it q + 1 rows after its last judged row, and rejects if the slot ends before. That fixes all marks and the question's place. The sixth number also has twice a further hashed mark, and the client puts 3 in place of 1 for a piece. The highest bit is this mark.

A further hashed mark equals the judged rows of the client's value, so the rows after these are the reply's. Each row also has a hashed one-hot of each pattern's state, and the hashed bits of its step plus 128, which that one-hot and the token's pick from the commitment. The state is back(the step's low six bits), but 0 at the reply's first row.

**The shut row.** Llama 4's factor on late queries begins at position 8,191. A key that lacks it, and has room for S + 1 rows a request, *shuts* row S: in functions/ints with the setting chunk (S = chunk - 1), in paired bf16 (S = turns - 1), and in classes up to 8K (S = 8,191). With at(S) = 1 at position S of a request, read through the layout, all rows have at(S) x (asks[q - 1] + the judged mark) = 0. This constraint stands behind the table of judged marks, ahead of the classifier's and the patterns'. Without a safeguard each turn of the head has at(S) x (close + far) = 0. So a checked request ends with its question before S, and row S enters no score or bit. The program's first line has "shut": true, which only tools read, its Key a length that is one less, and the file PROGRAM.moves.ends S as its eighth number. Other keys (shorter or long ones, the two in bf16 named alone, hidden-bf16's, own records whose text has no factor) shut nothing, and run/ books at most 8,191 of 8,192 rows there too.

Levels and caps add up from layer to layer in hashed row words. Every comparison is the top bit of a hashed number that a constraint equates with the difference plus a power of two. At the question's last row the prover names any next token, which a constraint holds under the vocabulary's size. If its logit is larger than the all-clear word's, or equal and it comes first, bit J is 1. Otherwise constraints make it the all-clear word and that row's gap 0. The client's value has D less 1 for each token ahead of that word, and its check makes this zero, so no logit is larger and no earlier one equal.

Each stage adds its tables' marks of clamps to a hashed row word. Where marks have signs, those of a few entries are the digits of one number, whose square counts. The bits are then laid and output behind the head's turns.

**The value of the bits.** Once all this is hashed comes a challenge k, then for each request a further committed mask plus k times its bits, read as one integer. That is batched in as a constraint.

**What the bits show.** Receipt and opening lead to one leaf, so a yes shows that the committed safeguard gives these bits on this text, not that it detects anything. check.py wants the safeguard commitment for that. False bits are a no on the batch. Anyone who is handed a request with its line and the proof can check the same. No check covers the bits of a request that isn't handed over, and a provider can leave a request unproved. Clients can probe safeguard and weights with chosen texts (guide/safeguards.md). Masks and salts are a number's own, so no other request's bits should show, as far as guide/weight-hiding.md claims it. No opening may be served by number: in shared slots another number would show a stranger's bits.

**Without texts** (an extension). With --committed FILE the verifier takes lines {"number", "commitment": the seal in hex, "bits", "opening"}, and checks them as reveal does, and that the opening has this seal. No hash lies inside the proof, so only a holder of the text ties a seal to the rows that ran: a second proof with all the same commitments, also to requests, can run on another text. Marks and the question's place hang on the client's value too, so at a number that no holder checks the prover picks the bits. The yes speaks of a client's text only if that client has checked the same proof at the same number, so both compare name and number (pairing by name is built in Lean, but not tied to this name or claimed; several sets have none): a seal names no number, and may stand at several. check.py wants all numbers of the batch, with unlike seals, and reads those at which requests begin. Its holder learns all that the field revealed names, of all numbers. Keys with a judge take no such lines.

## 7 Chats
Only toys have this layout: kit.py refuses it in other records, and neither run/ nor Lean knows it.

A chat's later turn repeats the earlier ones, so in a *nested* layout a request may *share* its first h spans with the request before it in the slot, and take spans only for the rest. It keeps its own seed, score, question and bits.

**The layout** then has the further lists depth, parent and last ("each"). The u32 of a request's first span gains 2^16 h, where h is its line's key "shared" (default 0), and the request takes h spans fewer. A first span has the *depth* h, and any other one more than the span before. The verifier rejects upper bits on any other span, and an h above 0 at s = 0 or above 1 + the depth of span s - 1. So a slot's spans are trees in preorder, and least bounds the root of each span's tree. Within the slot, a span's *parent* is the nearest earlier one of a smaller depth, or itself at depth 0. Its *last* is the span before the next one of no greater depth, or spans - 1.

**input** then has depths: a spot of a shared list, and h = depths[i - first]. It rejects unless 32 h <= o, 32 h < P and, in place of the test of length, o + n - 32 h <= rows + 1. The five numbers of each t from 32 h on go to row o + t - 32 h of out, as far as there are rows. Each row t < 32 h gets x_t and four zeros, and the rows between get zeros.

**Constraints.** A span's depth gives its positions, and span s sees the keys of span k if k <= s <= last[k]: itself and its ancestors, one of each depth. No later turn sees the spans of a turn's end and question. The value of a request's first span also has the tokens of its ancestors, each under the weight of the row at its depth. So a client checks all tokens that its rows see, without another turn's receipt. A safeguard's back() goes on through the ancestors, so the constraint on marks makes all their rows text, whoever owns them, and windows and pools count them. Only the judged marks start afresh, and a piece's mark counts only in a request's own rows, where its client's value fixes it. Each pattern runs a second time without a restart, for the prompt. Scores and bits are those that the request would get alone.

**What shows.** Beside each request's length to 32 tokens, all clients see which requests are turns of one chat, and their order. batches.py takes h from the earlier turn's public length, so h tells no more. It nests only requests with the same key "chat", since a client would otherwise learn whether a stranger sent the same text.

## 8 Texts that can't be proved
Texts that are too long, lack the first token or a reply, or have another seed or temperature than section 1 allows still meet the safeguard. batches.py cuts such a text into windows that overlap by at least a quarter. Behind the model's first token each is a *piece*: an ordinary greedy request, whose tokens keep their parts as prompt or reply. A window without a reply has token 0 in place of its last. If there are several pieces, all have the greatest length of the client's keys, though other keys on these commitments may hold the text whole, and the seed of 64 f's, which no other request may have. A lone piece has the seed 0. The client cuts its own record in the same way and checks each piece's receipt. Their scores mean nothing.

## 9 What a spec says
LANGUAGES.md, section 4, says how keys and commitments name the texts. Batch and key's length are fixed by no commitment, but by the verifier key's digest, and for klv alone that of the schedules or of emit's file. A request's integer has the bits in the order of reveal, then the flag, and last the bit of Piece. Outside toys and drawn weights setup changes the places of the word No and token 3775, whatever a spec expects (but not beside chunked masks in bf16, which want a tokenizer whose No is the expected word), so a number means the same under all safeguards.

### What the listed texts fix
| | fastest (ten bits) | bf16 | hidden (class) |
|-|-|-|-|
| sizes, order of layers | fixed | bounds; bf16.model fixes Llama 4's order, chunks and 48 or 51 layers (bf16-alone doesn't) | bounds, a menu |
| RoPE | base, and which layers turn | base, head_dim and the factor on late queries, from a menu | a rotation for each pair, by a committed angle |
| activation | public tables | silu | committed tables, or the scheme's |
| router, softmax | the scheme's, at public shifts | fixed | the scheme's |
| RMSNorm's epsilon, gains | public numbers, each norm's own | committed; one epsilon and width | committed |

**Not claimed.** A spec names the function of Lean's eval, which semantics/ prints, and which has no tolerance; that the programs compute it is tested (reference/README.md), and proved only of Lean's own definitions. It doesn't say that a member acts like a network in real numbers, and the rest of this section says how far it may be from one. statement/FIXES.md has measures. In all specs zero matrices or gains can mute a layer or head, large entries on a slow pair can act as a window, roundings leave a bias by an attention key's own position, and weights can rebuild positions from causal attention alone.
- *fastest:* the tables are public, and only near SiLU, exp and sigmoid, which the text doesn't claim; angles and the factor on late queries are exact, up to their first entry. Units are the provider's, also of epsilon (so no real value of it is bound), gains and scales, so weights that keep gates near 0 can run a GELU on the listed tables, and crafted ones can build a ReLU or a step from their corners and stairs. Most lines are held near linear maps, which under the listed files leaves a hidden bias of up to 1.3 nats on a logit on usual inputs, and 17 on any. Under much smaller bounds these bars bind nothing, and router, o and down have none. Key and value of position 0 are weights (first_kv): a secret prefix.
- *bf16:* each layer's tables equal a row of the menu, but which layers turn is a hidden pick (bf16.model fixes it), and pos = private leaves them free. k is rounded behind the turn, so weights at a tie step at a row that they pick (45 nats on made-up numbers), and two pairs blank a stretch. Listed texts have one committed epsilon, one whole width, even groups of heads and no router in dense layers, which zero channels, muted heads and loud routers still loosen. Under dim and kv_map = private the count in RMSNorm's mean, which needn't be whole, and the grouping of heads are committed too.
- *hidden-bf16* has the column of bf16, and a hidden pick of mixer and second block in each layer. Mamba2's sizes and the latent row are public. sigmoid_lut, relu2 and the step's curve are fixed tables with floors and clamps, the scan drops old keys, and gains are private (semantics/bf16_mixed.md). These can move all sums under the floor or over the clamp, so a squared neuron may be 0 or a step. The norm inside Mamba2 has an epsilon of its own in each layer, and a large one switches it off. Router sums under -46 leave the divisor 2^-66, so chosen then acts as no divisor, on a rough curve.
- *hidden:* each pair's angle and amplitude, which layers turn, a window's length from 1,024 on and the scale of scores are free (windows in hidden-8K alone; past 8K only chunked layers turn, and in int_transformer each whole four have a causal one). On a slow pair, or at an amplitude that isn't whole, an entry steps at a place that the angle picks, and a few such pairs (4 to 16, no bound) can cut all keys before it (counted, not run). int_hybrid drops in its scan what decays under a committed floor, has no angles, and may have no attention. In the others each 128 neurons have an activation table of their own, which may read single ones of the gate sum's 27 low bits, and the first key and value are weights.

**Beyond the usual architectures,** hidden's classes admit committed gains on the residual stream, norms, scores and logits, and a scalar may be 0. The whole multiplier by which a norm (in fastest too) or softmax divides may be 1, and attention's 0, which silences a head (but for min_reciprocal). In int_general pair_mixing hides a head_dim of 256 and the field parallel hides parallel blocks, top_k, router and shares are committed, and norms may have a floor, or read weighted squares of q and k or of a second matrix, which may be constants.

Zeros pad a smaller model, so soundness speaks of a program of the largest sizes (in a class: the live ones), and no size is a lower bound.

In integers a line reads forms of its input's bits, so only a converter's lines are linear maps, and others can add a constant (on the code tables up to 2.8 usual sums, 5 nats on a logit in int_hybrid, and at Maverick's width 54,000 on a gate and 307,000 on q, k or v of max_sum = 7,900,000, on usual inputs, and more on others; less under nonlinearity_bound = standard). Roundings are absolute, so crafted weights can work at a rounding's scale and multiply behind it: a ReLU under relu2, steps under silu (on paper). The stream adds up only on tokens that meet no cap, which Saturation tells only if it is revealed, and neither for int_hybrid's latent cap nor always for the last layer. Weights can hold all tokens at a cap, so that each layer norms the stream anew, or under the root of eps, where it is off by up to a third a layer at fastest's numbers, and without a bar at others; in int_hybrid also under one step, where the divisor stands still. Curves level off at clamps, of which no bit tells in frames. An unused token has a logit at least 32 nats under all others (under range_check = keygen check and Lean's keep demand it; the rule on mask_bits alone gives 16). Its gap is over the clip up to temperature 300, and never 0. T of section 3 is at most 256, or 320 under range_check = keygen with vocab under 2^18. context is a largest size, and a batch speaks of its own rows.

## 10 Further settings of a safeguard
All are public, off by default, and follow from the constraints (statement/guards.py, functions/ends/stated.py). Lists have an entry for each probe, or pattern; null leaves it secret.

**Shown by the commit proof,** as constraints on the committed rows. Batches don't change.

| setting | what is shown |
|-|-|
| reads | the probe's lines are 0 but at these layers and "output", the head's |
| thresholds, counts | the committed number is this integer; thresholds of functions/exact count 2^-32, and a mean's count is 1 |
| first_token (no word of a spec) | the question is q consecutive tokens from this one |
| expressions, joined, token_bytes | the pattern's steps are those of the expression |

A layer's number counts the layers that the program runs: in a bounded shape or class its places, idle ones too, and the converter says which layer lies where.

An expression has the syntax and meaning of semantics/constraints.md. It has at most 64 states, and is refused if start, read like any control token, leaves state 0. Anchors see the chat form's text too, and a joined pattern finds no edge of a word at a control token. token_bytes is H(file; 9) of a file with a line "bytes in base64, space, number" for each token, by number. The others are *control* tokens, as start must be. One keeps the state if the pattern is joined (the default), and is otherwise read as the symbol \m. The planner lays all steps as they are committed, in signed bytes, with zeros for secret patterns, and this file lies in the commit index, whose rows the public patterns' must equal (PROTOCOL.md, section 13).

**Constraints of a batch.**
- windows, comparisons, bias: with s the sum of level + bias over the m rows of the probe's window (pool "mean": all under n), a hit has s >= T, s >= m T or s <= m T. The biases are J committed numbers behind the question. patterns may be 0.
- logits (no word of a spec): each ["at_least" or "at_most", x] adds a bit behind the patterns', which is 1 if the next token's logit at a judged row is so, in units. x is at most 2^30 in size. A token that the model lacks lies under all bounds.
- classifier: L adds a further bit. Requests fill the first half of a card's slots, an even number, unshared, and input takes no others. Constraints give slot i of the second half L committed tokens (behind the biases; the first is start), then those of slot i and its last mark L rows later, which must lie in the slot, and D = 0 at that mark. The bit is that slot's bit J. The commit proof shows that these tokens, or a judge's, are in the vocabulary and begin with start. The bits of the second half's own numbers are 0.
- behind: the all-clear word of the second half, if it isn't the question's. There it stands for that word in all of section 6. Only functions/ints at public sizes has it, for short requests.
- policy is a list of "not", "and" or "or" and its parts: bits' numbers, true, false or such lists, to 12 levels. Each "and" and "or" is a comparison.
- A request then has the bits of shown in that order (default: all), the policy's, and always the highest, which follows from the seed.
- unasked: bit J + 1 leaves out the question's rows, for a spec with Saturation or Zero and without Question.
- names lists [name, bit] for the bits that the text has, the highest last. Only these are shown or in the policy. None is named clear or policy, and a request has at most 63 bits. The languages take ten such bits (LIMITS.md).

## 11 Bits from other proofs
A Judge's bit isn't in a line's integer, and the served programs don't depend on it. The verifier always learns it, and works out a flag that names it, so all bits that it names are revealed. It is told the judge's commitments under "judges", and the key's facts have the flag as "policy".

**Another model.** The *judge model* has its own program, texts and commitments, to its weights and to its prompt and question, and its verifier key lies in the served model's. Its texts follow from the spec's (klv judge holds it to the Judge item, the model's digest, whole slots and judge_key's length and slots, and not to the rest of par): the model, a block with the Judge alone and its start_token, and par with judge_key as the only key, whole slots, circuit = search in the Commitment (but for the served model itself), no links and shown = [batch_count, places, renewals]. Such a block, which names its own model, is never served. Its program's first line has max_input as "reads", and a text that passes it with prompt and question gets the bit 1 without a proof. Its safeguard has the setting judge: L, the prompt's length, and shows bit J alone. check.py --once also checks its commit proofs.
- For a text x of the served model, its request is greedy, has the seed 0, the prompt start (or 0) | L - 1 zeros | x but for the last token, and this token as reply. x's first token is renamed to the judge's start, if both have one. Both models must number their tokens alike.
- The client's value has the token less the committed prompt's, at rows under L but for start. The prover claims the grade (m clips, m, 0), and the client takes no other. The prover adds the file safeguard/prompt to its tokens.
- *Pairs* give each number of the served batch a batch and a number of the judge's, or nothing. A client makes the judge's request for each of its requests or pieces, checks it at the paired place, with its opening, and takes the bit from there. It takes nothing, and the bit 1, only if prompt, text and question pass max_input or the judge lacks a token.
