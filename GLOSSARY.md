# Glossary

A is ARCHITECTURE.md, P spec/PROTOCOL.md, M spec/MACHINE.md, E spec/ENDS.md, H spec/HIDING.md and R run/README.md. spec/ holds no spec in the sense below.

## The system
The last column has the names in calls, code, files and some printed lines. The options --length-keys, --prover-key, --safeguards and --index-records also go by --rooms, --plan, --guard and --seals.

| word | meaning | | in code |
|-|-|-|-|
| bounded shape | A function whose sizes are public bounds. Smaller models are padded with zeros. The *wide* shape is one. | H 5 | frame |
| class, public bound | Many models under one text: the provider picks sizes or options in secret, and commits them as *words*. Each size has a written ceiling, and lines with *require* give budgets. | H 6 | class, room |
| commit key | What fixes a commitment's form: its *description* (the digests of its block, parameters and layout), which the commitment hashes, and the setup and commit programs. Its digest covers all that the check of a commit proof reads of the verifier key. | P 14 | frame, in PK |
| commit proof | Made at setup, for the format of what was committed. A verifier reads it on its first visit. | P 13 | one-time proof, once, first visit |
| commitment | A hash that binds the provider, one for the model and one for the constraints (the *safeguard commitment*), and is built to hide them. It doesn't name a model. | P 4, 14 | ID; stack, second stack |
| constraints | The part of a spec that reads the model's run, in one block: *safeguards*, which give bits, and the *decoding rule*, with the scores that are allowed. (Of programs: see claim.) | spec/CONSTRAINTS.md | CONSTRAINTS; safeguard, listed |
| Derive, frame | The walk from spec and parameters to programs; the class that it sizes for a model in integers whose numbers are committed. (In code frame has further meanings.) | spec/COMPILER.md | derive; host, narrow |
| direct verifier | The provider's and indexer's tool. On a whole program it delegates nothing, and so needs the whole index. A client's check runs it only with --toy or --unkept. | P 1 | thick, verifier/ |
| fastest, hidden, bf16 | The three kinds of spec on offer, for short "the three specs". They fix the functions ints (recipe ten), menu (classes round, rooms and far) and exact. A fourth, hidden-bf16, fixes hybrid. | README.md | --spec, version |
| field, constants | A value in a spec. It is *public*, in the text or in a file that the text names by digest, or *private*, under the commitment and within published bounds. In integers a file of constants may hold what the text leaves out. | spec/MODELS.md | settings, words |
| first table, copy, tie | Inside a commitment: the rows that it fixes, the same rows under fresh randomness, which proofs open, and the proof that both agree. A *table record* has a table's salt, root, sample and answers, and the *inner digest* is the first table's hash of it. | P 13 | master, copy, tie, seal |
| index, indexer | A batch program's parity-check matrices and verifier circuit, committed in public, without randomness; and whoever makes the keys. A commit program's *commit index* has its circuit and the steps of public patterns. The *index record* has an index's root, sample and answers, and the *index description* fixes their meaning. | A, P 10, 12, 13 | index, seal, frame; run/index.py, kit.py |
| length key, set | A verifier key for one of several lengths of requests, and keys that are made together and share both commitments. A *lone* key is in no set, but counts as one where several sets share a model commitment. *Long* keys are those past 8K. Keys of 8,192 rows serve 8,191 positions, and most *shut* the last row by a constraint. | P 13, run/ROOMS.md | room, rooms |
| member, pin | A choice of weights and private values that keeps the spec's formats, bounds and require lines; an equality that holds a committed number at a public value. | spec/MODELS.md | the same; lever |
| model, safeguards | The contents of the two commitments: weights and private parameters; probes, question, patterns. | E 6 | weights, safeguard |
| opening | The provider's trees, PRF keys, data and count of proofs. Of an oracle: showing its columns. (Of bits: below.) | M 5 | keep, SITE/private |
| PRF key | A key from which the provider's randomness is hashed. It is secret, but for the *published* one, which hides no weights. | M 4 | key |
| protocol parameters | Security level, work, cards, slots, lengths, what is shown, and how many proofs a copy serves. | spec/PARAMETERS.md | PAR; record |
| prover key | The programs, with each index written out. | A | PK, KEYS/prover; plan |
| provider, verifier | Who commits and proves; the program in proved/, which also checks commit proofs. Its theorem, that it accepts only what klv accepts (under listed programs readable/'s verifier), is claimed as proved/README.md says. It runs programs that are *lowered* from a kept or written file. A *verifier program* is the verifier's part of a program, as the provider's tool runs it, and a *program digest* that part's hash, or in listed keys a label in its place. | P 1, 14 | fv, lower; thin, plan |
| public parameters | The function, its programs and schedules, which the *planner* derives from spec and parameters alone (listed ones also by three lists). | A | plan, in PK |
| request, proof | Prompt, reply, seed and temperature, with score and revealed bits; the proof of these two. | E 1 | the same |
| scheme | A number format with its blocks of layers, in which each word is one function: int_transformer, int_hybrid, int_general or bf16. | spec/MODELS.md | numerics; ints, super, wide; exact, far, hybrid |
| score, gap | How far a reply's tokens lie from the function's choices, in one of 42 *grades*; the same for one token. | E 3 | class, gap |
| spec | The public text that says what is proved: a model or class, and its constraints. Keys hold its canonical form, and each commitment names the digest of its own block. A *source* is a looser text, from which ./fp lower writes a spec. | spec/LANGUAGES.md | MODEL, CONSTRAINTS; record, statement |
| verifier key | The verifier programs, spec, protocol parameters, index records, and the *facts* that a client's check (the *road*) reads off these. Its digest hashes a list of these files' digests (./fp key). *Listed* keys are those of the *published programs* (RESULTS.md); client/kits.txt has their digests, and a toy's and those with a twin, which checks call listed too. A *listed* prover key is one of run/plans.sums. Keys are *kept* if Lean has checked their schedules, which doesn't cover a key's other facts; the road holds some of these to the spec. Files of listed keys are *written* by emit from the text in readable/. | P 14 | VK, KEYS/verifier; kit; for klv the schedules' digest (pin); keep |
| voucher | Someone who has seen the weights committed and says which model they are. No proof does. | guide/model.md | vouched |

**Extensions and options.**

| word | meaning | | in code |
|-|-|-|-|
| bits, opening | What the safeguards reveal of a request, as part of it; and what shows them against the batch's root. | E 6, 2 | bits, verdict, own_bits; opening, reveal |
| batch, client | The requests of one proof, each under a *request commitment*, and the verifier of some of them. A *private output* is a value for one client, under a mask of its own. | E 2 | the same; seal, told |
| classifier, judge model (judge) | Options of the safeguards: a further pass over the text, by the same model or another. | E 10, 11 | the same |
| first, total program | For long requests in bf16: the fast program, which may refuse a row, and the slow one, which proves all. Each has its own circuit and index. | functions/far/FUNCTION.md | the same |
| link | A tie for a later copy, which gives a commitment further proofs. A change of copies makes one for each commitment. | P 13 | link, renewal |
| twin, root | An option: the proof that a commitment's weights equal the rows of a further one, the root, whose name clients hold in its place. Keys and sites with these are *linked*. A *successor* is a later site with the same trusted digests, and sites that share a secret first table or a root are a *group*, in which each has a *share* of batches and links, but for sites on the *same copy*, which have one together. | P 13 | the same; --linked, --same-copy |
| variant, paired | One of two functions of one model block in bf16, short and long, which a line of the spec picks; keys of both on one commitment. Those of examples/bf16.model are. | spec/MODELS.md | prove; long, far |

In lean/ an index is also model and safeguard, a class a score's, and ten, menu and exact are fastest, hidden and bf16. Past 8K, menu far is hidden, every is fastest and far is bf16. klv verifies, klq checks hiding, klr sets of keys, and klo twins (lean/CARDS.md); kld reads specs, kle runs eval, klt compiles circuits and checks toys, and klp and klb are planners' tools. A *line-up* names a function and its public numbers for klv. *Taken* files are kept or written ones that a client takes on trust, and the *prover's plans* say how Lean's prover fills a schedule. In lean-spec/ a model class is any spec and a class definition its text, an output a reply, a request segment a piece, the protocol generator the planner, verifier and prover descriptions schedules with their files and prover's plans, a length variant a length key, the validity checker the tests of klv keep, klq and klr, a cached check a keep, a batch prover a service, a proving step a turn, secret seeds PRF keys, the aggregate score test the rule on groups, a reference commitment a root, a same-weights proof a twin, and restricted and unrestricted length variants first and total programs.

## Parts of a proof
In brackets: the name in code.

| word | meaning | |
|-|-|-|
| advice | Public numbers that the prover commits, as too many to compute. In a commit proof: helper tensors. | P 9, 13 |
| answers | The values of a committed row's pad and entries (in a binary root: of the whole row) at points outside the code's domain. They pick one message of its list. *Tied* answers are a copy's (in code: the head's index). | P 4 |
| audit | plan/audit/, which reads a finished program and tests its orders, masks and errors. An audit by PRF key compares a proof with its masks. | P 11, 15 |
| binary root | An oracle of bits, by a code over GF(2^64). | P 5 |
| blind comparison | A program and its verifier program must compute the same on random bytes. | M 17 |
| card | A GPU, and the part of every tensor that lies on it. | P 2 |
| chain, ring | The two tests that numbers are small integers. | P 6 |
| chain (long requests) | The argument for attention's sums that commits nothing for a pair of query and key, in bf16. | spec/LONG.md |
| circuit, wire | The verifier's arithmetic, which it delegates to the prover, and one of its values (tape, cell). | P 12 |
| claim, constraint | The *running claim* is the one sum that the verifier carries (equation). A constraint (rule) is *batched in* under fresh challenges (join; a batching). | P 3 |
| column queries, copy | The challenges that pick places of a stage's tables (draw), and these places, committed. | P 7, 10 |
| decoded matrix | The one matrix that fits a stage's committed syndromes and is close to the reference (near). | P 7 |
| deferred | Of a term: closed later, with others (waits). | P 10 |
| delegation point, final checks | The line up to which the circuit stands for the verifier (handover), and what it runs itself from there (closing). | P 12 |
| encoding randomness | A row's random coefficients, which hide its opened columns. Further ones, the *pad*, belong to the message and hide its answers (tail: both; skip: where the pad begins). The *rest* is the first part's value at the answers' points, committed ahead of a single fold (M 14 has another rest). Binary roots have neither pad nor rest, and an index has none of these. | P 4, 5 |
| ends | Embedding, head, score, safeguards and the clients' checks. | E |
| fingerprint | The test that a table equals its committed bits. | P 5 |
| function, program | A model's arithmetic as tables and constraints; a list of instructions for prover and verifier. | P 2, M 2 |
| head | The first bytes of a commit proof or link, which name a copy. | M 5 |
| late | Modulo a prime that is drawn during the proof. | P 8 |
| layout | Which spans of a slot belong to which request. Of weights: where each tensor lies in the commitment. | E 5 |
| move, schedule | A masked sum-check; a *bare* one has public operands alone, and no masks. plan/moves writes a program as the schedule of steps that Lean's verifier (the kernel, klv) follows; in listed files the steps are those of readable/. | P 3 |
| oracle | Rows of a code under a Merkle root (commitment). A *sheet* holds field arrays, among them *pools* of masks, and a *stack* is the one tree of a first table, copy or index, whose parts are *kept* oracles. A stack's *statement* names commitment and copy. | P 4 |
| parity-check matrix, syndromes | **A** (K), always in bold, has few entries a row. A stage commits most of each table's sums under it (check sums) in place of the table, and samples the rest. Each batch commits the secret *signs* on its rows. | P 7, 10 |
| place | A column of a stage's matrix: 32 lanes of some rows. Also a request's position in a batch. | P 2 |
| reference | The true content of a table. | P 2 |
| rider, running fold | A copy or syndromes that the next stage closes; the sum of a stack's folded rows. | P 7, 4 |
| samples, slopes | Masked values at random points of the *held* syndromes, which no root commits; how each changes along a round's variable. | P 7 |
| slot, span | A card's rows for a request of full length, and 32 of them. Requests may share slots (packed). | E 5 |
| stage | The step that closes tables (tick). | P 7 |
| tenant, house | Tables of which a committed bit leaves one idle, and the table whose places they share. | spec/MIXED.md |
| trial | A proof made again under a known seed, to test the prover. Only its digest is kept. | M 9 |
| verifier message, work | A round's challenges (toss, coins), and the proof of work before them. | P 11 |
| turn | A message with its filler and work. Also a table of angles, and what a share counts. | M 10, 9 |

## The service, and accounts of runs
| word | meaning | |
|-|-|-|
| ask, turn | The texts that a client sends in one call; one round of service.py. | R |
| board | The provider's list of each turn's batches and drops, chained by hashes. | R |
| close state, format | Code, keys or settings that differ from this tree's and aren't included. So too a close tree, text, function or build, another build or format, and other scripts. HISTORY.md names four formats, I to IV, their variants, and V, this format under earlier keys. "Other formats" are I to III, and runs that name none are of IV. A test build is one with TESTING=1 (Makefile). | HISTORY.md |
| door | In lean/, a switch behind which checks are replaced or dropped (readable/README.md). Else the service's HTTP side, which clients call. One can front a short and a long site, and one home hold a home for each (run/ROOMS.md). | R |
| filler | The text in a batch's empty places. Also bytes that pad a message. | R, M 10 |
| group, line | 30 or more replies that are judged together, and the bar on their mean score. | R |
| hand | The hash of a provider's share of a seed, given ahead on a sheet. | R |
| site, spool, home | The folders of a provider's commitments, of its asks and replies, and of a client. | R |
| trusted digests | What a client takes from a source it trusts: all commitments (or a root for the model's), and the digests of verifier key and tokenizer (in calls: COMMITMENTS, DIGESTS; in code: pins). | R |
| toy | A program with few bits of security, for tests. | M 2 |
