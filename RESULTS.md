# Results

[Performance](guide/performance.md) has the speeds, and [HISTORY.md](HISTORY.md#timings) the figures of other formats. Unless said, all figures but those of the last two sections are of [format IV](HISTORY.md) and its listed programs, but hidden-bf16's, on whole models on eight H100s, with requests of up to 1,024 positions, but for the table of lengths. Sizes and counts are of the listed programs, in whole slots but for hidden; real proofs lie up to 0.1 MB under these sizes. Bits count proofs of work and are those of plan/audit/, for all the planner's programs behind one check together, twin and root too (emit's files hold no count); its worst round can read above Lean's print. Its targets are 128 and 119.5, and the theorem's figure for all rounds is 119.4 a request on kept keys and 119 on the files that clients take, at no queries ([What is proved](guide/what-is-proved.md#soundness)). Lean's totals are those of klv count, on schedules. Of a round it checks 128.

| | fastest (ten bits) | hidden (the class) | bf16 (exact) |
|-|-|-|-|
| built to hide | the weights, but for over 400,000 numbers fitted to them | the weights and, in proof files only, the member | the weights, not the order of layers, RoPE base or head size |
| requests in a batch | 344 | 288 slots, shared | 104 |
| proof of a batch, at most | 23.2 MB | 23.6 MB | 23.9 MB |
| bits: worst round, all rounds, all without work | 129.1, 120.7, 99.5 | 128.8, 120.2, 99.4 | 129.8, 120.0, 100.3 |
| all rounds by Lean's count | 121.0 | 120.5 | 120.2 |
| verifier key, packed by xz | 0.13 MB | 0.13 MB | 0.56 MB |
| the verifier's programs, packed | 0.8 MB | 0.7 MB | 1.1 MB |
| commit proofs | 5.3 MB | 6.6 MB | 13.8 MB |
| links, for each later copy, counted | 3.3 MB | 3.9 MB | 10.8 MB |

**What has run.** One run of 15 batches a column. An earlier tool (thin) checked every proof before its release (serve.py), and the second draw and the wipe were on. The prover's options were those of run/setup.py, and its build a close one (spec/LIMITS.md, "What has run").

To time a site of run/setup.py, let P be SITE/private, and WORDS those under "prover" in P/site.json. INDEX is the folder in P/index whose index.seal equals P/index/index.seal. In hidden the program lies in P/programs/own. The rate is the tokens of batches 1 to 9 (of longer keys 13) over their printed seconds.

    python3 batches.py P/programs/proof.jsonl REQUESTS B
    python3 serve.py P/programs/proof.jsonl OUT B/{0..14} --weights P/weights --keep P/keep --index INDEX --halt WORDS

With shared slots a layout adds about 45 KB. [Performance](guide/performance.md#the-client) has what a client fetches, and [proved/README.md](proved/README.md) how long checks take.

**Up to 8K tokens.** The four length keys of a set lie in one verifier key, and share the model's commitment, commit proof and link of the columns above. In bf16 the keys past 8K share them too; bf16-alone and bf16-8K-alone have others.

| | | to1K | to2K | to4K | to8K |
|-|-|-|-|-|-|
| fastest | requests in a batch | 344 | 152 | 64 | 24 |
| | MB at most | 23.25 | 23.04 | 22.45 | 22.36 |
| shared slots | slots | 344 | 136 of 2,304 | 64 | 24 |
| | MB at most, counted | 23.60 | 23.18 | 22.56 | 22.38 |
| bf16 | requests in a batch | 104 | 48 | 16 | 8 |
| | MB at most | 23.98 | 23.93 | 22.72 | 24.07 |
| shared slots | slots | 104 | 40 of 2,304 | 16 | 8 |
| | MB at most, counted | 23.98 | 23.61 | 22.54 | 23.79 |

Bits are as above, but a round in shared slots has 128.4 or more in fastest, and 129.2 or more in bf16. Packed sets have 0.27 MB in fastest, 1.7 in bf16 and 0.2 in hidden. The class rooms has at most 23.54, 23.80 and 23.99 MB at 1K, 4K and 8K, 128.4 bits a round or more, and 120.2 in all (counted). [Their page](functions/planes/WHOLE.md) has fastest's keys past 8K, and [the class far](functions/menu/FUNCTION.md#the-class-far) hidden's (--length-keys 128K; [run/ROOMS.md](run/ROOMS.md#from-8k-to-128k-in-hidden) has the plan's costs).

**The class** has one verifier key for all members, and its runs had secret PRF keys. guide/your-model.md says which models it holds, and spec/LIMITS.md, "What has run", which were proved. functions/ has the accuracy, and run/RATES.md what the rule on scores passes.

**hidden-bf16** has one verifier key for Maverick and Nemotron, with 104 requests in 24.7 MB, 129.8, 120.0 and 100.2 bits (120.2 by Lean's count), commit proofs of 10.6 MB and links of 7.7; root and twin add 17.5. Its length keys have bf16's requests, on the same commitment, in 24.5, 24.0, 23.6 and 24.4 MB. Packed, the key has 0.84 MB and the set about 2.8. These figures are of a build between IV and this tree. Planning took 55 minutes with Lean (the set 87), and the keys 8 (14) more.

## The listed keys
examples/ has the listed models, constraints and protocol parameters, with sizes of circuits (prices follow from spec/PARAMETERS.md), and plan/pinned.py the digests of their schedules. Behind run/lean.py build, this command ends by printing that digest (the pin), one for each length key, and whether it is the listed one. The listed prover keys are V's with circuits, labels and index records made anew (long bf16's were planned again). Those carried IV's program bodies, schedules and index records (there made twice, apart, with equal files; hidden-bf16's are a later build's) under new heads, but for hidden's new commit programs; each body was rebuilt and compared byte by byte. V's were made again apart from new plans, on close trees and with the index records handed, and had equal files, but past 8K hidden's and bf16's only from handed prover keys (their makers planned them twice); long bf16's were later planned apart too, by V's code, with equal files. [What is proved](guide/what-is-proved.md#soundness) has later repeats.

    python3 run/kit.py plan PK --spec fastest|hidden|bf16|hidden-bf16 [--settings W] [--packed] [--classifier 96] [--length-keys all|128K|256K] [--alone]

fastest-quiet takes ./fp index. The unlisted examples policy, fastest-single, bf16-single, maverick-public, maverick-bf16 and bf16-private were planned for V or earlier, and Lean passed their schedules and hiding (without a crowd); without index records they end NOT YET KEPT, and none was proved. W has fastest's fitted numbers, on which its digests rest (examples/fastest.constants). On busy machines with many cores fastest took 6 to 10 minutes, bf16 19 to 33 and hidden 60 (once 260), with its audit on samples; sets up to 8K took 8 to 31, 26 to 95 and 67 (172 with samples, in 144 GB), and long bf16 70. With emit's circuits fastest took 16 minutes and 12 GB on 8 threads, and bf16 32 and 69, past what is booked (as much for each length key, side by side; PLANNERS=N caps it). Before them the largest program took 11, 39 and 50 GB (56), several run at a time, and a class's samples book up to 390. Without Lean's programs they give keys only with --unkept: unlisted, not shown sound, and with another commitment. bf16's classifier takes --length-keys to1K,to2K,to4K, and run/long/setup.py plan makes long bf16's. These digests leave out the index records, which the verifier key's digest covers. The check of a key's three records took 3 to 10 minutes and 13 to 81 GB under klv (lean/RUNS.md).

## Served calls

**Under this tree's keys,** once each, on eight H100s, on close trees (ahead of small mends in check.py, run/lean.py, setup.py and Lean's programs, so under an earlier mark), with plans, Lean's programs and converted files handed, and keeps and emit's files made ahead, unless said. A call's own check ran on the site's keep, so on programs from schedules. A second check, on a copy of the home with an empty cache, ran on the files that clients take ("written from readable/"). Both passed, unless said, and so did all served homes on the last lists (other pages count 19 of the 29), by check.py without Lean, two browsers and klv by hand. No successor, pace, judge, bf16-alone, own key, packed set of lengths, or packed key or classifier in bf16 was served, and one change of copies. "The last code" is ahead of a small mend in how check.py prints.

| keys | site | calls (minutes) | broke off or missed |
|-|-|-|-|
| fastest to 8K | published | setup with 32 replies (46, behind 35 for keep and emit), 16 exact (17), 128 sampled (11), two plain ones (6; the second with the last programs and lists) | |
| | linked, from the released weights, with Lean's last programs and toolchains handed, ahead of two small mends of setup | one call (121, with conversion, plan, keep and emit; replies at 1K alone), a change of copies on the last code (16; brought forward by hand) | setup printed twice, ahead of its checks, that the verifier isn't asked; no check of hiding |
| fastest at 1K and 16K | the published site, by --longer | one call (56, behind 74; a group at each) | 32K to 256K weren't served |
| fastest with shared slots; with a classifier, also to 8K | published; the classifier's prompt is a stand-in | one call each (35, 35, 54) | |
| fastest-quiet | published, on the last code | one call (35) | its own check gave NO VERDICT, with an unclear message, since the handed keep lacked its copy of klv; the second passed |
| hidden | Maverick, on handed clients' files, without a keep, so one check | one call (45 behind 24 without cards), a second site beside it (38 behind 24) | two trees |
| | Nemotron, all on the last code | one call (50 behind 22) | |
| hidden-bf16 | Nemotron | one call (92 behind 21 without cards and 43 for emit; one ending unconfirmed), a plain one on the last code (12) | three trees |
| hidden past 8K | six sites a model, by setup.py alone | setups (48 to 57) | no service call; a client's check took commit proofs and two batches a model, at 128K alone, without a pass (given replies) |
| hidden-bf16 to 8K | two sites a model, by setup.py alone | setups (75 to 89) | alike, at 8K alone |
| long bf16 | linked, under the published root, from its own plan, on handed clients' files | one call (187 behind 78 without cards; 64 replies under the key for 16K, half of them short, no chats of many turns; none refused), ./fp prove on a chat that is refused at 64K (39; the total program's proof was accepted; NOT PASSED, since the given reply scored over the limit) | Lean on the batches alone; a later call without clients' files was ended by us, for time, while emit wrote them, and a further one (16; 64 replies, on the last code) passed on files that offer --keep had made apart |
| | the same site, by service.py | 92 seen single documents of 16.6K to 128K tokens, under the keys for 32K to 128K (73; none refused), the refused chat, picked for it, with a new reply (17; the service went on to the total program, exact) | no other chats (by hand, on fresh made-up ones of many turns, 3 of 12 batches at 64K and 12 of 21 at 128K were refused: functions/far/FUNCTION.md); earlier turns given by a wrapper |
| | beside bf16 to 8K, under its root | one call (166; at 16K), both behind one door (14) | 32K to 128K first batches alone |
| bf16 to 8K | linked | one call (145 behind 31 without cards), 128 sampled on the last code (33; one ending unconfirmed) | three trees |
| hidden to 8K | Nemotron, on handed clients' files, with the last code, programs and lists | one call (54 behind 36 without cards), 96 sampled (21) | two trees |

**Under V's keys,** once each, on eight H100s, under one account, with prover keys, Lean's keeps and mostly converted files handed. The client's check ended PASSED, unless said, with Lean and the proved verifier, by check.py and, on listed keys, the page's code under Node (./fp's steps by fp verify), and, unless said, 17 to about 200 changed files a call (mostly about 100) got no yes from check.py, but for a link's later file (run/README.md), an index record (unread on taken files), a file of names in verify-commitment (a batch's check refuses it) and, under --unkept, a fact of a key that the client pinned anew. Nearly all ran on close trees, many on two, with this tree's prover or one of equal proofs; most had V's verifier, which read the others again, with its programs laid beside. Setup, check.py and road have changed since, and so have the fits of bf16's length keys. All ran ahead of small mends in 14 scripts of client, service and setup, which have met toys, kept proofs of all specs (the check alone) and, but for their last nine lines, two whole calls, which passed (fastest to 8K, also behind a restart, and hidden on Nemotron at 1K). On V's last scripts passed whole calls in bf16 at 1K and in linked fastest to 8K, and a second site for fastest at 16K. No other spec, length, change of copies, pace or judge ran on them at full size. "With Lean" is a call's own last line, and only lean/RUNS.md is claimed. Changes of copies were brought forward by hand. Published sites hide no weights. Three timed loads in fastest, without a pass, are in [Performance](guide/performance.md).

| keys | site | calls (minutes) | broke off or missed |
|-|-|-|-|
| fastest | published, by ./fp's steps | index, commit, 36 exact replies (40 on the cards); a --log with two names cut halted it | two trees; eval's ending differed from the proof's on a reply cut at its limit |
| fastest to 8K | published | setup with 32 replies (49), 128 sampled (20), also without texts, 16 exact (9), a change of copies (27), two clients (23) | one call was ended by our memory guard (cause not shown) |
| | from the released weights, with only Lean's programs handed | one call (82) | setup's own checks went by the tool alone (mended since) |
| | from its plan, with Lean's programs and converted files handed | one call (63) | setup printed twice, ahead of its checks, that the verifier isn't asked |
| | from the released weights, on V's code but for these mends, with toolchains, Lean's programs and lower handed | one call (80) | alike |
| | linked | one call (55 behind the part without cards), a successor (41) | |
| fastest-quiet | | one call (36 behind the part without cards); a foreign name in --log halted it | two trees |
| fastest at 1K and 16K | a linked pair behind one door | three calls, where each site's home passed; two changes of copies at the long one (21; CONSISTENT on 44), 9 exact (28; one at 256K), a group each at 32K, 64K (14), 128K (30) and 256K (89; one ending unconfirmed) | two trees; the file cache was emptied by hand; the joint home wasn't read |
| | the same by --longer, from the released weights, with toolchains, Lean's programs and lower handed | one call (222; a group at 1K and at 16K, first proofs alone at the other lengths) | the joint home passed by the call's own print alone; the file cache was emptied once, ahead; Lean's checks of completeness and hiding weren't part of it; setup printed, ahead of its checks, that the verifier isn't asked |
| fastest past 8K | unlinked | one call (103; CONSISTENT: a group at 16K, one reply at each longer length), a paced one (39; CONSISTENT), ./fp's steps (two exact replies at 16K), twice: on that site, and behind index (58, and 25 on the cards) and commit (43) | memory was freed by hand once, and twice for index and commit, which had converted files handed and left completeness and hiding unchecked |
| hidden | Maverick | one call (49 behind 32 without cards), a plain one (7) | two trees |
| | Nemotron | one call, with its conversion (60), two plain ones (7) | |
| | Nemotron, from the released weights, on V's code but for these mends, with toolchains, Lean's programs and lower handed | one call, with its plan (142) | |
| | Nemotron, by ./fp's steps | commit, 36 exact replies (69 on the cards) | three trees; eval's ending, as above |
| | Nemotron, linked | one call (57 behind 22), a successor (42), a change of copies (19; 4 of 700 endings unconfirmed) | |
| hidden to 8K | Nemotron | one call (49 behind the part without cards), 96 sampled (17; two endings unconfirmed), also without texts, 16 exact | |
| | Nemotron, linked | one call (82) | the file cache was emptied by hand |
| | Maverick | one call (53 behind 41 without cards), 96 sampled (18), 16 exact (8) | two trees |
| bf16 | published, by ./fp's steps | index, commit, 36 exact replies (130 on the cards) | three trees; eval's ending, as above |
| bf16 to 8K | published | one call (119 behind 14 without cards), 128 sampled (36), also without texts, 16 exact (21), a change of copies (76), 128 sampled under the new fits (38) | two trees |
| | linked | setup (137), 32 replies (11), two changes of copies (72; one of 128 endings unconfirmed), a successor (117 behind 15), 128 sampled under the new fits (22) | |
| hidden-bf16 | Nemotron | one call (83 behind 11 without cards), a change of copies (37), both also without texts | |
| | Maverick | one call (86 behind 11), also without texts | |
| hidden-bf16 to 8K | Nemotron, linked | setup (108), 32 replies (10), 128 sampled (42; again 40, one ending unconfirmed, also without texts), 16 exact (21), a change of copies (39), also without texts | |
| | Maverick, linked | setup (112), 128 sampled (57; again 22, also without texts), 16 exact (27), a change of copies (47), also without texts | setup ran unkept |
| hidden past 8K | Nemotron, linked | one call (79; CONSISTENT: a group at 16K, too few at 128K), a change of copies (18), 8 exact (30), 136 replies (47; a group at each length, four replies too short to tell, three of them at 128K) | |
| | Nemotron | one call (77; CONSISTENT alike) | |
| | Maverick, linked | the same in two calls (96), a change of copies (20), 8 exact (32), 136 replies (59; a group at each length) | our memory guard ended the first at 32 of 34 |
| | Maverick | one call (87; a group passed at 16K) | it ended NOT PASSED, on one unconfirmed ending among four replies at 64K, too few for a group |
| long bf16 | unlinked | 35 replies (46; CONSISTENT: a group at 16K, too few beyond), also without texts; ./fp's steps but index and commit (CONSISTENT on 8); two changes of copies (55; CONSISTENT on 24, eight replies held 44), then 32 at 16K (8), 62 at 32K and 64K (42; a group each, one ending unconfirmed) and 30 at 128K (47) | setup and service in two calls, on two trees; the file cache was emptied by hand once |
| | linked, beside a short site | one call (136; a group at 16K); one door for both (CONSISTENT); 32 at 16K again, also without texts | 16K alone was opened; services were started in turn by hand; the joint home wasn't read |
| fastest, score and piece alone (unlisted) | beside a linked site | 32 replies (33) | on a handed keep; ./fp index gave another key from its texts; no bit was set, and bits weren't checked apart |
| fastest, one score alone (unlisted) | by ./fp's steps | commit, 8 exact replies (36 on the cards) | two trees |
| fastest (unlisted) | with --unkept, without Lean's programs | one call (42), with the mark; NO VERDICT without --unkept | only the provider's tool checked |
| made-up patterns, probe and policy (unlisted) | beside others: fastest to 8K, hidden | 72 and 40 replies (39, 30), for soundness alone | on handed keeps (the first also on one made from its texts); the probe's bit wasn't checked apart |
| | fastest at 16K and 32K | 104 replies (46), alike | alike |
| | bf16 to 8K | 72 replies (110), alike | alike, also on a keep made from its texts |
| nemotron-public (unlisted) | | 32 replies (32) | on the provider's keep; the page only with --unkept's mark |
| Maverick with all numbers public (unlisted) | | one call (49) | alike; the file cache was emptied by hand |

## Specs written blind

The first two sets ran on close trees of V. Classes without require lines have other budgets since, so other keys, and the counts of keeps don't carry to them.

- Of four specs that another AI system of ours wrote from these pages, without sight of the generator, none reached a verdict: three met rules that no page had, one of them in one reader alone, and one keep hadn't answered after 19 minutes (a later build kept it). Of seven further texts five were refused; changed copies got five members to proofs on GPUs under test keys (two by the prover's own check).
- Of a second set, 73 cases of about 35 models that the pages allowed, check, behind mends, refused 14 (11 by two rules on no page, 3 where pages were wrong), Lean kept 55 (most without index records, none for hiding), refused 3 and didn't end on one, and setup refused the members of 7. Check read 53 of 2,692 cases at the limits otherwise than their writer, and at least 25 that it took got no keys. The reference gave the expected values on the 352 requests compared, on CPUs (two cases behind a mend, three unrun). Of six that we named ahead for whole roads one got from text to accepted proofs on GPUs, without secret safeguards, three were refused at check and one at setup, and one site halted, as its safeguards flagged the filler; four picked later, and one after a mend, got there too, with three requests unsent. No last line read PASSED (given replies, no bars). Mends since mostly refuse by name: what check takes has narrowed to 55 of the 73, and it refuses 96 of about 1,060 texts at the limits that the pages then allowed (29 then), and takes 18 that they didn't. These pages name the rules, by a reading, some not computably. Mending found 21 more texts that check took and Lean refused.
- Of a third set, on a close tree of V and our own build of the prover, plain on purpose and away from all limits (a few layers, keys to 2K; no judge, union, long key or bf16 with Mamba2), all four that their writer named ahead got from text to accepted proofs on GPUs without an edit: two given, exact replies each, under 300 tokens, on made-up weights, without the check of hiding; so did two spares. One member a class was proved. Keys made apart from the texts, on the same index records, were equal, and took the proofs (without the tokenizer's pin). No last line read PASSED, and all bits were 0 by wide margins, which tests little. It was less blind: about 30 gaps were paged on the writer's questions, and one new rule would have refused a first text.
