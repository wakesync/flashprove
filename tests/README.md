# Tests

All run on made-up weights, and none needs a GPU unless its row says so. Times and memory are rough, and were mostly read on other builds, with fewer jobs.

    tests/quick.sh [DIR]    up to 30 minutes on 12 cores, with the first build, and 8 GB
    tests/slow.sh [DIR]     about 16 hours, and 64 GB (on 32 row.py's job was killed)
    tests/long/quick.sh [DIR]    long requests; about 45 minutes, and 20 GB
    tests/suite/run.sh LEVEL [DIR]    the provers against Lean's plans and verifier (suite/README.md)

These first name what the machine lacks, then build verifier/, client/, proved/ and cpu/. They print one line a job, and keep its log under DIR (out/ unless given). Some jobs of slow.sh need Lean's programs (run/lean.py) in the folder that KL names. A single test wants these builds ahead (python3 start.py build client verifier cpu), runs from this tree's top with PYTHONPATH=.:tests, takes a folder as a path with a slash, new or empty, and keeps marks and caches in out/. JOBS sets how many run at a time, and the pattern PICK picks some.

| word | exit | |
|-|-|-|
| ok, passed | 0 | |
| FAIL | 1 | A build or a job failed. A job's line names its log, which may show a false yes too. |
| MISSING, skip | 3 | A tool, KL or SUMS is missing, for all jobs or for one, or a path has spaces. |
| FALSE | 4 | A verifier said yes to what it must refuse. |

**In no list.** These lists leave out most tests under "By hand", layer_general.py and lean_layer*.py, run/tests/files.py, and in tests/long all whose row names no list. Those that need no GPU passed once on code close to V's, some in short forms (planes.sh takes no verdict on another key's seal as a refusal), but lean_road.py wasn't run, and three fail in part. kernel.py's kinds tiled and pages stop in the planner. agree.py, on the jobs of quick.sh alone and without Lean, ends 4 by one of 4,647 trials: an honest key with a stray hidden file, which check.py refuses and the page leaves unread. hostile.py's form by hand is below. lean_layers.py passed with the file of fitted numbers.

## In quick.sh
| test | shows |
|-|-|
| tick.py | Stages on noise, on 1 to 8 cards, pass, and fail once a bit is changed. So do the safeguards' commit proof and the check of the index record. |
| ints.py, exact.py, late.py | The integer function proves; both functions' programs pass the audit; exact constraints on products of bf16 numbers. |
| ends.py | Requests, scores and receipts; changed files, and scores or temperatures that the program doesn't list, are refused. |
| safeguard.py, guard_settings.py | Bits equal a plain computation, also under public settings. |
| tape.py, tape_class.py | Programs delegate to a circuit, alone and as a class, and their index is checked. A verifier program that lost a term is found. |
| tiled.py, tiled_thin.py | One program checks unlike models whose weights lie in tiles. Lean refuses this toy's batch schedule under a tape, since it takes an index only beside a safeguard. |
| indexed.py, reading.py | The audit takes a batch only with the check of its own index and the safeguards' commit proof, and with signs that are committed ahead of the stages and squared behind them; a toy's sums on the index give the listed matrix. |
| link.py, twin.py | A copy or twin passes if equal, and fails if one entry differs. |
| binary.py, ops.py, form.py, put_off.py | Single instructions on awkward sizes; verifier/ refuses programs of a wrong form; lines put off or side by side give what they give in turn. |
| cells.py, curves.py | Curves lay each argument in one way, and keep their bars, which a ReLU, a wrong slope or a jump misses. |
| noise.py | The page's lines on noise give the programs' table. |
| guards.py, spec.py, keys.py | Constraints give their settings; the examples are read, and other texts refused; keys are held to their texts, and the road's lists name the examples. |
| each_field.py | Another number or word in a spec is refused, or moves the planner's record. |
| members.py | Texts fit classes or are told why not; sources give the listed texts, or are refused by name. |
| fitted.py, opened.py (slow) | A converter's settings give a text with files, which gives them back; other texts are refused by field. Members of a class give texts that just their own files keep. |
| catalog.py | The pages have the catalog's tables, and the semantics name all its words. |
| takes.py, unnamed.py (slow) | Texts on both sides of each limit of spec/TAKEN.md. A tree without examples and lists plans the same keys, unless plan/written.txt lists a program. |
| harm.py | Handed folders, links and odd files change nothing of the user's. |
| served.py, labels.py | The page allows toys by its box alone, and is served to this machine's names alone; no listed program's label begins another program's. |
| instructions.py, options.py | No machine knows an instruction that spec/ lacks, and both provers know the same; callers pass only options that the programs have. |
| host.py, nameless.sh (slow) | Records and keys follow from canonical texts, without examples and listed results, but for listed programs' labels and circuits. |
| keyed.py | Secret streams, and hashes of up to 1,025 bytes, are BLAKE2b's in both provers' code for the host. |
| rule.py, run/tests/text.py | The rule on replies reaches all its words (with lean: the same in Lean); chat forms and raw texts. |
| vouched.py | What passes if nobody vouched for the weights, or replies are padded; the mark of an unlisted verifier key; texts that its commit keys don't name. |
| shares.py, laid.py | Weights keep their card; constraints, names and settings on which the planner could slip are refused, and so are keys whose commitment wouldn't fix where a tensor lies. |
| unable.py | Short, huge and missing files never pass, and faults of the machine give no verdict. |
| pinned.py, published.py, emitted.py, formats.py, schema.py, run/tests/door.py, admit.py, fill.py, master.py, silent.py | Each example finds its digest; a changed prover key isn't listed; no plan or offer goes without emit (on stand-ins); a class's name follows its formats; settings of another form are refused; doors on made-up sites, one or several; accounts take turns, and short prompts stay with the site ahead; layouts are whole; a setup goes on; a silent writer halts the service. |
| ranges*.py | The pages' ranges take and refuse what the commit programs' facts do, on both sides of each bound, on toys (in slow.sh). |
| reference_*.py, schemes.py, gaps.py, budgets.py | The reference gives what the rules hold, on drawn weights and words that the commit programs admit, and the scores and bits of proofs; gaps.py, by hand, compares it with a prover at any size, and reference_road.sh with the programs that texts give, and with receipts. reference_hybrid.py runs a model's open program; masks and switches are reference_road.sh's, which has no toy in int_general. schemes.py holds the pages' tables to the planner's. quick.sh runs only that of constraints, one road and budgets.py; slow.sh runs the rest. A class's require lines on texts are those of its commit program. |
| stored (jobs.sh) | check.py passes the stored example, and refuses a changed one. ./fp key prints its key's listed digest. |
| lowered.py | The verifier behind check.py and, after build.sh wasm, the page, on the stored example, honest and changed. Other toys go by verifier/, unless Lean has kept and lowered them. |

## In slow.sh
| test | shows |
|-|-|
| listed.sh, lean_sums.sh | SUMS is of what build.sh builds, and run/lean.sums of lean/, readable/ and the build in KL. |
| toy.py | A made-up transformer with every kind of constraint. |
| lean_eval.py, lean_rules.py, lean_tables.py, lean_ranges_bf16.py, lean_layer*.py | With KL: Lean's eval, scores, bits, tables and costs equal the reference's, on toys and, by hand, on single layers at released widths. With KLE, ranges*.py and reference_road.sh ask Lean too. |
| hybrid_shapes.py, layer_general.py | Made-up checkpoints of other shapes convert, keep their bounds and lie near float32; by hand, one layer of int_general at full width. |
| row.py, kits.py, labelled.py, run/tests/check.py | The road from record to check.py's verdict, with a provider who meddles with the files. |
| client.py, guard_text.py, judge.py, class_kit.py, class_rooms.py, run/all.py | The same with shared slots, safeguards from a text, other models' bits, false bits, caps, a classifier in bf16, and classes. |
| steps.sh, own_bf16.sh, hidden_bf16.sh, listed_scores.sh, block_steps.sh | The seven steps by ./fp on a toy, also from texts and with hands; keys for own specs in bf16, with another base or private tables; a model of each kind under one linked key in bf16, to a fresh copy. A spec that lists the score 0 alone; constraints with score and piece alone, or without a question. |
| run/tests/again.py | A second site on the same linked prover key keeps all trusted digests under other PRF keys for the weights; another safeguard gets its own commitment, and a 17th site is refused. |
| run/tests/same_copy.py | A further site on an earlier one's copy and share, under another safeguard. |
| serve.sh, mended.py | A damaged proof doesn't get out, and faults are met as spec/ says. |
| frame.py, pad.py, wide.py; pages.py, menu.py, gained.py, cut_rules.py | Unlike models in one bounded shape; in one class, and where its constraints hold. |
| whole.sh, hybrid_kinds.py, hybrid_entries.py, scan_words.py, hybrid_float.py | Unlike models in the mixed shape in bf16 have one program; layers with some kinds alone keep their rules; its cells and words have one setting, and stay near floats. |
| run/tests/hidden.sh, class_lengths.py | A class of two lengths from setup to verdicts, and a further site under the same commitments; three families prove at both lengths. thick plans without a circuit, as no key of a class does, and asks no Lean: such a program tests the weights ahead of steps that rest on their format, and the planner then refuses to write a schedule. |
| run/tests/hidden_far.sh, class_far.py | A class with requests of two and four chunks from setup to verdicts, on one member without Mamba, with the keys made again; exact tokens in all rooms. |
| far_first.py, far_first_super.py, far_score.py | On the Python model a first chunk equals a short request under the same walk, later rows stay near softmax, and a hybrid stays near its floats. |
| narrow/cases.py, narrowed.py, narrow_steps.sh | Specs compile or are refused; members of a compiled class prove, and others fail; the steps by ./fp. |
| required.py | The costs behind require lines are what plans count; members at the limits prove, and are refused under less. |
| once.py, first.py, fixes.py, strict.py, pins.py, pins_read.py (quick) | Commit proofs fail once a weight or angle leaves its format, or in bf16 a width, router, group of heads or public value; texts give these pins or are refused. |
| chats.py, behind.py, run/tests/judge.sh | Nested chats; a classifier behind a prompt; a judge and a flag on it, by ./fp. |
| shut.py | A request may end before the shut row, and gets no yes on it. |
| masks.py | The audit refuses shared masks, misplaced weights on masks, early or repeated challenges, late masks of clients, blanked riders, spent pads, free signs, secrets in bare sum-checks, and tests that are missing, moved or left to the prover. |
| forced.py, exact_codes.py, exact_entries.py | Constraints leave each table one setting (z3, OR-Tools). |
| exact_verdicts.py, exact_float64.py, super.py, ints_convert.py, run/tests/guard.py | Functions and safeguards against plain computations, and a small conversion, which rounds lines over a bar again. |
| fourteen cases of ops.py, with cpu/ built under sanitizers | No stray read or write, and no undefined arithmetic. |
| hostile.py, with the same build | Odd weights, numbers, requests, PRF keys and kept files end in a refusal, in the CPU prover never in a crash or a hang. By hand it also runs the GPU prover's host side, without cards, where 11 of 706 cases fail: a provider's own private.json without a list of blocks crashes it at load, ahead of any proof. |
| ../build.sh test | Fields, hashes and noise at extreme values. |
| drawn.py | A source gets made-up weights, which give its text again, are converted in each scheme, fit the lowered text and have logits near those in floats (transformers). |
| broad_families.py, look.py, held.py, menu_score.py | More families in a class, what is refused, and the score's bar (transformers). |
| common.py, short_rooms.py | Keys that share both commitments, in a set or alone, and refuse each other's proofs, indexes and texts. |
| late_ops.py, tape.sh | More instructions, and stages under a circuit. |

## By hand
| test | needs | shows |
|-|-|-|
| ops.py, binary.py, places.sh, limbs.sh | GPUs | The GPU prover writes the CPU's bytes. |
| padding.py, packed.py | GPUs | It writes the same bytes with padding skipped, and loads the same from packed weights. |
| entries.py, parts.py, exact_attend.py, exact_ends.py, exact_linear.py, exact_partsums.py, exact_product.cu, hybrid_linear.py, scan_calls.py, field.cu | GPUs | Single passes against plain arithmetic. |
| care.sh, clog.sh | GPUs | Seeds and marks; races. |
| written.py | GPUs | With the writer, from record to verdict. |
| kernel.py, rehearse.py, joined.py, recorded.py, masked.py, coded.py | Lean's programs | The kernel accepts the schedules (kernel.py's kinds tiled and pages stop ahead of it), and its prover sends the same messages. joined.py and recorded.py make keys for rehearse.py in up to 20 minutes and 11 GB, and its steps take up to two hours and 90. slow.sh has a short form. |
| walked.py (also in slow.sh) | Lean's programs | Lean's walk over a text gives the planner's line-up, but for numbers of the plan, long bf16's offset among them. |
| unseen.sh, unseen/ | these, and eight GPUs | Specs of no released model, from texts to a verdict at full security, on made-up weights. Four ran in V, on a close tree, ahead of changes to draw and setup; framed, mixed and chunks didn't, nor the steps for a judge since their mend, which skips verify-commitment (no verdict there). |
| lean_road.py | these, and full-size proofs | check.py asks Lean's verifier. |
| run/tests/offered.py | Lean's programs | A home takes only listed files for Lean and, if lower is built, the verifier. |
| agree.py | node; hours | verifier/ on both programs, Lean's verifier, check.py and the page give the same verdicts; fv only in cases added by hand. |
| families.py | transformers | More families in one bounded shape. |
| run/tests/road.sh, faults.py, writer.py | a site (run/README.md); writer.py GPUs | The road through the door; all routes and a link; vLLM's sleep. |

## In tests/long
| test | needs | shows |
|-|-|-|
| quick.sh: long_rooms.py, spread_ends.py, long_ends.py, long_text.py | | A row is the same at every length; ends over several cards; one commit key. |
| quick.sh: whole.py, own_file.py, whole_text.py, whole_clamps.py | | With joined chunks the first chunk is that of short requests, all rows keep the rule, and proofs pass; texts, refusals and clamps. |
| quick.sh: chain.py, folded.py, ops_long.py, long_faults.py | | The chain on made-up attention, and its instructions; the audit refuses changed programs. |
| quick.sh: far.py, far_codes.py, far_record.py, far_setup.py, far_serve.sh | | Both bf16 programs prove; codes, records and the service. |
| planes.sh | 20 GB, 20 minutes | Two lengths from record to both programs, with the wrong length key and the planner's refusals. With all it goes on to two_rooms.py and long_row.py. |
| kits.sh, two_rooms.py, long_row.py | 25 GB, 40 minutes | From record to check.py's verdict, with changed files and the wrong length key. |
| far_kit.sh, far_thin.sh, far_rooms.sh, far_verdicts.py | 25 GB; 25, 30, 85 and 10 minutes | That in bf16, by both programs; bits equal a plain computation. |
| quick.sh: far_bound.py, ../strict.py | the first 5 minutes, 12 with all | The commit proof fails once a public word or a turn changes; some of strict.py's cases on paired keys. |
| far_plain.py, far_hole.py, far_mate.py | | Attention against a plain definition; models whose rows only the total program proves. |
| run/tests/keeps.py (in quick.sh), rooms.sh ten, turns.py, one_door.sh (in slow.sh), files.py | 25 GB (rooms.sh 35) | Lengths on one PRF key; a site with several, its files, who holds the cards, and two sites behind one door. |
| linked.py, two_kinds.py | 25 GB, over an hour; 20 GB | A site with a further length keeps both trusted names; other rows are refused. A short and a long site under one root. |
| paired.py (in quick.sh), paired.sh (in slow.sh) | 8 and 60 minutes | Short and long bf16 share both commitments. |
| doors.py, memory.py | the prover's build, no GPU | Test options are shut under kept PRF keys, and lines that kernels would get wrong don't load; what a program needs of a card. |
| planes_gpu.sh, folded.sh | GPUs | The GPU prover writes the CPU's bytes. |
| far_push, far_rounds, far_climb (Makefile), far/link.py | a GPU | Single kernels against plain arithmetic. |

## Tools
commit.py, prove.py, class_numbers.py, noted.py, flip.py, clog.py, limbs.py, broad.py, from_text.py, hybrid.py, told.py, alike.py, page.mjs and the other files of narrow/ serve the tests above. tape_bill.py, verifier_bill.py and kernel_diff.py say where gates and seconds go, or where two runs part.
long_moves.py and run/tests/rooms.py, chain_moves.py, far_labels.py, far_tokens.py and the headers in far/ serve those of long requests, which also take tests/long in PYTHONPATH.
