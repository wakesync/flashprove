# The kernel's schedule

A small kernel, written in Lean, checks a list of *moves* and counts their errors. A list that it accepts defines a verifier for which its theorems hold (guide/what-is-proved.md has their terms). With the engine's setting moves=True, F.finish(path) also writes that list for the program, as path.moves. It has the same messages in the same order, so the prover's proof passes that verifier.

With a random oracle nothing in this folder is trusted, except what the file says of the function: its constraints, its prescribed tables and its public data, and under klt's tools for toys its laws. With BLAKE2b its schedules must also not compute the hash, which no check tests (lean/GAPS.md, 8). That these have one setting and force the function is owed apart, and so is the distance of the parity-check matrices. This holds for whoever lets klv check the schedule, not on taken files. A schedule defines its index's rows from the circuit's digits and the matrices' planes (in a commit proof, a public pattern's steps), and klv checks the index record against them in a step of its own. It is granted only what the matrices' strings give, and that the tree is the rows' code word plus errors whose value is 0; that the errors are 0 serves the prover's plans alone. spec/MACHINE.md, section 13, has path.moves.keyed and .seal.

| | |
|-|-|
| syntax, rules | the kernel's terms and rules, and the file |
| algebra | finds the rewrites that bring a sum to nothing |
| schedule, ordering | the running claim, and reasoning toward it |
| replay | follows the planner's log |
| later, shares | other processes search for steps and write the files, while cores and memory are free; HELPERS=0 turns them off, PEAK has the memory that is kept for the planner itself, and the bytes stay |
| sumchecks, slopes, wholes, sieves | the move, its high-degree rounds, and whole numbers |
| openings, folding, laps, weights, tiles | oracles |
| tables, ticks, numbers, samples, lots, draws | stages |
| waiting, large | deferred terms |
| indexed, tape, strings, fill | the index, the signs, the delegation point and the circuit |
| rooms, pages, classed | classes of models |
| extension, roots, islands, fingerprints | claims in the binary field, binary roots, and what ties them to the prime |
| fields, late, closing, advice | claims in the rationals and modulo a drawn prime, and the late running claim |
| longs, charts | a function with exact rules |
| once, filed | the commit proof: its further tensors, sets, the tie, and rows that are a public file |
| twins | batches that compare two commitments |
| layout | where the committed tensors lie, for the key descriptions (the setting laid, which needs the kernel's program klb) |
| honest, honest_*, plans | with moves="plans": path.moves.plans, the prover's plans: how the honest prover makes each message, why the checks pass, and what is uniform |
| tensors, descent, statement, clients | the function |
| kernel | which file of the prover key each of the kernel's programs reads |

A *leaf* is an array, a *claim* says that some terms add up to 0, and a *debt* is any other statement, such as a range. A *law* is a fact that the kernel takes as owed; klv keep checks each one, klt's tools for toys don't. A *veiled* leaf is public, but the verifier never lays it out.

During a replay, what is known may wait for searches: ask is_known or has_reason, and add to it by because, learns or afterwards.

Whoever changes a step of the planner must change its method on_EVENT here. A wrong step stops the replay with the terms that don't cancel. A step that is sound but not the prover's only shows as a no; path.moves.names then tells which leaves to compare with each sum-check's coef and phi.

Not every number of slots has a schedule: 18 shared slots of 2,304 positions at ten bits stopped the replay (format I of HISTORY.md, not tried since). The kernel's programs don't read the lists of nested layouts. The kernel's theorems of hiding and completeness rest on the prover's plans. The planner ties each random leaf of one to a line "random" of the program, in memory alone, and tests/rehearse.py compares a proof with their prover. No pin covers the plans; klq, klr and klo print their digest, which no file carries.
