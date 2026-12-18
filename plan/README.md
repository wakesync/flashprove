# Writing a function

A function is a Python script. It declares tensors and *rules*, the constraints (PROTOCOL.md, section 2), and lists its steps in order; the planner finds the sum-checks. tests/toy.py is a whole example. The planner keeps some names of axes for itself (KEPT in tensors.py, plane, and "word" in tiles) and those of buffers by which the audit goes, and refuses them.

    from plan.function import Function, axes

    F = Function("toy", cards=8, toy=False, config={...})
    slot, span, pos, d1, d2, dl = axes(slot=112, span=32, pos=32, d1=8, d2=20, dl=32)
    T, D = (F.card, slot, span, pos), (d1, d2, dl)

## Axes
Nothing is ever reshaped. Split each dimension once into axes fine enough for all its tables, as 5,120 = 8 x 2 x 2 x 5 x 32 serves places of 5, 10 and 20 slots. Tuples of axes may nest, and the last axis is the fastest in memory. Size 1 is allowed. Two roles need two axes (the inputs and outputs of a matrix; query and key). Use the same axes in every layer.

A buffer with a card axis, which must come first, is "each". F.card is the tokens' card, and F.another_card("owner") that of sharded weights: experts are (owner, expert). A router, which lies whole on every card, has the rows (expert, owner).

## Tensors
| | |
|-|-|
| F.table(name, place, slots, lanes, fields, chunk=(), hashed=False, align=4) | A table on (card, place, slots, lanes). The lanes' axes multiply to 32. fields is {name: planes} in order; plane i of slot s is row s x width + i. R is rounded up to a multiple of align (4 or 8), and the places must be a multiple of the cards. |
| t.value, t.value[3], t.value[3:9] | Forms: a field as an unsigned number, one plane, the number in some planes. Integer affine combinations of one table's forms are forms. |
| t.varying_forms(coefs, form, plane) | Forms whose coefficients differ by chunk, and may be weights, once a table. See its docstring. |
| F.weights(name, {key: (rows, columns, digits)}) | One oracle of a stack. w[key] is a tensor on (rows, columns), laid out so, from the file name/key. Oracles name+a, name+b, ... share that folder. Without a card axis the tensor lies whole on every card, and its rows must be a multiple of the cards. The digits "bf16" make a bf16 buffer (PROTOCOL.md, section 8). |
| F.weights(..., tiles=((bits, rows), ...)) | Under the setting tiled: the class's rows for tiles of 2^bits places. The columns are a matrix's inputs, and should end in axes without public bounds. plan.classed.Classed takes the place of Once (tests/tiled.py). |
| F.public(axes, data) | Public integers. |
| F.map(source, target, data) | 1 where the flat index on the axes target is data[source], else 0. It gathers or scatters: the triangle is F.map(tile, (span, keyspan), ...), and a shift or a slice of slots is a map too. |
| a + b, a - b, a * b, a / b, a.sum(axes) | Entry by entry, broadcast by axis. A divisor is an integer or an F.public. |
| a.at({pos: key, pair: 0}) | Renames axes, or fixes them. |
| F.stored(name, a, axes, digits) | The same tensor, which a call also writes as an int buffer on these axes. |
| t.product(f, g) | f * g, where f is a number in 8 neighbouring planes, and g is 2^k f (k <= 5) plus the number in the 4 to 6 planes before them and a constant from -2^k to 0. The prover reads both from the planes, so store neither them nor the product, and leave the product one claim. |
| form.hot(axes, buffer) | The same form, with the list (an F.buffer on its other axes) that tells the prover where its one 1 lies. That it is one-hot needs a rule. |
| F.buffer(name, kind, axes or n, each=True) | A list or raw buffer for calls. |

Store matrix operands, quotients, both factors of an entrywise product, and sums that meet a row word or a square. An unstored tensor is still right. Forms that are only added, and small tensors such as row words, need no store.

## Rules
| | |
|-|-|
| t.bit(f), t.never(f, g) | Entry rules, in order: f (f - 1) = 0 and f g = 0. |
| t.rule(a), t.whole(a, bits) | A prescribed table's own rules: a = 0; the stored tensor a is an integer (honestly under 2^bits in size). a has the card and all axes of the place. The copies' rules follow from these. |
| F.rule(a), F.whole(a, bits) | Any other rule, as those on row words. With by=table, a rule is batched in at that table's stage at the latest. |
| F.code_bits(t, forms) | Only these forms of the hashed table are committed: it is coded (PROTOCOL.md, section 2). |

Declare a rule before the stage (F.tick) of any table that it reads. It is batched in at the first such stage, by when all hashed tables that it reads must be hashed, and all tables that it reads must have their own and entry rules.

## Exact rules
With Function(..., exact=True), rules may hold in the dyadic rationals (spec/PROTOCOL.md, section 8; tests/late.py is an example). Their scalars, publics and forms take integers and Fractions from 2^-4096 to 2^4096.

| | |
|-|-|
| F.exact(a, by=table) | Like F.rule. All tables that its terms reach must be laid when it is batched in. |
| t.exact_rules, t.on_copy(copy) | A prescribed table's own, which may span places; a step that gives its copy some. |
| F.stored(name, a, axes, "bf16") | With .carried = True, claims on it are deferred to its table's stage. |
| F.stored(name, a, axes, "late") | Residues. Its step .make writes its .array, under each prime that reads it. |
| F.lead(terms, tables, rules) | Optional: batches in and moves a stage's late terms by hand, and returns the rules that it left. |

## Steps
| | |
|-|-|
| F.call(name, args, reads={role: thing}, writes={role: thing}) | Things are tables, stored tensors, weights, maps (their lists) and buffers. |
| F.fetch(w), F.wait(w) | Upload an oracle's tensors, or one of them. |
| F.hash(*tables) | Commits hashed tables. |
| F.tick(*tables, open=[weights], hash=[tables], fetch=[weights], sooner=[weights]) | A stage. Hashes those tables under its first root, and fetches once its stored tensors have died, or sooner. Batches rules in, moves every term that reads these tables or weights down to them, closes the tables and opens. Other terms are deferred, and keep the stored tensors that they need. |
| with F.program.recipe(): | Optional: the one line written here may make its output again. Writing the program then drops such buffers wherever that lowers the peak of memory (remake.py). |
| F.save_memory(room) | Optional, after the last step: gives recipes to the stored tensors that their table can make again (formulas.py). |
| F.settle(*tensors) | Optional: at the next stage, also move all terms past these stored tensors, so that their buffers die. |
| F.coins(axes), F.given(axes, array) | Public tensors: fresh challenges; a field array of the program. |
| F.tell(a, F.masks(axes)) | Sends a plus a mask for each entry, a private output, and batches that in as a rule. See their docstrings. |
| with F.tag("layer3"): | Timing tags. F.program and F.engine are at hand between steps. |
| F.finish(path, setup=path2) | Ends the proof and writes the programs. F.report() lists the moves with their estimated times, dearest first. |

## What is cheap
- A claim on a table must be (any weights on card, chunk, slots) x (any on the rest of the place) x (any on lanes). So name as chunk the place's feature axes, and for scores the slot. They must begin or end the place.
- Each entrywise product leaves a point on its table, and each point costs a read. For a wide table with a chain of products, t.one_point = True carries all its claims to the last one's point. Their forms must suit the instruction lanefolds. Otherwise t.fold_by(fold, {role: tensor}) names a step that makes these tensors' folds over the chunks, from {role: (weights, out)}.
- A public factor that ties two of these parts, as a rotary table does, costs a fold and a sum-check. For the causal mask lay a plane "dead", rule it equal to the public mask, and use entry rules or a flag to silence the entry; don't multiply q k or P v by the mask.
- Give shared and routed neurons a table each. A routed product is (hot * X * W).sum(experts, inputs).

## Checking
plan.check.check(F, call, weights=DIR), best on a Function(..., plan=False), runs the calls through a Python model (cpu/TRACE.md) and names every rule, entry rule, store or list that fails. t.pack({field: array}) gives a table's words from arrays on t.axes = (card, place, slots, lanes), and t.unpack(words) the reverse. With Function(..., balance=True) the program also tests that each rule's terms cancel, and cpu/prove --check names the first that fails.

An honest yes doesn't show soundness. Nor does the audit's pass: faults of the planner, also in its bounds, some open and others likely left, have let false proofs of made-up functions pass it, and Lean keeps only the functions that it defines (guide/known-limits.md, 4). F.report() ends with plan.audit's reading of the written program: every rule and every copy of it is batched in after all that it reads is fixed, masks, encoding randomness, salts and filler share no secret entry, no line reads what none wrote (not in setups; calls' outputs count as written), and the errors meet their targets. plan.unique.check_tables(F) proves that each prescribed table has one setting and that no entry rule can be negative (it needs OR-Tools). plan.forced checks that the hashed tables have one value too, in part only by a search (z3); tests/forced.py runs both.

F.finish() is meant to refuse a rule whose two sides could differ by the prime (plan/bounds.py). It takes the weights' sizes from F.weight_size, and plan/once.py checks that the commit program proves them. Where intervals are too coarse, F.known(product, size) states a fact, which is trusted. So is the set F.in_field, of rules that need only hold modulo the prime. The planner also refuses: masks on a card's axis, on lanes or on an exact claim, or that a term, public array, coefficient or copied definition would lack, lose or move, a bound without a mask of its own, sums of terms with unlike masks, a chunk masked otherwise than its place, entry 0 of a bounded axis, and sum-checks that would end at a mask of their weights; keys of sum, at, local, hot or on= that the tensor lacks; numbers that aren't exact, bounded sizes as numbers, division by words, arrays cut otherwise than their axes, planes past the table and empty axes; a tensor ruled twice, rules on a copy, on another function's table or after the end, edits of a fixed table's rules, exact rules in a commit program, a reach set after its test, writes to what rules read as public, and a second or unproved list of facts. Some sound functions are refused too, such as a whole quotient of a lone form or a rule stated twice. Four ways past the refusals on masks are trusted: Tensor.as_written, evaluate(unmet=True), terms.begun and Weights.padded. int(), comparisons and numpy arrays of a bounded size give the bound. spec/LIMITS.md has the open faults of planner and audit, which reads no setup program.

## Where things are
[ARCHITECTURE.md](../ARCHITECTURE.md) lists the files. plan.size counts a proof's bytes, and plan.bill splits them by kind.
