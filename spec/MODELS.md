# The language of models

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../CREDITS.md)).

A model file describes a single model, or a class. LANGUAGES.md has tokens, lists, files, digests and the way to keys, and semantics/ prints the meaning, which lean/KL/Eval* defines.

## 1 Syntax
A file has one or more models. Each begins with the keyword model and a name. Then come braces with items, or else = and two or more names with | between them (a *union*), with or without braces that hold require lines. Items are
- name = expression
- a *variable*, which has one private value in the model: "private A <= name <= B step g" for a size, "private name" (or "private name = private", the same) for any value of the field that reads it, or "private name = expression" for a value with a choice or the word private in it, but not bounds or a variable alone
- require and a constructor of section 2, each once (activations once for each pair of weights)
- last, two or more of "variant NAME { name = expression … }"

Expressions have these further forms:
- Atoms: private; "private A <= B step g"; in integers by_layer(list or file).
- Repeats: a name in place of the nat.
- A fourth level: sums with | between them, as in mask = causal | window(2048). Two or more are a *choice*, which is private.

**Bounds.** A size from A to B is a multiple of g, and so are A <= B. "step g" may be left out for 1, and A (with its <= ahead of a name) for g.

**Names.** "name = expression" sets a field of the model if section 2 lists the name, and otherwise only names a value. Either way later items may use the name, but require lines, numerics and constants, which are written in place. A variable with the name d_model also sets that field. A name is bound once, before its use, and isn't a *word* of its scheme (Attention, gated, none). Each name that isn't a field must be used. A list may be repeated by the name of a number, and v * [x], for a variable v, is allowed only as a whole stack.

**Values.** Each is public or private.
- A literal is public, and the same at each place where it stands. A file may stand for an array. An array wants public sizes on its axes, and a bare integer stands for all its entries (but in amplitude and require, and on the axes _ and curve).
- by_layer is public. It has an entry for each layer up to the greatest depth of its own model or family (in a member's text, its depth), and layer i takes entry i. Just the entries that no place reads are none, in a file [], so none is no value there; equal lists or files count as one, wherever they stand. It stands within blocks, but not in a variable's value or a format's arguments, in fields of integers, arrays, formats and words, but sizes and lists of formats. An entry is no file.
- private, bounds and choices are picked anew at each place, also through a name. Only variables are shared. One that isn't a size is read by one field of one constructor, and none stands for a block or layer.

**Choices.** Nested choices are flattened, keep their order, and have at most 256 alternatives, no two of them equal; two variables differ. A choice or a variable may stand in a constructor's field that lists private, a size or a choice, with values of the field's type, and a choice also in layers, among lists alone or blocks alone.

**Layers.** The field is a stack or a choice of stacks. A stack is a nonempty list of layers, or v * [layer] with A >= 1 and B <= 256. A layer is a nonempty list of slots, or a choice of such lists; a slot is a block (Attention, MLP, MoE, Mamba2, TiledMLP) or a choice of blocks, and a slot where a layer is due stands for the list of it alone. A variable that counts layers stands once in the field and nowhere else.

**Constants.** In integers the field constants names one file for what the text leaves out. It is a JSON object without spaces, with keys in the order of their bytes. A key is a *path*: a block's constructor, Embedding or Head, and the fields down to the value, as in Attention.norm.eps. Alternatives of a choice share their path. With [] behind it, in blocks, the value is a list as in by_layer, with [] just where no place reads the key; else it holds at all places. Values are integers, strings, or lists of these, nested at most 8 deep. A string is a word, a format or range as the canonical form prints it, or private, which wants scales = private and, like none, isn't taken in lists. The object may be empty.
- A field that is left out takes the entry of its path. If its only form is a constructor, it is that one with all fields left out (so embedding and, but in int_transformer, head may be missing), and a constructor but a format may be written without fields (act = piecewise). An optional field is filled just if a key begins with its path, and then not with none. What is written leads.
- Sizes (also head_dim, top_k, state, conv, latent, tile, chunk and block, but not max_top_k or bytes), flags, reals, fields that list a choice, have a default or offer a constructor beside other forms, the model's other fields and all within a variable never come from the file.
- A missing field without a key, a key that no place reads, both forms of a key, scales = private without such a value, and beside it numbers for a field that may be private (these stand in the text) are errors.

The text is filled first, and all that follows reads the result (fp full prints it). Canonical form and digest are those of the text as written, where a constructor without fields is left out if its field is due and has no other form. A member's text, a judge model or a class with fewer kinds of blocks has a file of its own, or writes all fields.

**Variants** are functions on one commitment. Each sets just the fields that are marked so, which change no member (Lean's bothVariantsAreCommitted shows it from the first to the second alone; lean/RUNS.md doesn't claim it), and the model leaves these out. Their names differ, and no two are equal. The line "prove MODEL.NAME" picks one.

**Files.** The last model is the file's. If it is a union, the others are its *families*: each is named once in it, is no union and has no variants, and all have the same vocab, used_tokens and context. Their numerics may differ among the schemes in integers. Otherwise it is the only model. Names of models differ. used_tokens must be written beside a variable and in families.

**Canonical form.** A lone model is "model M {". Families are M1, M2, … in the union's order, followed by "model M = M1 | M2 | …", with braces if it has require lines. The lines are the variables v1, v2, … ("private A <= vK <= B step g", without step 1; else "private vK = value", or "private vK" if the value is the word private); the fields but layers (used_tokens = all too, beside variables and in families); "bK = block" for each distinct block, by first use; layers, with these names; require lines, in the table's order and by rising weights; and "variant V1 {", …, whose lines have two more spaces. Variables are numbered by their first use in the lines behind them, those within a variable's value ahead of it. In place A is left out if it is g. A layer is always a list, or a choice of lists. The line is "prove M.VK".

## 2 Catalogs
numerics names the *scheme*, which has its own words. *size* is pos, a variable or bounds. The axis tiles counts runs of 128 neurons, channels is heads x head_dim, terms is 8 in a block and absent in Embedding, planes is Q + P + 2 and curve a row of piecewise (semantics/int_transformer.md). Weights aren't written, but for their formats. In int_transformer RoPE has just one of theta and rotation, and scaling only beside theta.

**int_transformer**

| constructor | fields |
|-|-|
| model | numerics: int_transformer; constants: none, file = none; scales: public, private = public; range_check: keygen, commit_proof; vocab: pos; used_tokens: all, pos, private = all; d_model: pos, variable; context: pos; embedding: Embedding; head: Head; layers |
| Embedding | weights: format, range; norm: RMSNorm |
| RMSNorm | eps: uint(90), private; target_norm, shift: pos; out: clamped; code: code10x2, code9x3, code11x2, code11x3; residual_gain: none, uint(44), private |
| clamped | bits, saturating_bits: pos; flag: none, signed, symmetric |
| CodedLinear | weights: format; max_sum: pos; nonlinearity_bound: none, standard |
| Linear | weights: format |
| Attention | heads, kv_heads: size; head_dim: pos; qkv: CodedLinear; first_kv: format; pos: none, RoPE, a choice; temperature: none, log_position, a choice = none; mask: causal, chunked, a choice = causal; q_scale: uint(16)[heads, 64], private; k_scale: uint(16)[kv_heads, 64], private; q_shift, k_shift, v_shift: pos; q_spectral_bound: none, implied, uint(46)[heads]; k_spectral_bound: none, implied, uint(46)[kv_heads]; score_scale: uint(22), private = 1; v: clamped; softmax: exp16, exp18, bit_curve, blockwise; pv_scale: uint(44)[heads], private; pv_shift: pos; min_reciprocal: nat = 0; out: Linear; out_scale: uint(22), private; norm: RMSNorm |
| RoPE | theta: real, optional; rotation: int(48)[64, 2], private, optional; scaling: none, llama3 = none; amplitude: uint(46)[64], private; table: nearest, recurrence; period: none, pos = none |
| llama3 | factor, low_freq_factor, high_freq_factor: real; original_context: pos |
| chunked | length (first): pos |
| log_position | scale: real; floor: pos; offset: nat = 1 |
| exp16 | shift (first): pos |
| exp18 | shift (first): pos |
| sigmoid10 | shift (first): pos |
| sigmoid11 | shift (first): pos |
| bit_curve | shift: nat; offset: int; out_bits: none, pos = none; cells: none, int[_, 3] = none; pins: nat, optional; lengths: int[_], optional; rule: int[_, _], optional; gates, forms: int[_, _, 3] |
| blockwise | curve (first): exp16, exp18, bit_curve; chunk, block: pos; own_chunk: blocks; rescale_factors: pos[_]; rescale_bits, guard_bits: nat |
| MLP | hidden: size; gated: flag; gate_up: CodedLinear; gate_scale: uint(7)[tiles], private; act: piecewise, piecewise_bits; shift: pos; down: Linear; down_scale: uint(22)[tiles], private; residual_scale: uint(22), private, optional; norm: RMSNorm, optional |
| piecewise | steps: pos[_, 2]; curves: int[tiles, curve] |
| piecewise_bits | steps: pos[_, 2]; coefs: int(25)[tiles, 3, planes], private |
| MoE | experts: size; top_k: pos; weight: on_input; router: Linear; gate: sigmoid10, sigmoid11, bit_curve; expert, shared: MLP; residual_scale: uint(22), private; norm: RMSNorm |
| Head | proj: CodedLinear, Linear; max_logit: pos, optional; scale: uint(7), private; shift: nat; mask_bits: pos |

**int_hybrid**

| constructor | fields |
|-|-|
| model | numerics: int_hybrid; constants: none, file = none; scales: public, private = public; vocab: pos; used_tokens: all, pos, private = all; d_model: pos, variable; context: pos; embedding: Embedding; head: Head; layers |
| Embedding | weights: format, range; norm: RMSNorm |
| RMSNorm | out: format; overflow: clamp_high_bits; eps: uint(69)[terms], private |
| Head | input: codes; weights: format; scale: uint(7), private; shift, max_logit: nat |
| Linear | weights: format; ref_row_norm: nat |
| CodedLinear | input: format; bytes: pos; weights: format; ref_row_norm: nat |
| PackedLinear | weights: format; ref_row_norm: nat |
| Mamba2 | heads, groups: size; head_dim, state, conv: pos; precision: high, low, a choice; in_proj: CodedLinear; out_high, out_low: Linear; act: silu_tables; dt_scale: int[heads], private; gate_scale: int[channels], private; state_floor: nat[heads], private; norm_eps: nat, private; scan: standard, extended; residual_scale: int, private; norm: RMSNorm |
| Attention | heads, kv_heads: size; head_dim: pos; q: CodedLinear; kv: Linear; qkv_out: list of formats; out: Linear; pos: none; mask: causal = causal; softmax: exp, blockwise; residual_scale: int, private; norm: RMSNorm |
| blockwise | curve (first): exp; chunk, block: pos; own_chunk: whole; rescale_bits, guard_bits: nat |
| MoE | experts, top_k: size; router: sigmoid; router_proj: Linear; router_scale: int(8)[experts], private; selection_bias: flag; normalize: chosen; weight: on_output = on_output; gain: int[experts], private; latent: pos; latent_in, latent_out: Linear; expert, shared: MLP; residual_scale: int, private; norm: RMSNorm |
| MLP | hidden: size; act: relu2_routed, relu2_shared; up: CodedLinear, a choice; neuron_scale: private, optional; down: Linear, PackedLinear; out_scale: int[d_model], private, optional |

**int_general**

| constructor | fields |
|-|-|
| model | numerics: int_general; constants: none, file = none; scales: public, private = public; vocab: pos; used_tokens: all, pos, private = all; d_model: pos, variable; context: pos; embedding: Embedding; bias_block: nat, private; head: Head; layers |
| Embedding | weights: format, range; norm: RMSNorm |
| RMSNorm | out: format; overflow: clamp_high_bits; eps: uint(90), private; min_rms: uint(34), private; residual_gain: none, uint(44), private |
| Head | input: values; weights: format; scale: uint(7), private; shift, max_logit: nat |
| Linear | weights: format; ref_row_norm: implied |
| CodedLinear | input: format; bytes: pos; weights: format; ref_row_norm: implied |
| Attention | heads, kv_heads: size; head_dim: pos; qkv: CodedLinear; first_kv: format; q_norm, k_norm: Scale, HeadNorm, a choice; pos: none, RoPE, a choice; q_scale, k_scale: uint(16)[heads, 64], private; v_out: format; pair_mixing: uint(22)[heads, 2], private; mask: causal, window, a choice = causal; softmax: exp; pv_scale: uint(44)[heads], private; pv_shift: pos; min_reciprocal: nat = 0; out: Linear; out_norm: Scale, OutNorm, a choice; norm: RMSNorm |
| RoPE | rotation, amplitude: private; table: recurrence; head_sets: pos |
| window | length (first): size |
| Scale | by (first): uint(20), private |
| HeadNorm | eps: uint(90), private; target: uint(60), private; weight: uint(22)[heads, 128], private; norm_groups: uint(1)[heads, heads], private |
| OutNorm | eps: uint(90), private; target: uint(60), private; stats: Linear; parallel: uint(22), private, optional |
| TiledMLP | tile: pos; dense_tiles, experts, expert_tiles: size; top_k: size from 0; gate_up: CodedLinear; gate_scale: uint(7)[dense_tiles], private; expert_gate_scale: uint(7)[expert_tiles], private; act, expert_act: piecewise_bits; tile_scale: uint(11)[dense_tiles], private; expert_tile_scale: uint(11)[expert_tiles], private; down: Linear; out_norm: Scale, OutNorm, a choice; router: Router; residual_scale: uint(22), private; norm: RMSNorm |
| piecewise_bits | coefs: int(25)[tiles, 3, planes], private |
| Router | proj: Linear; max_top_k: pos; logit_bias: uint(46)[experts], private; logit_offset: uint(46), private; sigmoid_rank_weight: uint(22), private; selection_bias: uint(22)[experts], private; routing_coefs: uint(38)[7, max_top_k], private |

**bf16**

| constructor | fields |
|-|-|
| model | numerics: bf16; vocab: pos; used_tokens: all, pos, private = all; d_model: pos, variable; context (by variant): pos; softmax (by variant): exact_scores, rounded_scores; norm: RMSNorm; layers |
| RMSNorm | eps: big, private; dim: width, private = width |
| Attention | heads, kv_heads: size; head_dim: pos; pos: none, RoPE, private; temperature: none, log_position, private = none; scale: standard, private = standard; mask: causal, chunked = causal; kv_map: grouped, private = grouped |
| RoPE | theta: real; scaling: none, llama3 = none; period: none, pos = none |
| llama3 | factor, low_freq_factor, high_freq_factor: real; original_context: pos |
| chunked | length (first): pos |
| log_position | scale: real; floor: pos; offset: nat = 1; rounding: joint, apart |
| MLP | hidden: size; act: silu, relu2; gated: flag |
| relu2 | min_step_bits, clamp_bits: nat |
| MoE | experts, top_k: size; router: sigmoid, sigmoid_lut; selection_bias: flag; normalize: none, unit, chosen, a choice = none; weight: on_input, on_output; latent: pos, optional; gain, shared_gain: private, optional; input_gains: separate, optional; expert, shared: MLP |
| Mamba2 | heads, groups, head_dim, state, conv, bc_bits: pos; dt_clamp: int[2]; decay_cutoff, gate_grid_bits: pos; norm: RMSNorm |

**require** (semantics/class.md)

| constructor | fields |
|-|-|
| activations | head_weight: pos; causal_weight: nat = 0; max: nat; tail: nat[3]; checkpoints, row_scalars: nat; merge: none, nat = none |
| weights | pair, last: nat[3] |
| causal_heads | group: pos; max: nat |
| causal_layer | group: pos |

**real**, for sources alone

| constructor | fields |
|-|-|
| model | numerics: real = real; vocab: pos; used_tokens: all, pos, private = all; d_model: pos, variable; context: pos; start_token: any, nat = any; norm: RMSNorm; residual_scale, logit_scale: real, private = 1; head_bias: true, false = false; layers |
| RMSNorm | eps: real, private; dim: width, private = width |
| Attention | heads, kv_heads, head_dim: size; pos: none, RoPE, private; mask: causal, chunked, window, a choice = causal; temperature: none, log_position, private = none; scale: standard, real, private = standard; kv_map: grouped, private = grouped; bias: flag; qk_norm, out_norm: none, RMSNorm, a choice = none |
| RoPE | theta: real, private; scaling: none, llama3 = none |
| llama3 | factor, low_freq_factor, high_freq_factor: real; original_context: pos |
| chunked | length (first): pos |
| window | length (first): pos |
| log_position | scale: real; floor: pos; offset: nat = 1 |
| MLP | hidden: size; act: silu, gelu, gelu_tanh, relu2, private; gated, bias: flag |
| MoE | experts, top_k: size; router: sigmoid, softmax, a choice; selection_bias: flag; normalize: none, chosen, a choice = none; gain: real, private = 1; weight: on_output, on_input, a choice = on_output; latent: none, pos, a choice = none; expert: MLP, a choice; shared: none, MLP, a choice = none |
| Mamba2 | heads, head_dim, state, conv, groups: size |

## 3 Membership
A *member's text* is a lone model without open size, choice or depth. It may keep private and variables of values. It **fits** a file if it fits the lone model or a family, F:
1. Constants and files are put in (constants and scales aren't compared), and by_layer is read at its layer. The line prove puts in its variant; else variants are equal.
2. All fields match key by key, and layers as written: a literal by the same, a choice by one alternative, bounds by a size within them, v * [layer] by v layers, and private by private, numbers or all. A variable of F takes one value at all its places, wholly public or a variable of the member. An array of equal entries doesn't match a bare integer.
3. theta under table = recurrence is read as its rotation, and a bare amplitude as 2^31 times it.
4. The member keeps the require lines of F and of the union, and the rules on sizes of semantics/.

The answer names the first family that fits, and the least sizes v1, v2, … in this order, of variables that a matched place reads, but no stack or other choice. A fit reads no weights, ties no name to a commitment, and doesn't promise that the model can be committed: ranges of weights and private values are the commit proof's, and the GPU prover serves fewer (TAKEN.md, section 4). Nor does it test that no routed expert has the least bias, which pads (semantics/bf16_mixed.md). No key, commitment or proof reads a member's text, which is the provider's secret, like this answer.

## 4 Meaning
[semantics/](semantics/README.md) prints each word's function on integers or bf16 numbers, with all roundings and clamps, and each private value's range. No word means a function on real numbers, and no theorem ties the roundings to real numbers as a whole. context is the longest pass, and like a key's length counts positions, among them start token, question and prompts. Zeros pad a smaller network, so no size is a lower bound. Units are the provider's, so a value of eps says nothing of a real epsilon. int_transformer and int_general have tables for activations, and no text says that these are near SiLU; their first keys and values are weights, which standard attention lacks. CodedLinear can add a constant, crafted weights can run other curves on a table or on relu2, faint keys may hold or lose any share of a row (about a fifth in searches within the converter's bars, which no key holds), and Mamba2's scan drops what decays under a floor. Public numbers that were fitted to weights can name the model. ENDS.md, section 9, says how far members can lie from common networks; in bf16 too a crafted file can be one model here and another on a GPU.

## 5 What is offered
The catalogs have more than can be proved. TAKEN.md has the sizes and values that check takes (semantics/class.md says which also bind members), and the members that the GPU prover doesn't serve. So not every stack of these blocks has keys: frames take one set of formats, shifts and tables, keygen one form of head, bounds and blocks of keys, bit_curve serves toys alone, and Mamba2 in bf16 excludes several private fields and Classifier.

## 6 Sources
A source says what a network is in standard words, and has no exact meaning here. "fp lower FILE … OUT" writes a spec for it: under --numerics in that scheme (int, the default, takes the first that serves), under --like MODEL as a member of that class or with its formats (a source with private parts takes none with public numbers), and under --settings from a converter's folder, with all numbers public. --context N shortens it, and --variant picks one of two. It refuses by name what the scheme lacks, and prints what it leaves to private numbers.
- Formats, shifts and tables, and for a class or past 8,192 the require lines, are copied from the example of this scheme and context.
- Masks and factors that begin past the context are dropped, lone blocks are joined into the scheme's layers, bounds are cut to the scheme's steps and limits, hidden is padded, vocab is raised to a power of two, and an unused token may become the constraints' start_token.
- In integers eps, gains and scales become private, and silu or gelu a private table. In int_general d_model gains 32 channels, and pos = none a private table. In bf16 a context past 8,192 becomes the variants of bf16.model. In bf16 eps becomes the first 24 bits of 2^64 d_model eps.
- In constraints a threshold t with a dot or exponent becomes floor(t 2^U + 1/2), with U = 18 in integers and 44 in bf16, for weights that count 2^-12 and, in integers, entries that count 2^-6.

fp fits, commit and run also take a source as the member, lower it first, and say whether a converter takes it. commit holds it to the checkpoint by sizes (statement/weights.py). Maverick fits all listed classes, and Nemotron 3 Super those in integers and hidden-bf16, without its least step. Maverick's factor on queries begins at row 8,191, so texts that lack it have context = 8191. fastest's text fits no class, since its formats differ.
