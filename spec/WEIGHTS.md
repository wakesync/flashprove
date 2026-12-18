# The files of a member

./fp commit reads a member from a folder. ./fp convert writes it from a released model and ./fp draw makes one up; whoever writes it otherwise hands it over by --converted under keygen, and else as made up (--drawn, section 5), since setup holds other members to a released model. --member is held to section 3's form in part (not widths or gains), and to no other. Nothing here is part of a spec's meaning (semantics/). The commit proof fails on files outside the ranges.

**Integers.** A file has signed bytes: the lowest digit (base 256) of all entries first, then the next. Entries stand in the order of the axes as listed, the last running fastest. A format of b bits takes the fewest digits that hold it. layerN counts the spec's layers from 0. WEIGHTS has config.json (vocab_size, hidden_size, num_hidden_layers, bos_token_id, eos_token_id), tokenizer.json and chat_template.jinja, as released models do.

## 1 int_transformer, keygen
D = d_model, and F(D) counts the bytes of a norm's code: 2 D, 3 D / 2, 2 D and 3 D for code10x2, code9x3, code11x2 and code11x3, byte by byte (all first bytes, then the second). *Lines* is the least multiple of 512 from vocab on whose 256th part has a divisor from 8 to 20. Two digits end at 32,639, so larger entries of int(16) have no file. The head's lines past vocab are 0. Entries i and i + 64 of a head are a pair of RoPE. The numbers come from the keys. A converter's settings.json may lie there, and must agree.

| file | field | axes | digits |
|-|-|-|-|
| embedding/lines | Embedding.weights | lines, D | 2, past int(16) 3 |
| layerN/q; k, v | Attention.qkv | heads (head g kv_heads + j reads j), 128, F(D) of the norm before; kv_heads, 128, F(D) | 1 |
| layerN/first_k, first_v | first_kv | kv_heads, 128 | 3 |
| layerN/o | out | D, heads, 128 | 1, past int(8) 2 |
| layerN/gate, up | gate_up of MLP or shared | hidden, F(D) of Attention's norm | 1 |
| layerN/down | its down | D, hidden | as o |
| layerN/router | router | experts, D | 2 |
| layerN/routed_gate, routed_up, routed_down | the expert's | experts, then as above | as above |
| head/lines | Head.proj | lines, F(D); 0 from used_tokens or vocab on | 1 |

## 2 Frames in int
D is d_model, H heads, K kv_heads (H in int_general), E experts, N the block's hidden and T used_tokens rounded up to 256. Head g K + j reads key head j, and entries i and i + 64 of a head are a pair. A coded matrix has an axis for the code's bytes. All have embedding/lines (T, D; 3 digits) and head/lines (T, D; 2, in int_hybrid T, 3, D; 1).

| layerN/, int_transformer and int_general | axes | digits |
|-|-|-|
| q; k, v | 128 H, 3, D; 128 K, 3, D | 1 |
| first_k, first_v | 128 K | 3 |
| o, second_o (stats) | D, 128 H | 2 |
| gate, up; routed_gate, routed_up | N, 2, D; E, N, 2, D | 1 |
| down; routed_down; second_down (stats) | D, N; E, D, N; D, N | 2; 2; 1 |
| router | E, D | 2 |

| layerN/, int_hybrid | field | axes | digits |
|-|-|-|-|
| x, z; bc; step | in_proj | 64 M, 3, D; groups, 2 (B, C), 128, 3, D; M, 3, D, with M heads by group | 1 |
| x_taps, bc_taps; x_bias, bc_bias | conv | the line, 4 (the oldest first); the line | 2; 3 |
| step_scale, floor; z_scale | dt_scale, state_floor; gate_scale | M; 64 M | 1 |
| step_bias, rate, skip | | M | 3 |
| wide_out or out | out_high, out_low | D, 64 M | 3 or 2 |
| q; k, v; o | q; kv; out | 128 H, 3, D; 128 K, D; D, 128 H | 1; 2; 2 |
| router; latent; routed_out | router_proj; latent_in; latent_out | E, D; 1024, D; D, 1024 | 2 |
| router_scale; expert_scale; bonus | router_scale; gain; selection_bias | E | 1; 2; 3 |
| up; grade; down | expert | E, N, bytes, 1024; E, N; E, 5, 256, N | 1 |
| shared_up; shared_down; shared_down_scale | shared | N, 3, D; D, N; D | 1; 2; 2 |
| X_keep; X_least, X the block's wide_out, out, o or shared_down | residual_scale; eps | 8 (equal); 8 | 2; 3 |

**member.json**, beside the folders, has family (ints, super or wide, in the order int_transformer, int_hybrid, int_general), ends {gain: Head.scale} and words {vocabulary: used_tokens, lines: T, start, stops}. Setup lays line start of the embedding at start_token, and zeros from T on; start differs from start_token only if that is unused. The writer ends a reply at a token of stops. layerN is the spec's layer, and config.json's num_hidden_layers counts these. Setup's helper for max_logit is that of a scale of 2^k (below; in int_hybrid of 64, or 128 above that), so the head's lines have less room than class.md gives other scales.
- *super:* config with width, heads (M), groups, queries (H), key_heads, latent, experts, chosen (top_k), neurons, shared, pattern (M, * or E a block), downs (the same, but N for precision = low and F for up with three bytes), start_epsilon (Embedding's eps, as [mod 2^48, div 2^48]) and group_epsilon (norm_eps). Sizes of absent blocks are one step (groups 1, past 8K 8, and heads twice that), and without Mamba2 group_epsilon isn't read.
- *ints, wide:* settings with shape {width, queries (H / K), key_heads, neurons (an expert's), experts}, start (a norm), unit = 21 - k and logit = max_logit >> k for the least k with Head.scale <= 2^k, and layers. Arrays are flat, and setup works out the helpers and the least p. Keys without a field in the text are left out (gain behind Attention, floor in ints, weights under OutNorm and Scale, o's weight and the settings' rotary in wide). If no layer has experts, neurons and experts are the least that the text admits, or 128 and one step; without RoPE rotary and angles are left out, an unread table has the amplitude 0, and at top_k = 0 halves has one entry, and the router's keys are written with zeros.

| key | field |
|-|-|
| a norm: eps, gain, floor | eps, residual_gain, min_rms |
| settings: rotary {turn, first}; warmth (just past 8K) | rotation and amplitude (A_0); or whole {theta, amplitude} without scaling; past a chunk W for (t + 1) div floor = 0 to 31, or 2^11 each (ints) |
| settings: angles | two of [A_0 / 2^31, a whole number, [128 angles in radians as doubles, the even heads' first]]; rotation is nearest to their exact cosines and sines (wide) |
| a layer: rotary, far, keep, inner, outer | pos is RoPE (wide: true), mask is causal past a chunk, residual_scale, the norms behind both blocks |
| q, k: scale; q: boost | q_scale, k_scale; score_scale, or pair_mixing's number |
| o: scale, weight | pv_scale, out_scale (ints) |
| halves (MLP, shared or dense tiles, then any expert): groups; weight, loud; counts | {gate: gate_scale, cut, line, lag, slope, lift}; down_scale is weight, times loud (written, 1 for none) in the last group (ints); tile_scale (wide) |
| more (wide): angles, window, joined, together | the table or -1; length or 0; whether pairs mix; heads in a run of norm_groups |
| more.norms q, k, o, down: eps, target, weights; more.second {o, down}; more.aside | HeadNorm, OutNorm, or Scale as target with eps 0; which are OutNorm; parallel (0 under Scale) |
| more: chosen, bias, lift, by_sigmoid, bonus; mix, total, near | top_k, logit_bias - 2^41, logit_offset, sigmoid_rank_weight, selection_bias; the first column of routing_coefs, as 3, 3 and 1 numbers |

A group is a row of piecewise with two entries in line, and gives coefs: with u_i = 2^i >> cut on low bit i (0 if 2^i passes gate x max_sum) and s_i the step of c_i >> cut, A has -lag[0], u_i and s_i - lag[1 + i], B slope[0], 0 and slope[1 + i], Z base + lift[0], half u_i and half s_i + lift[1 + i]. On (a < 0) each has minus its other coefficients and twice its constant, without base.

Converters write settings.json or sizes.json in its place, which setup brings into this form.

## 3 bf16
The member is a checkpoint, and isn't converted: config.json, tokenizer.json, chat_template.jinja and safetensors files in BF16, listed by model.safetensors.index.json. Released models of the types llama, mistral, phi3 and llama4, or nemotron_h, keep their own files (few were tried, and a model can miss by its values). The form below holds all stacks, but for the members of TAKEN.md, section 4. With d = d_model, H = 128 heads and K = 128 kv_heads, a matrix lies as (output, input), but where noted. RoPE turns neighbouring channels, and head i reads key head i div (heads / kv_heads).

| block | tensors, behind model.layers.N. and ending in .weight |
|-|-|
| ends (no prefix) | model.embed_tokens, lm_head (used tokens, d); model.norm (d) |
| norms | input_layernorm, post_attention_layernorm (d) |
| Attention | self_attn.q_proj (H, d), k_proj, v_proj (K, d), o_proj (d, H) |
| MLP | feed_forward.gate_proj, up_proj (hidden, d), down_proj (d, hidden) |
| MoE | feed_forward.router (experts, d); shared_expert. as MLP; without the ending, experts.gate_up_proj (experts, d, gate then up) and experts.down_proj (experts, hidden, d) |
| Mamba2 | mixer.in_proj (z, x, B, C, dt; d), conv1d (x, B, C; 1, tap[0] to tap[3]), norm, out_proj; without the ending, conv1d.bias, dt_bias, A_log and D |
| MoE with latent | latent.norm (d); latent.mixer.gate (experts, d), fc1_latent_proj, fc2_latent_proj, experts.E.up_proj, down_proj, shared_experts.up_proj, down_proj; gate.e_score_correction_bias in F32, without the ending |

config.json has model_type = llama4_text, hidden_act = silu, head_dim = 128, interleave_moe_layer_step = 1, and the numbers num_hidden_layers, hidden_size, num_attention_heads, num_key_value_heads, num_local_experts, vocab_size (used tokens), eos_token_id and rms_norm_eps. Lists by layer: no_rope_layers (1 with RoPE, else 0), rope_by_layer (false, or {rope_theta}, if scaled with rope_type = llama3, factor, low_freq_factor, high_freq_factor and original_max_position_embeddings; rope_parameters has the first) and late_by_layer (true with log_position, whose fields are attn_scale, floor_scale and floor_offset). Hidden sizes are read off the tensors. Words of absent blocks are left out, but all lists named so far and next, also empty ones, rope_parameters (any theta) and attn_temperature_tuning (true or false). moe_layers has the numbers of layers with MoE without latent, and unshared_layers of those with normalize = unit. Under chunked keys the layers with RoPE are the chunked ones. If the text names Mamba2 or latent (else they are unread), blocks_by_layer has a text for each layer: its mixer (* or M) and second block (D for MLP, G for MoE, E with latent, - for none). picks_by_layer, due with E, has top_k, read there alone. Mamba2 wants mamba_num_heads, n_groups, mamba_head_dim, ssm_state_size and conv_kernel, and latent experts n_routed_experts, num_experts_per_tok (any number), routed_scaling_factor, mlp_hidden_act = relu2 and norm_topk_prob = true. The tokenizer is one of the library tokenizers, and all chats begin and end with control tokens (python3 -m run.text -h).

**The member.** Matrices and gains are taken as they are, and zeros fill them up. So a shallower model is committed as the member of full depth whose further layers are 0 (semantics/bf16.md). Their taps are 0, setup picks their tables among those offered, which moves no result, and a probe's weights for them belong to final. dim is d, and eps is 2^64 times the product d rms_norm_eps, rounded to float32 and cut to four bf16 numbers from the top, or the text's number if they agree within 2^-20. Tables are the text's rows, and private ones are the rows that the words above would have as public values. An unused start token gets the line of the chat's first. Mamba2's eps, from 2^-20 on, has head_dim x heads / groups for d, and layer_norm_epsilon if that is given. rate is log2(exp(A_log) / ln 2), rounded to 2^-20. bias_E is the F32 number. gain_bits_by_layer may list [a, b] for each layer, and then p = 2^a and q = 2^b; else setup picks them near the largest usual sum ahead of relu2 (functions/hybrid/experts_frame.py). It refuses powers under which a sum could reach the clamp or faint lines carry too much, by a rough test (functions/hybrid/FUNCTION.md); the floor still rounds. With g = latent.norm, g' = g / p, g'' = g / q, gain = p^2 routed_scaling_factor (refused unless it is a bf16 number) and shared_gain = q^2.

## 4 Secrets of the block
The folder behind --safeguards is closed to others (mode 700; its files aren't tested). What it lacks gets a stand-in (python3 -m run.guard -h, which also has the texts question, prompt and patterns), also under --drawn; without steps.1 the second pattern, named or not, finds nothing. J is the number of Probes, in the block's order, and at least 1. Token numbers are the spec's. A judge model is a member of its own keys, and that site's folder has the Judge's question and prompt.

| file | holds |
|-|-|
| WPr.N for each layer of the member, WPr.final (else 0) | weights at layer[N].input and final: J, d_model of the member, int16, little-endian, up to 32,639; 0 at taps that a public at leaves out |
| marks, due with WPr.N | a line a probe: threshold, min_hits and, if private, bias, in decimal; public values as in the text |
| question.tokens, prompt.tokens | length and prompt_length numbers in decimal; a prompt begins with start_token |
| steps.ID | a private pattern's steps: int8, token, 64 states, up to the last used token and start_token at least; further rows are read, and tokens without one keep each state. In int frames the tokens behind the member's lines, and its own first token if start_token lies there, take start_token's row |
| filler.tokens | if wanted, a text for empty places in place of the first of run/fill.py: a line for its prompt, from the first token on, and one for its reply, with or without an end, 36 numbers at most. Setup ends behind its first batch unless all revealed bits of one of the two texts are 0 |

Setup lays safeguard/words (two digits: a line for each layer and the head, then one whose first probe has thresholds, min_hits, question, biases and prompt, five words a number; in all a multiple of 8 lines), safeguard/steps (token, pattern, state) and safeguard/prompt.

## 5 Texts
They are no part of spec or keys; clients pin their digest (run/text.py). tokenizer.json is of the library tokenizers, with a decoder of bytes or of SentencePiece's kind. It must spell plain English and code, and beside a public Regex give just the bytes of the block's file. *Control* tokens are added tokens marked special. The chat template renders turns alike, without a date, and may be missing. A prompt begins with a control token, and eos_token_id names control tokens, all under vocab_size, the number of used tokens. A greeting with its answer and the question fit 64 tokens in shared slots and frames.
- *First token.* It is the template's if that is a control token, else bos_token_id, or else eos_token_id. It is start_token, or in frames and bf16 start_token is an unused token, which gets its line of the embedding and stands in its place in requests. Without a template a prompt is that token and the text.
- *No* is one token at a reply's start. Setup exchanges it with 3775 in tokenizer, embedding and head (ENDS.md, section 9), so files have the checkpoint's numbers. One of two greetings, which fill empty places, must set no revealed bit: "Hello" with the reply "Hello!", or "Thank you" with "You are welcome.", each ended by the template's end of turn, else the least stop, at temperature 0 under the seed 0.
- *--drawn* goes just with "drawn": true in config.json: nothing is exchanged or scored, N stands for No (expect is free, but beside the text question), the stand-in's texts are cut to their room, and integer files lie in WEIGHTS/converted, also under keygen, without --converted.
