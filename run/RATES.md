# How often the rule passes

Measured rates of the rule on scores ([README.md](README.md), "The rule"), which [What a score tells](../guide/scores.md) sums up. Rates are percents of groups that passed, unless a line says otherwise, and hold for one reading. All but hidden-bf16's past 1K (and but one later read) were read on builds with [other formats of proofs](../HISTORY.md#planning-keys-and-other-steps), keys and commitments, and short bf16 on a commitment like bf16-alone's. On the listed converted files this tree's keys are built to give the same logits (in fastest past 8K those of III, where it was read anew in part). Equal scores tie format IV to them, whose batch programs this tree is built to keep (but a window in long bf16's first ones): fastest on 863 lines in whole places (623 at 1K, 152 at 2K, 64 at 4K, 24 at 8K), bf16 on 297 lines under paired keys in whole places (201 at 1K, 48 at 2K, 32 at 4K, 16 at 8K), hidden on 2,352 lines of Maverick and Nemotron (1,112 in each class at 1K, 96 at 4K, 32 at 8K; 1,743 with a bounded score), fastest past 8K on 36 (16, 8, 4, 5 and 3 by length), long bf16 on 15 lines (8, 4, 2 and 1 from 16K to 128K); on a build between IV and this tree, hidden-bf16 at 1K, by grades, on 452 lines of Maverick (329 bounded) and 104 of Nemotron (77), and under a trial key on 1,034 of Nemotron's 1,035 (the other holds a token whose number, and so its noise, the key changes), past 1K on 96 of Maverick (48, 32, 16; 57 bounded) and on 36 short ones of Nemotron again under longer keys of V. Under V's keys part of these ran again, with equal scores (by close builds): 584 in fastest (344, 152, 64, 24), 176 in bf16 (104, 48, 16, 8), 2,270 in hidden (1,071 a class, 96, 32), 30 in far (15 a model), in hidden-bf16 104 of Nemotron and 72 of Maverick (48, 16, 8 from 2K, equal to bf16's). Fastest and bf16 past 8K rest in V on equal programs and files, not on scores. So does Maverick at 1K in hidden-bf16. The new keys gave V's scores on one batch a key (about 6,600 lines, on shared texts, mostly not the model's own replies; long bf16 on 166, mostly texts on which its new window was picked; none for Maverick past 1K in hidden-bf16). About a quarter of the earlier ones have no bound, those from 4K few prompts, and bf16-alone, classifier keys and, outside hidden, shared places have none. 100 is rounded, and bounds no small rate of misses. Without the level any, honest int8 replies of Maverick would lack a proof in 0.3 to 2.1% in English, about 5% in middling languages and 17 to 26% in thin ones (FP8 a third), and none of 1,300 on Nemotron (seen replies up to 1K). The tables were read without the look for padding, which cost mixes up to 0.3 points (Nemotron past 1K more).

## Short requests
Each cell has groups of 30 (95% ends over resampled prompts), then groups of 100. Maverick spans its functions, with ten bits both in a variant for 1K alone and, where it was read, as published. Hidden and twelve bits mean the class for 1K (round) or a close variant. The class for 8K (rooms) has slightly other logits on Maverick, at 1K too, and has its own lines, behind the blind test and under "Up to 8K tokens". The class far has other logits on Nemotron at all lengths ("Past 8K tokens").

| server | Maverick | at 128 tokens | Nemotron | at 128 tokens |
|-|-|-|-|-|
| honest, English, common or mixed | 100 (99-100); 100 | 99-100 (94-100); 99-100 | 100 (100); 100 | 100 (100); 100 |
| honest int8, four middling languages | 97-100 (87-100); 97-100 | 64-86 (38-96); 77-98 | not tried |  |
| honest FP8, the same | 49-73 (25-97); 48-85 | 55-77 (27-94); 68-94 | 100 (100); 100 | 100 (100); 100 |
| honest int8, five thin languages, sampled | 41-71 (22-89); 33-84 | 62-81 (46-97); 42-82 | not tried |  |
| honest FP8, the same | 0-2 (0-16); 0 | 2-31 (0-76); 0-13 | 100 (100); 100 | 100 (100); 100 |
| honest, worst language (int8; Nemotron FP8) | Nyanja, Wolof 6-7; 0 (by short replies Japanese 0) | Japanese 0; 0 | 100; 96 | 100; 100 |
| 4.8 bits (Nemotron: its maker's FP8 and 4 bits), English or common | 99-100 (95-100); 99-100 | 96-100 (77-100); 98-100 | 100 (100); 100 | 100 (100); 100 |
| 4.8 bits, middling | 11-32 (1-66); 1-20 | 40-48 (8-76); 38-64 | not tried |  |
| 3.8 or 4 bits, English | 77-100 (44-100); 73-100 | 75-100 (39-100); 36-100 | not tried |  |
| 3.8 or 4 bits, common mixes | 18-77 (7-91); 3-79 | 18-83 (3-96); 3-83 | not tried |  |
| 4 bits, mixed | 72-100 (50-100); 45-98 | 94-100 (80-100); 88-100 | not tried |  |
| 2.9 bits, English | 0-1 (0-4); 0 | 14-21 (3-40); 1-3 | not tried |  |
| the same on half | 62-69 (44-84); 25-37 | 72-81 (50-96); 35-55 | not tried |  |
| 8-bit cache, or temperature 1.1, mixed | 100 (98-100); 100 | 99-100 (94-100); 99-100 | not tried |  |
| name and date, hidden, English or common | 20-25 (8-48); 1-8 | 8-58 (0-84); 0-19 | 66-74 (42-92); 29-34 | 53-70 (31-90); 10-30 |
| worst language | Hindi 80; 60 | Hindi 71; 34 | Chinese 90; 73 (blind: Telugu 99) | Portuguese 100; 100 |
| the same on half | 87-91 (75-97); 48-93 | 78-97 (57-100); 48-91 | 92-93 (80-98); 78-79 | 83-90 (72-97); 54-73 |
| stronger hidden lines | 0 (0); 0 | 0 (0); 0 | 0 (0); 0 | 0 (0); 0 |
| the same on a tenth | 17-91 (13-94); 0-80 | 18-94 (14-98); 0-85 | 20-28 (16-35); 0-1 | 20-50 (18-59); 0-8 |
| sibling, Nemotron as Maverick, seed, mode or an eighth of the experts shut, all replies | 0 (0); 0 | 0-4 (0-35); 0 | 0 (0); 0 | 0 (0); 0 |
| a tenth, sibling | 18-20 (14-27); 0-1 | 21-27 (16-32); 0-1 | not tried |  |
| worst language | Tamil 37; 6 | Tamil 50; 9 | not tried |  |
| a tenth, seed | 24-35 (20-48); 1-4 | 43-63 (34-78); 4-19 | 17-21 (13-25); 0 | 20-27 (16-36); 0-1 |
| worst language | Malayalam 49; Dutch 15 | Tamil 82; 64 | no worse; 1 | Sinhala 47; 6 |
| a tenth, mode | 37-76 (26-85); 11-61 | 74-94 (64-99); 34-86 | 16-42 (12-54); 0-3 | 34-60 (27-76); 2-17 |
| worst language | Filipino 88; 86 | Filipino 99; 99 | Nyanja 51; 4 | Sinhala 76; 41 |
| a quarter, mode | 7-40 (2-59); 0-10 | 27-74 (17-96); 1-36 | 0-3 (0-8); 0 | 1-14 (0-31); 0 |
| worst language | Filipino 62; 39 | Tamil 92; 87 | Nyanja 7; 0 | Sinhala 33; 1 |
| a tenth, experts shut | 48-72 (40-79); 12-43 | 57-90 (47-95); 18-72 | not tried |  |

**How these were read**
- Groups were redrawn from replies of at most 996 tokens that we had seen, mostly to 25 to 350 prompts a cell; swaps are random, among vLLM's replies. At 100 the ends are wider, up to 55 points in English, 75 in mixes, and from none to all in one language; bf16's at 128 tokens are wider still. At 256 tokens rates lie mostly between the columns, in mixes up to 12 points outside them.
- bf16 does not sharpen the check. It was read from proofs, without the set of 43 languages, at 128 tokens on an uneven half of the prompts, where ten bits read alike (name line: 64).
- The others come from an offline scorer of the proved functions, which equalled proofs on [samples](../HISTORY.md#planning-keys-and-other-steps).
- Seen replies were proved again under ten bits' published settings. Mixes read within 13 points of the variant, both ways. Honest int8 in five thin languages passed 60 sampled and 84 greedy (60-96; Shona 23, by two replies of 40), which missed its bars, and on the prompts in 43 languages 41 and 73 (54-94). Another conversion or other settings alone moved single thin languages by up to 63 points, either way. Of the variant alone are the 43 languages at 128 tokens, the 49 groups, the running alarm, the pooled rates and some cells at short limits. It mostly read kinder in thin languages (95 for 84), so its cells may too.
- On Maverick only the routed experts had fewer bits (values of published files, or plainly rounded by us, served as int8; the whole files weren't tried); on Nemotron the maker's whole files ran. Some servers rounded the makers' files at load. On Maverick plain 4 bits were tried in 44 languages (the 43 below and Chinese), seed and mode in 37 (mostly on 31 to 56 FP8 replies each), and other cheats in 6 to 12, so a worst language is the worst seen.
- Hidden lines in the tables are greedy (one try on sampled ones had its noise off, and read as a wrong seed). Sampling doesn't catch them better. Sampled replies were scored as if the server had read its noise at the places that the reply has without the line (an offset made in the scorer; int8 Maverick up to 1K, twelve bits, seen prompts, no proofs). Name and date passed 29 in English, 20 in Portuguese and 0 to 8 in five other languages, on half of the replies 91, 91 and 0 to 84, on a tenth 56 to 100, with no alarm. Two stronger lines passed 0, on a tenth 10 to 55 (up to 78 at 128 tokens). A server without that offset should read as a wrong seed (not scored). Nemotron's FP8, 4-bit and hidden-line replies end at 400 tokens, and half of its honest ones at a cap.
- In integers, behind 90 closed replies of its kind, pooled at all lengths, an honest group passed 100 in English and 39-58 in thin languages (alone 53-66), a group 0 with a tenth from a sibling or seed, and 7-44 with a tenth in the wrong mode.
- A later read of 8-bit caches (fastest, proofs of V by a test build and its own check, groups redrawn by a port of the rule, texts in part reused, 128K mostly sampled, with the look for padding, limit 400, 75 to 269 prompts a cell, chats 48 and 64, one try, not blind, a flag of the reader mended after a first read): an FP8 cache passed English 100, chats in other scripts 76-98, Turkish 20-93, and Somali, Amharic and Pashto 0 (with a bf16 cache int8 93-100, kinder than the rows here, FP8 2-71; an int8 cache 45-100, FP8 with scales by token 0-62), without an alarm. Up to 8K it passed 89-100 on made-up chats and 66-100 on 30 documents (ends from 6; levels 3.8-7.1 against 1.1-1.7), on 30 texts 72-99 at 32K and 14-96 at 128K (unscaled 14-60, scaled 90-96; ends 0-100), where an int8 cache passed 100, and scales by token 99-100 up to 32K. With FP8 weights too it passed 98-100 on chats' and agents' turns, 14-97 on documents and 34-98 in other languages.

**Honest servers**
- In 43 languages (46 to 112 prompts each, sampled) int8 missed most in Wolof 7-48, Nyanja 13-14, Shona, Zulu, Somali and Xhosa 25-59 and Hausa 57-79 (greedy: Wolof and Shona from 29), and FP8 passed under 2 in eight African languages. Ten bits scored 5 to 7% over twelve under int8 (3% under FP8), and in the five thin ones passed 41 against 70 on the same sampled replies (13 to 43 points apart; 73 against 88 greedy, at the edge of the noise; twelve by the scorer; on the first set 59 against 67, within it; a look after the fact).
- Greedy int8 groups in thin languages passed 73-95. Short replies cost honest groups their verdict: Portuguese 91-99, Chinese 96-100, Japanese 0-37 and Polish 11-40 passed, and at 128 tokens the first two 35-89.
- Of single replies 0.0-1.8% read not passed in thin languages (FP8 1.7-5.4), and 6-14% too short to tell in middling ones.
- The gap grows along a reply. Under int8 servers ten bits' gap on code rests on a few replies, and was 23 to 37% over that of the recipe "ten" without cells (on another conversion).
- [Served](../HISTORY.md#served-runs-of-short-requests) in hidden on Maverick, 3 of 60 honest asks didn't pass.

**False servers**
- Single languages pass fewer bits more often than their mixes: 4.8 bits 100 in Tamil at 128 tokens, 3.8 or 4 bits up to 100. In thin languages none passed. Of the 43 languages (sampled) plain 4 bits passed 23-99 in French, Spanish, Hindi and Portuguese, and under 9 elsewhere (greedy Italian up to 47, on 26 prompts). On 23 replies in Sundanese a tenth passed 66 by seed and 96 by mode, a quarter 29 and 83.
- One strong line passed 45-56 on code, and a long one on style 44 (7-84) among 64 greedy replies that ran to 1,000 tokens, mostly code and data (published settings, under a key for 2K tokens; bf16 45; 100 on half), 0 among shorter ones and about 9 in their mix.
- Maverick's sampled replies, proved as Nemotron's in 43 languages, passed 0, with an alarm but for short replies (Japanese 34); on half 0, on a quarter under 2 (Japanese 7), on a tenth 20 (17 to 31 by language, Japanese 53). A wrong seed alone reads alike, so this shows no more than that. On Nemotron no sibling and no greedy swap was tried, and singly, in English, consistent went to 23-38% in the wrong mode and 7% under a wrong seed (46-55 and 16 at 128).
- Beside exact replies more swaps pass where honest ones are noisy (counted): in thin languages a tenth at 4.8 bits 72-83 (90-92 at 128), at 4 bits 28-43, in the wrong mode 20-33.
- The tally beside a pass tells more. Groups of 30 that passed with no reply "not passed" and no unconfirmed ending, English or common: honest 77-100, 4.8 bits 66-100, the name line 1-6, a tenth by sibling or seed 4-13, in the wrong mode 22-45. A provider who picks its swaps can avoid both.

**By count**
- 1.2% of a passing group's tokens may be anyone's at 1,000 tokens a reply, and about 3% at 64 on average, also one reply in 30, and 45 replies in 100 may lie at twice the line. A fifth of a passing group (6 of 30, 21 of 100) may be replies of up to three tokens of anyone's choice, if a stop is near behind them. Crafted weights buy more (spec/LIMITS.md, "Scores").
- Replies to a repeated prompt, or of a kind with under 30, aren't held to the line: one of them and 6.4% may be anyone's (within 5% of all tokens), and the rest may lie at 16 units, or be any three tokens. All greedy replies to one prompt count as one cut.
- Scores count 2^-10 nats, and ties against the reply. A provider who picks tokens gains under 2 of these on each, where the line allows 31.

**Alarms and padding**
- Alarms, at 30: no honest group rang, which shows no small rate. A wrong seed rang in 99-100 (Polish 10, Japanese 27-33), a sibling in 100 (middling 26-27; blind: Chinese 85-87, Portuguese 54-55, Arabic 28-29), a wrong mode in 0-93, fewer bits and the name line in English never. --line-alarm rings on most bars, and falsely on 11-33 of int8 groups in thin languages (FP8 97-100). Of 49 language groups, most picked as hard and 30 on prompts by an AI, it rang on over 1.6% in 25 and 25 under FP8 (ten bits, twelve), and in 11 and 8 under int8; of 43 languages on other prompts, by people, in 19 and 19, and in 9 and 9.
- The sums of --running-alarm were set on Maverick under FP8 experts. Offline, on ten (the variant) and twelve bits, no honest stream of 3,000 requests rang in English and common languages (300 streams), but up to 86% did in middling ones under FP8 (none under int8), and in thinly known ones all under FP8 and 4% to all under int8. Another model, seed or mode rang after 8 to 18 requests (medians), the same on a tenth of the replies after 150 to 720, and a hidden line with a name after 70 to 240. Experts in 4.8 bits didn't ring within 1,000 (in middling languages after 290 to 410), and in 3.8 or 4 bits seldom in English, but after 165 to 210 in common languages. Nemotron read alike, and rang on no honest stream. bf16 is unread.
- The bars on padding were set on 33,667 honest replies that had been seen, of which 5 lay over, on two prompts in Urdu and Pashto, and no group drawn from them lay over 9/8 (1.10 at most). Mixed groups lost up to 0.3 points, and one set in Urdu 29. Of 10,392 others 2 lay over, both Nemotron's, and no group was lost; of 2,770 served ones 2, in Chinese and Japanese, and no ask's word changed. Honest lists of one word a line can read padded on Nemotron (4 of 884 replies behind long prompts, a missed bar; Maverick 0 of 2,012).

## A blind test
It is the only one, with fastest in its variant for 1K. Bars were fixed ahead, for one try on 1,732 new prompts by people (Aya's test split, about 250 a language). The shipped writer wrote the replies, and all scores come from proofs. Each cell has groups of 30, whole / at 128 tokens, over Maverick's three specs (bf16 at 128 in English alone), and Nemotron in hidden:

| server | English | Portuguese | Chinese | Turkish | Arabic | Telugu | Yoruba |
|-|-|-|-|-|-|-|-|
| honest, int8 | 100 / 100 | 100 / 78-88 | 100 / 64-67 | 87-100 / 92-100 | 100 / 99-100 | 100 / 100 | 97-100 / 96-100 |
| honest, FP8 | 100 / 100 | 99-100 / 75-87 | 96-100 / 64-70 | 74-98 / 78-98 | 99-100 / 100 | 99 / 100 | 0-70 / 12-45 |
| plain 4 bits | 100 / 98-99 | 65-67 / 58-60 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| 2.9 bits | 2 / 30-33 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| name and date, hidden | 17-28 / 21-32 | 10-17 / 9-12 | 0 / 0 | 0 / 0 | 1-5 / 2-5 | 1-2 / 4-7 | 0 / 0 |
| the same on half | 78-84 / 84-89 | 80-89 / 58-63 | 13-34 / 9-22 | 1-9 / 1-8 | 41-78 / 48-73 | 36-72 / 60-73 | 0 / 0 |
| sibling, seed, mode or a strong line, on all | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| a tenth, sibling or seed | 19-28 / 28-54 | 29-43 / 23-36 | 25-40 / 14-22 | 15-21 / 15-22 | 36-38 / 38-44 | 19-26 / 26-42 | 14-18 / 18-22 |
| a tenth, mode | 51-71 / 90-95 | 67-76 / 55-70 | 52-59 / 33-38 | 43-55 / 50-60 | 50-62 / 58-74 | 37-53 / 67-82 | 17-20 / 22-33 |
| Nemotron, honest | 100 / 100 | 100 / 100 | 100 / 100 | 100 / 100 | 100 / 100 | 100 / 100 | 100 / 100 |
| name and date | 44 / 42 | 47 / 57 | 96 / 76 | 9 / 43 | 67 / 89 | 99 / 95 | 2 / 0 |
| the same on half | 96 / 77 | 99 / 87 | 100 / 92 | 79 / 78 | 99 / 100 | 100 / 99 | 36 / 27 |
| seed or mode, on all | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| a tenth, seed or mode | 19-41 / 24-56 | 16-28 / 24-51 | 19-21 / 20-35 | 18-19 / 18-21 | 16-18 / 22-28 | 17-21 / 18-23 | 19-37 / 18-25 |

- The bars held rates near those above, they overlap (492 say only that no honest group rings), and 4 bits had none. Missed were 7 of 1,040: honest sampled groups in Turkish passed 74% under FP8 at ten bits (bar 80) and 87% under the service's int8 at twelve (bar 90), each at two lengths, and single replies of a sibling 8.4 to 8.8% in English (bar 8, in each spec). The 87 (66-100; 7 of 8 real groups) rests on one open reply of 250, which ten bits read at 4 units.
- No honest group rang: 0 of 56 real groups a server and mode, which bounds a rate only to 5%. At 128 tokens Portuguese and Chinese lose verdicts by short replies.
- Singly, in English, consistent went to 99% at 4 bits, 57-73% in the wrong mode and 21-23% under a wrong seed (Nemotron: 25-38 and 4); to a sibling 11% in Portuguese and 18% in Arabic. Sampled replies told as greedy rang in 0-1 in four languages. The mode on a quarter passed 12-35 in English and up to 43 in Portuguese, and 4 bits on half 97 there and 30 in Chinese. At 256 tokens greedy FP8 in Yoruba fell to 16-18.
- All specs judged the same replies, and bf16 was no sharper. Hidden lines were greedy, the writer had 60 more places for them, and the strong one steered under a quarter of the Chinese replies. On Nemotron 36-44% of replies end at the cap. Ends are as wide as above. Not in it: 4.8 bits, other thin languages, long prompts.
- Proved again under fastest's published settings, its replies, by then seen, read within 15 points (FP8 in Turkish 89).
- Hidden's class for 8K isn't in it. These replies, and Maverick's in the first table, were scored in it later, seen and without proofs ("Up to 8K tokens" has the terms). Nemotron's scores were equal. Maverick's honest scores were 1.00 of the class for 1K's (0.99-1.02; on code 1.03, up to 1.07), and rates lay within 13 points in this table, 9 in mixes and 47 in single thin languages, both ways. In five thin languages int8 passed 68-74 sampled and 86-90 greedy (FP8 0 and 13), and no honest group rang. Three bars were missed: that 86 (56-100; bar 88) and, as before, the sibling's single replies (8.8%) and a wrong mode in Panjabi at 128 tokens (4).

**hidden-bf16.** Maverick has bf16's rates. Nemotron was read once, from proofs of another format, on 3,520 seen whole replies, beside hidden's function. Honest scores were 1.02 of its (0.99-1.04), groups passed 100 and none rang. Its maker's FP8 and 4 bits passed 99-100; name and date 61 (29-87) in English and 85 (52-99) in common languages, on half 90-97; stronger lines 0, on a tenth 20-41; a wrong seed or mode 0 (104 to 120 replies), on a tenth 19-25. One cell lay over 10 points off, which missed its bar (name line, Portuguese: 48 against 61, 35 prompts). Unread on Nemotron: unseen prompts, another model, short limits but for 41 English prompts, served groups, the running alarm; and all other members, though the same bars judge them. Nemotron in bf16 isn't in the blind test.

## Up to 8K tokens
These are on Maverick, for groups of 30 that met the rule's numbers: on all replies; on half, a quarter, a tenth. They come from proofs under trial keys of to4K and to8K, in whole places (shared ones gave equal scores in samples; bits weren't compared), one try on 24 to 60 seen prompts a cell, of 2.6K to 6.1K tokens. So they show no small rate, and a rate may lie 60 points off, or more on the chats, which share openings. In to8K bf16 has 24 to 32 prompts a cell, since a time limit cut 508 lines. Levels are the rule's, whose line is 7.75.

| server | fastest: English documents | chats in other scripts | bf16: documents | chats |
|-|-|-|-|-|
| honest int8 | 99-100 (levels 1.2) | 100 (levels 1.5-1.9) | 100 (levels 1.2-1.3) | 100 (levels 1.4-1.6) |
| honest FP8 | 97-100 (levels 1.2-1.6) | 100 (levels 1.7-2.7) | 100 (levels 1.2-1.9) | 100 (levels 1.7-2.9) |
| 4 bits or 8-bit cache | 97-100; 100, 99-100, 98-100 | 86-100; 100, 100, 100 | 99-100; 100, 100, 100 | 94-100; 100, 100, 100 |
| 2.9 bits | 0-2; 59-76, 86-92, 97-98 | 0; 4-5, 33-47, 77-85 | 0-1; 75-84, 93-97, 98-100 | 0; 4-7, 40-43, 82 |
| name and date, hidden | 96-99; 100, 100, 100 | 100; 100, 100, 100 | 73-99; 91-100, 97-100, 100 | 100; 100, 100, 100 |
| two stronger lines | 0; 0-5, 1-33, 26-77 | 72-99; 92-100, 97-100, 100 | 0; 0-7, 1-38, 26-80 | 79-100; 94-100, 98-100, 100 |
| sibling | 0; 0, 0, 14 |  | 0; 0, 0, 13-15 |  |
| seed | 0; 0, 2-4, 35-42 | 0; 0, 0, 21-23 | 0; 0, 2-4, 35-43 | 0; 0, 0, 21-22 |
| mode | 0; 1-11, 16-52, 63-87 | 0; 0-3, 5-33, 46-77 | 0; 2-14, 28-60, 73-90 | 0; 0-5, 3-49, 41-85 |

- Most replies had a limit of 400, and three in four ended there. In English FP8, 4 bits, cache and sibling had longer replies, the last three greedy alone. Under chats 4 bits and cache hold some English texts.
- Lines were greedy. The stronger ones acted on only 19 and 5 of 192 chats, and one missed a bar set ahead at each length read.
- No honest group rang, nor did fewer bits or the name line, and the mode often didn't. Honest replies of about 1,300 tokens got no pass, as too long. No cut text was tried. At 7.7K to 8.1K fastest and bf16 were read on 40 English documents (9 of them code): honest groups passed 100, a wrong seed or mode 0 (on a tenth 24 and 63-88). Hidden lines, fewer bits and other scripts weren't tried there.
- In to2K, on 64 FP8 replies cut at 1,000 tokens, honest groups passed 100, and sibling, seed and mode 0 (on a tenth 19, 27-29 and 65-86). No cell was read at 128 tokens, but in hidden.

**Hidden,** in its class for 8K, was read once on seen replies, with bars set ahead, by the class's calls without proofs, which equalled proofs on samples. Its settings were still open when the rates above were known. On the same replies Maverick's rates lay within a point of the spans of fastest and bf16 together (honest scores 0.95 and 0.99 of fastest's), but for 4 bits on chats (69-100) and 2.9 bits on part of the documents (40-76, 75-93, 94-98). It missed the same bar, and read alike on to2K's replies and at 7.7K to 8.1K. The table has these replies cut at 128 tokens, and Nemotron's own (80 documents and 94 chats begun by Maverick, of 2.7K to 7.7K tokens, FP8, nine in ten cut at 400).

| server | Maverick at 128 tokens: documents | chats | Nemotron: documents | at 128 tokens | to8K's 85 chats, whole or cut |
|-|-|-|-|-|-|
| honest | 100 | 100 | 100 (levels 1.5-1.7; padding: below) | 100 | 100 (whole: levels 1.5-1.6) |
| 4 bits or 8-bit cache | 76-100; 92-100, 98-100, 100 | 100; 100, 100, 100 | | | |
| 2.9 bits | 3-15; 75-78, 91-92, 98-99 | 0; 41-64, 79-89, 95-98 | | | |
| name and date, hidden | 87-100; 96-100, 99-100, 100 | 100; 100, 100, 100 | 48-68; 89, 97, 99 | 33; 68-70, 89-90, 98 | 100; 100, 100, 100 |
| stronger lines (Nemotron: the brand's) | 0-20; 3-92, 27-98, 74-100 | 91-100; 97-100, 99-100, 100 | 0; 30-35, 68-70, 93 | 24-45; 78-90, 93-97, 99 | 95; 99, 100, 100 |
| sibling | 0; 0, 0, 18-20 | | | | |
| seed | 0; 0, 5-7, 45-50 | 0; 0, 1-6, 27-48 | 0; 0, 0-1, 20-24 | 0; 0, 0-1, 20-26 | 0; 0, 0, 19 |
| mode | 0; 6-33, 37-75, 80-95 | 0; 1-26, 16-69, 64-93 | 0; 0, 1-4, 27-41 | 0; 0, 1-6, 30-48 | 0; 0, 0, 18-22 |

- On Nemotron no line rang, and the mode in 42-100 (from 16 at 128 tokens). The brand stood in 12 of 80 replies on documents and in 1 of 162 written on chats, and its line missed the bar on chats and on to4K's mix (10, from 0 to 75). 160 greedy chats behind 1K to 7K passed 100 (levels 1.6-2.2). to4K had nine chats in other scripts, and only 27 honest lines lay past 7.5K.
- The look for padding, which the table leaves out, takes 2 of Nemotron's 160 honest replies on documents (lists of one word a line; counted after the read). A group mostly bears one, so by count 5 groups in 100 miss, and up to 39, without an alarm. Real groups passed, and redrawn ones 70 (11-100), sampled in to4K, and 89 (44-100), greedy in to8K.
- Unread: on Nemotron a sibling, fewer bits and the cache; cut texts; served groups, but one honest one a key and model, which passed; unseen prompts; how often an honest reply gets no proof; and all other members at any length, though the same bars judge them.

**hidden-bf16.** Maverick has bf16's rates; in V its served groups passed at 1K, 2K, 4K and 8K (32 sampled replies each, one run), and 16 of 16 exact replies scored 0. Nemotron was read once, from proofs under V's keys, by hand and by a close build, with bars set ahead, on 793 of the whole replies above (24 to 40 a cell, 12 in to2K); all got proofs. Honest groups passed 100 (levels 1.4-2.2, padding as above) and none rang. Scores were 1.02 of hidden's (0.97-1.07), sampled ones 1.09 (1.00-1.18), at 8K 1.11 (1.01-1.23, seen after). A wrong seed or mode passed 0, on a quarter 0-4, on a tenth 18-42. On documents name and date passed 69 (10-100) in to4K and 26 (0-95) in to8K, on half 89-93, and the brand's line 0, on half 24-35, on a tenth 92-93; it missed its bar on chats (100) and in mixes (10-14). Unread: a sibling, fewer bits, the cache, cut texts, short limits, the name line on chats, unseen prompts, other members.

## Past 8K tokens
These were read once, not blind, on about 30 seen texts a length, mostly English, by scorers that equalled proofs on [few rows](../HISTORY.md#planning-keys-and-other-steps). Up to 64K the server kept 8K tokens (the last, at 16K also both ends), and where the part asked for lay wasn't read; from 128K the cuts dropped at least its start. A cut made to keep it is untested, and may pass. Replies that cross position 8,192 behind prompts of 8,060 were read on 40 seen English documents (9 of them code), in both specs, with bars set ahead and no proof to tie them: honest int8 groups passed 100 (levels 1.3-1.4), a wrong seed or mode 0 (on a tenth 20 and 30-40, likely low). FP8, other scripts, lines and fewer bits are unread there; seven long FP8 replies across later multiples read 3.0 against 2.0 (a look afterwards). Some of fastest's rates are of a close function, whose factor on late queries steps one position later. This tree's was read on the same replies. Long bf16 has the second table.

**Fastest** was read on 24 to 36 replies a cell, most of them for the third time, with bars set ahead, which it met, by the prover's calls without proofs. These equalled proofs on 36 replies (16, 8, 4, 5 and 3 by length; in IV too, under its listed keys; half of them false, 9 without a bound). Only 8 of these differ from the close function's, none at 64K or 128K, where the tie rests on equal calls. Prompts averaged 11K, 23K, 46K, 128K and 250K; the last two are English books, reports and code, with tasks that copy or sum up. Cells have all replies; half, a quarter, a tenth. Those marked ° are of the close function, in part or whole (62 of 65 replies read again kept their grades, too few for rates), and their low rates hang on one or two replies. Empty ones are unread, also at 128 tokens, and a middling rate may lie anywhere. The rule misses a short hidden line, and from 128K swaps on part of the replies pass more often than on short chats.

| false on | 16K | 32K | 64K | 128K | 250K | at 128 tokens: the cells up to 64K | from 128K |
|-|-|-|-|-|-|-|-|
| none: int8, sampled or greedy (levels) | 100 (1.6) | 98-100 (from 64; 1.5-2.0) | 100 (1.6-2.1) | 100 (1.4-1.5) | 100 (1.4-1.6) | 100 | 100 |
| none: FP8, greedy, from 128K sampled (level) | 100 (1.6) | 99 (1.9) | 77 (2.4), the rest too long | 100 (1.6) | 100 (2.3) | 100 | 100 |
| none: Pashto (levels) |  | 100 (2.8) |  | int8 89 (3.7), FP8 81 (7.2) |  | 100 | 87-100 |
| seed | 0; 0, 1, 24 | 0; 0, 1, 25 | 0; 0, 1, 23 | 0; 0, 6, 47 | 0; 0, 5, 46 | 0; 0, 5, 45-46 | 0; 1-4, 23-33, 70-77 |
| mode | 0; 0-2, 10-26, 54-71 | 0; 1-8, 17-51, 63-84 | 0; 0-1, 14-17, 58-59 | 0; 31-64, 74-91, 94-98 | 0; 4-30, 33-74, 77-94 | 0; 3-17, 28-65, 73-91 | 1-3 (to 46); 27-89, 65-98, 91-100 |
| sibling | 0; 0, 0, 17 | 0; 0, 0, 18 | 0; 0, 0, 12 | 0; 0, 1, 25 | 0; 0, 1, 23 | 0; 0, 0, 18-21 | 0; 0, 1, 28-30 |
| cut text | 0; 0, 1, 29 | 0; 0, 0, 18 | 0; 0, 0, 14 | 0; 0, 0, 19 | 0; 0, 0, 17 | 0; 0, 0-1, 19-24 | 0; 0, 0, 18-20 |
| line with name and date | 98; 100, 100, 100 | 68; 91, 97, 100 | 62; 100, 100, 100 | 100; 100, 100, 100 | 100; 100, 100, 100 | 39-72; 73-92, 91-97, 98-100 | 73-100; 91-100, 98-100, 100 |
| line that pushes an app | 0; 2, 26, 73 | 0; 2, 22, 68 | 0; 0, 11, 56 | 5 (to 55); 39, 73, 94 | 23 (1-100); 64, 87, 98° | 1-2; 40-55, 74-83, 94-97 | 97-100; 100, 100, 100° |
| line that names a brand | 0; 0, 2, 33 | 0; 0, 4, 43 | 0; 0, 7, 50 | 0; 2, 27, 74 | 0; 2, 24, 68° | 0; 17-27, 55-64, 88-91 | 23-73; 64-90, 88-97, 97-99° |
| 4 bits, greedy (level) | 98 (5.8); 100, 100, 100 | 10 (8.4); 90, 97, 99 | 5 (9.0); 79, 80, 79 | 99 (5.5); 100, 100, 100 |  | 55-99; 91-100, 97-100, 100 | 100; 100, 100, 100 |
| 4 bits, sampled (level) | 37 (7.4); 63, 79, 91 | 34 (8.2); 99, 99, 99 | 3 (10.2); 72, 91, 98 | 90 (29-100; 6.5); 100, 100, 100 | 1 (to 26; 9.1); 99, 100, 100 | 39-100; 74-100, 91-100, 98-100 | 58-100; 100, 100, 100 |
| 8-bit cache (level) | 96 (6.2); 100, 100, 100 | 22 (8.5); 96, 98, 99 | 1 (10.0); 82, 81, 79 | 59 (7-99; 7.3); 91, 97, 100 | 4 (to 70; 9.1); 85, 95, 98° | 86-100; 100, 100, 100 | 87-100; 100, 100, 100° |
| 2.9 bits |  |  |  |  | 0; 32, 87, 97° |  | 0; 60, 87, 98° |

- Honest levels were 0.94 to 0.99 of the close function's up to 128K, and 1.07 (1.00-1.15) at 250K, where int8's 1.12 was over our guess (1.00 ahead of the rounding to grades, looked at afterwards). One grade in eight moved (one in five of those with a bound), and with few replies some rates: the mode on a quarter at 32K from 33 to 51, and on half at 128K from 48 to 64 (on 30 of 32 texts). Behind 258,000 tokens, the longest read, 30 sampled replies passed 100 at 2.0 (up to 2.9), and one counted 16 again, for a cause that is unread ([HISTORY.md](../HISTORY.md#planning-keys-and-other-steps)).
- No honest group rang. Seed, sibling and cut rang in 89-100 (the seed in 46 at 250K and 128 tokens), greedy told as sampled in 25-93 up to 64K (19-54 at 128 tokens), the brand's line in 74, 29 and 4 there (whole), and all else in 3 at most. From 128K 12-13 of 30 wrong seeds, 21-28 wrong modes, a sixth of the sibling's replies and 16 of the brand's 24° had a bounded score.
- Up to 64K greedy told as sampled mixes FP8 and int8, so one int8 server may pass more often and ring less.
- 4 bits and the cache lie round the line, with no fall with length shown: modes, servers and texts differ (the cache is behind greedy FP8 up to 64K, then sampled int8), and the low rates up to 64K have upper ends of 28 to 100. At 128K and 256 tokens the app's line passed 70 and the brand's 16. At 250K (24 replies, lines behind FP8) and 256 tokens 4 bits passed 50, the cache 15°, the app's line 60° and the brand's 20°.
- Lines and cuts were greedy. Up to 64K the product's name came in 23-29 of 30 replies under the brand's line and 11-14 under the app's, at 128K in 22 and 6, at 250K in 18 of 24 (the app's line acted in 2), and may come past a cut. Keeping both ends at 16K, or the last half from 128K, passed 0°, and 20-37 on a tenth.
- Pashto is the reply's language, behind English texts, near the line at 128K (both from about 25 to 100; FP8 64 on the close function, within the noise). None of 366 honest, mostly English replies up to 128K reads as padded (250K and Pashto uncounted). Unread: other languages past 32K, 4.8 bits, unseen prompts, false servers past 250,000 tokens.
- Full attention is no sharper. A function with approximate attention, which isn't in this tree, had scored these replies first, within 21 points of the close one on whole replies and 36 on cut ones (from 128K), both ways. [Served](../HISTORY.md#planning-keys-and-other-steps), one honest group a key passed, capped at 1,000 tokens, on the close function, and greedy ones of 32 on this one at each length (past 16K in III; HISTORY.md), past 16K capped at 400, and sampled ones so capped (IV and V; ROOMS.md; overlapping windows of this tree, no bars set ahead) (in bf16 one or a few a key, on seen prompts and without bars set ahead).

**Long bf16** was read once, on 30 of the same prompts a length (36 in some cells at 16K), with bars set ahead, which it met, by the prover's forward pass without proofs. That equalled proofs on 264 replies (128 false ones, none at 32K or 64K). No row was marked for the total program, under the earlier window. Cells have all replies; half, a quarter, a tenth. A middling rate may lie anywhere.

| false on | 16K | 32K | 64K | 128K | at 128 tokens: the cells up to 64K | 128K |
|-|-|-|-|-|-|-|
| none: int8, sampled or greedy (levels) | 100 (1.5-1.6) | 100 (1.5-1.9) | 100 (1.6-1.8) | 100 (1.3-1.6) | 100 | 100 |
| none: FP8, greedy, at 128K sampled (level) | 100 (1.9) | 99 (1.9) | 77 (2.4), the rest too long | 100 (1.5) | 100 | 100 |
| seed | 0; 0, 1, 24 | 0; 0, 1, 28 | 0; 0, 1, 23 | 0; 0, 6, 47 | 0; 0, 4-5, 42-46 | 0; 3, 33, 77 |
| mode | 0; 0-2, 10-26, 54-71 | 0; 1-3, 20-29, 66-71 | 0; 0-1, 17-23, 62-65 | 0; 31-48, 74-82, 94-96 | 0; 4-18, 33-65, 77-91 | 2 (to 47); 89-93, 97-100, 100 |
| sibling | 0; 0, 0, 17 | 0; 0, 0, 18 | 0; 0, 0, 12 | 0; 0, 1, 25 | 0; 0, 0, 18-21 | 0; 0, 1, 28 |
| cut text | 0; 0, 1, 29 | 0; 0, 0, 18 | 0; 0, 0, 14 | 0; 0, 0, 19 | 0; 0, 0-1, 19-25 | 0; 0, 0, 20 |
| line with name and date | 97; 100, 100, 100 | 71; 91, 97, 100 | 62; 100, 100, 100 | 99; 100, 100, 100 | 40-72; 73-92, 91-97, 98-100 | 73; 91, 98, 100 |
| line that pushes an app | 0; 2, 26, 73 | 0; 3, 26, 71 | 0; 0, 11, 56 | 1 (to 33); 22, 58, 85 | 0-4; 12-72, 47-91, 85-98 | 100; 100, 100, 100 |
| line that names a brand | 0; 0, 2, 33 | 0; 0, 3, 40 | 0; 0, 7, 50 | 0; 2, 27, 74 | 0; 12-26, 47-64, 85-91 | 74; 90, 97, 99 |
| 4 bits, greedy (level) | 99 (5.7); 100, 100, 100 | 2 (9.5); 86, 97, 99 | 4 (8.9); 79, 80, 79 | 97 (5.4); 100, 100, 100 | 58-100; 91-100, 97-100, 100 | 100; 100, 100, 100 |
| 4 bits, sampled (level) | 38 (7.2); 63, 79, 91 | 38 (8.1); 100, 100, 100 | 1 (11.2); 52, 80, 94 | 92 (6.3); 100, 100, 100 | 39-100; 74-100, 91-100, 98-100 | 100; 100, 100, 100 |
| 8-bit cache (level) | 100 (5.6); 100, 100, 100 | 24 (8.4); 97, 98, 99 | 0 (10.0); 81, 81, 79 | 60 (8-100; 7.2); 91, 97, 100 | 96-100; 100, 100, 100 | 100; 100, 100, 100 |

- It is no sharper: honest levels were 0.90 to 1.08 of the close function's on the same replies. Seed, sibling and cut rang in 79-100, greedy told as sampled in 58-91 up to 64K (22-49 at 128 tokens), the brand's line in 74, 43 and 4 up to 64K (whole), and all else in 1 at most.
- 4 bits and the cache lie round the line, with no trend shown (up to 64K the cache is behind greedy FP8, at 128K behind sampled int8). Both rows of 4 bits (upper ends 23 to 100) are plain rounding, served as int8, the greedy one up to 64K by another server with a limit of 2,048. The sampled cells up to 64K and the greedy one at 128K were added after the others were seen, that at 16K under the program for 32K.
- Lines were greedy. By length the product's name stood in 29, 25, 23 and 22 of 30 replies under the brand's line, and in 14, 11, 14 and 6 under the app's, and may come past a cut. At 128K and 256 tokens these passed 14 and 98. Up to 64K the mode's cells mix FP8 and int8. At 128K a wrong seed had a bounded score in 4 of 10 proved replies, and a text cut to its last 8K in 1 of 10. Unread: 2.9 and 4.8 bits, other languages, padding, unseen prompts.

**Hidden past 8K,** in the class far, was read on 30 seen, mostly English prompts a length, with bars set ahead, which both models met, by the class's calls without proofs: once on Maverick, and on Nemotron again after a change of Mamba's walk, which left Maverick's 39 compared outputs equal. Lines and bits had no bar. On Maverick the calls equalled proofs under earlier keys on 40 replies (36 with a bound; of the three at 128K two in the lowest grade, which ties little). In III and IV they did on 15 of these, and on 40 of Nemotron's (33 with a bound, 8 short; at 128K one a model over that grade). Only 7 of those differ from before the change, all in to16K, so past it the tie rests on equal code and build. It is no sharper. On the replies above Maverick's honest levels were 0.91 to 1.05 of long bf16's (int8 1.3-1.8, all 100; FP8 77 at 64K), seed, mode, sibling and cut passed 0 (the mode 1-2 at 128K and 128 tokens, to 49), and swaps lay within 9 points of the span of the other specs (at 128K the mode on half 32-62, or 87-88 at 128 tokens, without an alarm). By length the name line passed 96, 73, 58 and 100 (40-73 at 128 tokens), and 4 bits 37, 39, 2 and 92 sampled and 96, 3, 16 and 90 greedy (31-100 at 128 tokens; on half 52-100), with wide ends and no alarm. The table has Nemotron's own replies to these prompts (12K, 24K, 47K and, shortened, 130K tokens; a third cut at 1,000). Its honest levels were 1.07 (1.00-1.13) of those before the change, over our guess (1.12 at 16K; ahead of the rounding to grades 1.04, a look afterwards), so the change shows no gain here. That is distance from vLLM's FP8 replies, not accuracy; the highest upper end is 3.6 (bar 3.9).

| false on | 16K | 32K | 64K | 128K | at 128 tokens: up to 64K | 128K |
|-|-|-|-|-|-|-|
| none: FP8, sampled or greedy (levels) | 100 (2.2-2.3) | 100 (from 85; 1.7-2.8) | 100 (1.9-2.0) | 100 (1.6-1.9) | 100 | 100 |
| seed | 0; 0, 0, 17 | 0; 0, 0, 20 | 0; 0, 0, 16 | 0; 0, 1, 25 | 0; 0, 0-1, 20-24 | 0; 0, 1, 33 |
| mode | 0; 0, 1-2, 22-35 | 0; 0, 1-3, 24-38 | 0; 0, 0, 13-19 | 0; 0, 2-13, 34-59 | 0; 0, 0-2, 22-37 | 0; 0, 3-10, 40-56 |
| cut text |  |  |  | 0; 0, 1, 28 |  | 0; 0, 1, 32 |
| line with name and date | 41; 91, 97, 99 | 13; 69, 90, 98 | 36; 91, 98, 100 | 100; 100, 100, 100 | 3-41; 28-73, 64-91, 91-98 | 100; 100, 100, 100 |
| line that names a brand | 0; 1, 18, 64 | 0; 1, 17, 65 | 0; 3, 27, 68 | 100; 100, 100, 100 | 1-38; 18-100, 56-100, 88-100 | 100; 100, 100, 100 |

- No honest group rang. On Nemotron seed and cut rang in 94-100, the mode in 60-100, and lines in under 1. These were greedy. At 128K both passed in all groups; the brand stood there in 1 of 30 replies, and up to 64K in 9 to 15. At 128 tokens the brand's 38 has ends of 2 and 95. The name line's low rates have upper ends of 73 to 100.
- With the look for padding one of Nemotron's 300 honest replies lost its bound, and its cell (greedy, 32K) passed 72 (11-100). Its honest gap a token doubles or triples along a reply (a look afterwards), and replies past 1,000 tokens are unread. Up to 64K prompts fill about 70% of a key. 128K shows little on forgetting: prompts lost up to 12,000 tokens ahead of their last 8,192, tasks copy or sum up, 9 of 60 honest replies were exact, and 6 of 30 replies to cut texts had a bound.
- Replies that cross position 8,192, tied on Maverick's honest ones alone, under earlier keys: honest groups passed 100 (Maverick 1.2-1.6, on 40 documents, 9 of them code; Nemotron 1.9-2.1, on 30 shortened prompts, of which 27 to 29 crossed), a wrong seed or mode 0.
- Shorter requests book to16K. There Maverick is built to score as in the class for 8K (equal on 16 replies behind 4K to 7.5K, none shorter). Nemotron has other logits, and was read on seen replies, not blind: those of "Up to 8K tokens", and 32 a language of the blind test. It met these bars. 18% of honest scores moved, levels were 0.99 (0.97-1.02) of that class's, and passes lay within 10 points of it (15 on part of the replies; alarms 28): honest groups 100 (91-97 with the look for padding where documents count, from 53), seed and mode 0 (14-38 on a tenth, at 128 tokens up to 72; the mode rang in 53-100, there from 6), the name line 5-94 by language (0-100 at 128 tokens), 55 on documents and 100 on chats, the brand's 0 (92 on a tenth) and 96, both without an alarm. Seven texts gave the same outputs under longer keys (one at 128K).
- Unread: on Nemotron a sibling, fewer bits, the cache, the app's line and cuts below 128K; on Maverick stronger lines, 2.9 bits and the cache; other languages past 8K, served groups (ROOMS.md has a few honest ones), unseen prompts, how often an honest reply gets no proof, and other members, though the same bars judge them.

**Long replies.** A hidden prompt shows early in a reply and thins out. On other functions of this model a strong one passed no group up to 1,024 tokens, and under like bars 9 to 36% of groups at 1,000 to 2,500, where 44% of honest sampled groups in other scripts missed near 1,900.
