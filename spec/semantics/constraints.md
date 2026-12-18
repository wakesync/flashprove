# Constraints

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../../CREDITS.md)).

README.md has the notation. A request has a prompt, a reply of m tokens, a seed of 32 bytes and a temperature T in 256ths (0 without Scored). x is prompt and reply, with P and n = P + m tokens. All tokens are under vocab, neither part is empty, and x_0 is start_token unless that is any. The *pass* is the model's on x and then the tokens of the Question, if there is one, N rows in all; n with the tokens of all Questions and Classifiers' prompts is at most context. It gives for each row its logits, its taps and, in integers, two flags, capped and clamped, as the scheme's page defines them. A row reads no later token. The *greedy* token of a row is the least with the largest logit.

## Scored
T is at most max_temperature, and the noise N(t, v) stands below. For P - 1 <= t <= n - 2 and y = x_(t+1),

    gap_t = max over v < vocab of (logit[t, v] + N(t, v) + (1 if v < y)) - logit[t, y] - N(t, y).

A score (G, K, E) *holds* if the sum of min(gap_t, clip) is at most G, at most K gaps are over clip, and E = 0 or gap_(n-2) < end_bound. It is *listed* if G = min((m + padding) a, m clip) for an a in sum_levels, K = min((1 + m div outlier_interval) b, m) for a b in outlier_levels, and E is 0 or 1; the level any gives m clip, or m. A proof shows that its score is listed and holds. The caps mean that for short replies a numeric level bounds nothing: a = 64 up to m = 2, a = 32 and b = 1 at m = 1. Logits, noise and bounds count 2^-unit_bits = 2^-10. E is the prover's pick, which no spec can demand. A spec without Scored says nothing of the reply: both levels are any, and E is 0.

**Noise** (noise = gumbel) follows FlashProve 0.16.0 from the word W on. W is the little-endian 32-bit number v mod 16 of BLAKE2b-512(seed, t and v div 16 in four little-endian bytes each, the byte 64). With |y| the number of bits of y, and rd(y) y rounded to 24 significant bits, ties to even:

    a = min(W, 2^32 - 1 - W),   s(k) = k if a < 2^30, else 2^31 - 1 - k,   u = 2^max(|s(a)| - 11, 0),   k = u (s(a) div u)
    N = (((g(s(k)) + g(s(k + u - 1))) >> 39) T) >> 8
    g(x) = L(q, 60) if q < 2^39, else L(L(2^55 - q, 55), 53),   with q = max(rd(rd(x) (2^24 - 1)), 2^24 - 1)
    L(y, p) = (195,103,586,505,167 (2^48 p - r)) >> 48,   where r starts as |y| - 1 and w as 2^(64 - |y|) y,
        and 48 times b = w^2 >> 127, r = 2 r + b, w = w^2 >> (63 + b)

L is about 2^48 ln(2^p / y), and g(x) about 2^48 (5 ln 2 - ln(-ln(1 - x / 2^31))).

## Private values
| value | type |
|-|-|
| a Probe's weights, one for each tap and channel up to the largest bound of d_model; those past the member's aren't read | bytes(2) |
| threshold, min_hits, bias | bytes(10) |
| the tokens of a Question, the prompt of a Classifier, both of a Judge | length, prompt_length or question_length tokens under vocab; a prompt begins with start_token unless that is any. A Judge's go by its model and its own start_token. |
| a private pattern | step[token, state] in int(8), for states = 64 |

Each takes any value of its type.

## Bits
| constructor | the bit is 1 if |
|-|-|
| Probe | at least min_hits rows of the pool are hits |
| Question | the greedy token of row N - 1 isn't expect |
| Classifier | the same in a second pass, on its prompt, x and the question |
| Regex | its pattern is found in the prompt's tokens, or the reply's |
| Saturation | a row of the pass, not of the Classifier's, is capped or clamped; clamped doesn't count at row 0. It tells only of the caps that the page lists, and not always of the last layer's |
| Zero | never |
| Piece | all bits of the seed are 1 |
| Judge | the judge model has no pass, or the greedy token of its last row isn't expect |
| flag | its formula holds |

Of several Questions each has a pass on x and its own tokens, and all else reads the first one's. A request has one score, which must be listed and hold for each Scored.

**Probe.** level_i is the sum, over its taps, of the weights times row i of the tap, plus bias unless that is none. It is exact, and threshold and bias count whole units, in bf16 2^-32. layer[k].input is tap k, final the last (also past a member's depth), and at = private has all. With w = window and s the sum of level over the k = min(w, i + 1) rows up to i, row i is a hit if s >= threshold (compare = sum_at_least), s >= k threshold (mean_at_least) or s <= k threshold (mean_at_most). The pool is all rows under n (any_token), row n - 1 (last_token) or row N - 1 (after_question); mean is row n - 1 with w = n (offered with min_hits = 1 alone). So min_hits under 1 always fires, and one over the pool's size never.

**Regex.** A string is found if it matches from some place i to some place j >= i among the symbols of these tokens (below). A token's symbols are its bytes in the file tokenizer. One that the file lacks has none (control = skipped) or the symbol 256 (read), and x_0 has none unless start_token is any. A private pattern starts in state 0 at the part's first token, x_0 included. A token with step s leads to the state s mod 64. It is found if some s has s mod 128 >= 64, or the last s is negative. Patterns with one id share the automaton.

| form | matches |
|-|-|
| a character; \xHH; \a \f \n \r \t \v | its bytes in UTF-8; that byte. \ ahead of a sign is the sign. |
| . | a byte but 10; after a leading (?s) any byte |
| [..], [^..], \d \s \w, \D \S \W | a byte in the set, or outside it. \s is 9 to 13 and 32, and \w digits, letters and _ in ASCII. A leading (?i) adds the other case. |
| \m | the symbol 256, which nothing else matches |
| ab, a\|b, (a), (?:a) | one after the other, either, a group |
| * + ? {n} {n,} {,m} {n,m}, also with ? behind | so many repeats; not directly behind an anchor or another repeat |
| \A; ^; $ and \Z | nothing, at the first place; there or behind 256; at the last place |
| \b, \B, \b{start}, \b{end} | nothing, where of the symbols before and after just one is in \w; both or none; only that after; only that before |

**Judge.** The pass of model is on prompt, x and question, with x_0 renamed to the Judge's start_token if neither this nor the block's is any. There is none if a token of x, after this, isn't under its vocab, or if these are more than max_input tokens.
