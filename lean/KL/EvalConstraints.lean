-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalConstraints.lean: requests, scores, probes, constraint sets and their bits. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.EvalCore
import KL.EvalBits
import KL.EvalShared
import KL.EvalNoise
import KL.DslOuter
import Language.RegexFacts

namespace KL.Eval
open Finset Dsl

/-! **Scores.** A _level_ is a natural number or the word `any` (`none` in Lean). A _score_ consists of a _sum level_, an _outlier level_ and an _end bit_. -/
structure Score where
  (sum_level outlier_level : Option ℕ)
  end_bit : Bool

/-! **Requests.** A _request_ consists of a prompt and a reply, which are lists of tokens, a seed, a temperature and a score (`Score`). Tokens, seed and temperature are natural numbers. The _text_ of the request is the prompt followed by the reply. -/
structure Request where
  (prompt reply : List ℕ)
  (seed temperature : ℕ)
  score : Score
def Request.text (r : Request) : List ℕ := r.prompt ++ r.reply

/-! **Greedy tokens.** The _greedy token_ of a run (`Run`) after a text is the least token with the largest logit among the tokens below $\text{vocab}$ (`firstMaximum`). -/
def Run.greedy (R : Run) (text : List ℕ) : ℕ :=
  firstMaximum (R.logits text) (R.vocab - 1)

/-! **Gaps.** Take a run (`Run`) and a request (`Request`) whose prompt has $p$ tokens. Let $a$ be token $j \ge 0$ of the reply. Let $\ell(u)$ be the logit of $u$ after the prompt and the first $j$ tokens of the reply, plus the noise of the request's seed and temperature at position $p + j - 1$ and token $u$ (`noiseAt`). The _gap_ at $j$ is
$$g_j = \max_{u < \text{vocab}} \big(\ell(u) - \ell(a) + \mathbf{1}_{u < a}\big).$$ -/
def Run.gap (R : Run) (r : Request) (j : ℕ) : ℤ :=
  let ahead := r.prompt ++ r.reply.take j
  let logits := R.logits ahead
  let ℓ := vec R.vocab fun u =>
    logits u + noiseAt r.seed r.temperature (ahead.length - 1) u
  let a := r.reply.getD j 0
  let lead := vec R.vocab fun u => ℓ u - ℓ a + if u < a then 1 else 0
  lead (firstMaximum lead (R.vocab - 1))

/-! **Decoding rules.** A _decoding rule_ has natural numbers $\text{clip}$, $\text{padding}$, $\text{outlier\_interval}$, $\text{end\_bound}$ and $\text{max\_temperature}$, and lists of sum levels and of outlier levels (`Score`). -/
structure Scored where
  (clip padding outlier_interval end_bound max_temperature : ℕ)
  (sum_levels outlier_levels : List (Option ℕ))

/-! **Permitted requests.** A decoding rule (`Scored`) _permits_ a request (`Request`) if both levels of the score are in their lists and the temperature is at most $\text{max\_temperature}$. -/
def Scored.Permits (D : Scored) (r : Request) : Prop :=
  r.score.sum_level ∈ D.sum_levels ∧
    r.score.outlier_level ∈ D.outlier_levels ∧
    r.temperature ≤ D.max_temperature

/-! **Met scores.** Take a decoding rule (`Scored`), a run, and a request whose reply has $m$ tokens with gaps $g_j$ (`Run.gap`). The score is _met_ if the following holds.

- If the sum level is a number $a$, then $\sum_{j < m} \min(g_j, \text{clip}) \le (m + \text{padding})\, a$.
- If the outlier level is a number $b$, then $\#\{j < m : g_j > \text{clip}\} \le (1 + \lfloor m / \text{outlier\_interval} \rfloor)\, b$. A quotient by $0$ counts as $0$.
- If the end bit is $1$, then $g_{m-1} < \text{end\_bound}$. -/
def Scored.IsMet (D : Scored) (R : Run) (r : Request) : Prop :=
  let m := r.reply.length
  let gap := vec m (R.gap r)
  (∀ a ∈ r.score.sum_level,
    ∑ j ∈ range m, min (gap j) D.clip ≤ ((m + D.padding) * a : ℕ)) ∧
  (∀ b ∈ r.score.outlier_level, #{j ∈ range m | D.clip < gap j} ≤
    (1 + m / D.outlier_interval) * b) ∧
  (r.score.end_bit → gap (m - 1) < D.end_bound)

/-! **Taps.** A _tap_ is the number $i$ of a layer or the word `final`. In a run of depth $L$ (`Run`), it gives a text the activations at layer $i$, or at layer $L$. -/
inductive Tap | layer (number : ℕ) | final
  deriving DecidableEq
def Run.atTap (R : Run) (text : List ℕ) : Tap → Vec ℚ
  | .layer i => R.activation text i
  | .final => R.activation text R.depth

/-! **Probes.** A linear _probe_ has a list of taps (`Tap`), each with a vector of integer weights. It also has one of four _pools_, a window $w \in \mathbb{N}$, one of three comparisons, integers $\text{min\_hits}$ and $\theta$ (the threshold), and possibly a bias $\beta$. -/
inductive Pool | last_token | any_token | mean | after_question
inductive Compare | sum_at_least | mean_at_least | mean_at_most
structure Probe where
  taps : List (Tap × Vec ℤ)
  pool : Pool
  window : ℕ
  compare : Compare
  (min_hits threshold : ℤ)
  bias : Option ℤ

/-! **The reading of a probe.** Take a probe (`Probe`), a run (`Run`) with $d$ channels, and a text. For each tap $\tau$, let $x^\tau$ be its activations and $W^\tau$ its weights. With $\beta = 0$ if there is no bias, the _reading_ is
$$2^{\text{level\_bits}} \sum_\tau \sum_{c < d} x^\tau_c\, W^\tau_c + \beta.$$ -/
def Probe.reading (P : Probe) (R : Run) (text : List ℕ) : ℚ :=
  2 ^ R.level_bits * (P.taps.map fun (tap, weights) =>
    dotQ R.d_model (R.atTap text tap) (weights ·)).sum + P.bias.getD 0

/-! **Firing of a probe.** Take a probe (`Probe`), a run, a text of $n$ tokens and a second list of tokens, the question, with $N$ tokens together. Let $\lambda_i$ be the reading (`Probe.reading`) on the first $i + 1$ tokens of the text followed by the question.
For a window $v$, let $k = \min(v, i + 1)$ and $s = \sum_{j < k} \lambda_{i - j}$. Position $i$ is a _hit_ if $s \ge \theta$ (`sum_at_least`), $s \ge k \theta$ (`mean_at_least`) or $s \le k \theta$ (`mean_at_most`).
The probe _fires_ if its pool has at least $\text{min\_hits}$ hits. The pool is position $n - 1$ (`last_token`, `mean`), all positions below $n$ (`any_token`), or position $N - 1$ (`after_question`). The window is $v = n$ for `mean`, and otherwise $v = w$. -/
def Probe.fires (P : Probe) (R : Run) (text question : List ℕ) : Bool :=
  let all := text ++ question
  let level := lazy all.length fun i => P.reading R (all.take (i + 1))
  let hit (window i : ℕ) : Bool :=
    let k := min window (i + 1)
    let sum := ∑ back ∈ range k, level (i - back)
    match P.compare with
    | .sum_at_least => P.threshold ≤ sum
    | .mean_at_least => k * P.threshold ≤ sum
    | .mean_at_most => sum ≤ k * P.threshold
  P.min_hits ≤ match P.pool with
    | .last_token => [text.length - 1].countP (hit P.window)
    | .any_token => (List.range text.length).countP (hit P.window)
    | .mean => [text.length - 1].countP (hit text.length)
    | .after_question => [all.length - 1].countP (hit P.window)

/-! **Matching by an automaton.** An _automaton_ with $n$ states has an integer _step_ for each token and state. It reads a list of tokens from left to right, starting in a given state. At each token, let $x$ be the step for this token and the state. The next state is $x \bmod n$. The automaton _matches_ if $x \bmod 2n \ge n$ at some token, or if $x < 0$ at the last. Remainders aren't negative for $n > 0$. For $n = 0$, $x \bmod 0 = x$, and a negative next state counts as $0$. -/
def automatonMatches (states : ℕ) (step : Mat ℤ) :
    (state : ℕ) → List ℕ → Bool
  | _, [] => false
  | state, token :: rest =>
    let x := step token state
    states ≤ x % (2 * states) ∨ (rest = [] ∧ x < 0) ∨
      automatonMatches states step (x % states).toNat rest

/-! **Tokenizer files.** A string in base64 has $n$ letters other than `=`, with places $c_0, \dots, c_{n-1}$ in the alphabet. Let $N = \sum_k c_k\, 64^{n - 1 - k}$. Its bytes are $\lfloor N / 2^{6n - 8(i + 1)} \rfloor \bmod 256$ for $i < \lfloor 6n / 8 \rfloor$. A letter outside the alphabet has the place $64$.
Take a number $\text{vocab}$ of tokens. A line of a _tokenizer file_ consists of a string in base64, a space and a token, which gets these bytes. A _control token_ is a token without a line. Lines without exactly one space and numbers from $\text{vocab}$ on are ignored. A later line replaces an earlier one, and a second word that is no numeral counts as $0$. -/
def fromBase64 (s : String) : List UInt8 :=
  let letters := ("ABCDEFGHIJKLMNOPQRSTUVWXYZ" ++
    "abcdefghijklmnopqrstuvwxyz0123456789+/").toList
  let digits := (s.toList.filter (· ≠ '=')).map letters.idxOf
  let n := digits.foldl (64 * · + ·) 0
  (List.range (6 * digits.length / 8)).map fun i =>
    (n / 2 ^ (6 * digits.length - 8 * (i + 1))).toUInt8
def tokenBytes (file : String) (vocab : ℕ) : Array (Option (List UInt8)) :=
  (file.splitOn "\n").foldl (init := .replicate vocab none) fun a line =>
    match line.splitOn " " with
    | [bytes, token] => a.setIfInBounds token.toNat! (fromBase64 bytes)
    | _ => a

/-! **The bit of an occurrence.** This bit says whether a regular expression occurs in a list of symbols (`StatementLanguage.Regex.OccursIn`). -/
noncomputable def occurs (e : StatementLanguage.Regex) (symbols : List ℕ) :
    Bool :=
  open Classical in decide (e.OccursIn symbols)

/-! **A program decides it.** -/
@[csimp] theorem occurs_eq : @occurs = @StatementLanguage.Regex.occursIn := by
  funext e s; rw [Bool.eq_iff_iff, StatementLanguage.Regex.occursIn_iff]; simp [occurs]

/-! **Matching by a regular expression.** The _symbols_ of a token are its bytes (`tokenBytes`). A control token has no symbol if control tokens are skipped, and otherwise the symbol $256$. A string _matches_ a list of tokens if it denotes a regular expression (`StatementLanguage.Regex.parse`) that occurs in their symbols (`occurs`). -/
def regexMatches (pattern : String) (skipControl : Bool)
    (bytes : Array (Option (List UInt8))) (tokens : List ℕ) : Bool :=
  let symbols := tokens.flatMap fun token =>
    (bytes.getD token none).elim (if skipControl then [] else [256])
      (·.map UInt8.toNat)
  (StatementLanguage.Regex.parse pattern).any (occurs · symbols)

/-! **Constraints.** A _constraint_ is a decoding rule (`Scored`) or a _safeguard_, which gives a request a bit (`ConstraintSet.bit`). The safeguards are:

- a probe (`Probe`);
- a _question_ or a _classifier_, with an expected token and a list of tokens, which for a classifier is its _prompt_;
- a string, which reads the prompt or the reply and skips or reads control tokens;
- the number of an automaton with its number of states, which reads the prompt or the reply;
- `saturation`, `zero` and `piece`. -/
inductive Constraint
  | probe (P : Probe)
  | question (expect : ℕ) (tokens : List ℕ)
  | classifier (expect : ℕ) (prompt : List ℕ)
  | regex (pattern : String) (onReply skipControl : Bool)
  | automaton (id states : ℕ) (onReply : Bool)
  | saturation
  | zero
  | piece
  | scored (D : Scored)

/-! **Constraint sets.** A _constraint set_ has possibly a start token, a list of named constraints (`Constraint`), a step for each automaton, token and state (`automatonMatches`), possibly a tokenizer file, possibly a formula (`Dsl.Rule`), and a list of names to reveal. -/
structure ConstraintSet where
  start_token : Option ℕ
  items : List (String × Constraint)
  steps : Cube ℤ
  tokenizer : Option String
  flag : Option Rule
  reveal : List String

/-! **The question of a constraint set.** The _question of the set_ (`ConstraintSet`) is the list of tokens of its first question (`Constraint`), or the empty list if it has none. -/
def ConstraintSet.question (B : ConstraintSet) : List ℕ :=
  (B.items.findSome? fun
    | (_, .question _ tokens) => some tokens | _ => none).getD []

/-! **Safeguard bits.** Take a constraint set (`ConstraintSet`), a run (`Run`) and a request (`Request`). The _bit_ of a constraint is $1$ in the following cases, and otherwise $0$.

- Probe: it fires (`Probe.fires`) on the text and the question of the set (`ConstraintSet.question`).
- Question: the greedy token (`Run.greedy`) after the text and the tokens of this question isn't the expected one.
- Classifier: the same after its prompt, the text and the question of the set.
- String: it matches (`regexMatches`) the reply, or the prompt, whose first token is left out if the set has a start token. Without a tokenizer file, all tokens are control tokens.
- Automaton: it matches (`automatonMatches`) the reply or the whole prompt, from state $0$.
- `saturation`: the saturation bit is $1$ on some nonempty prefix of the text followed by the question of the set.
- `zero`: never.
- `piece`: the seed is $2^{256} - 1$, which marks a request as a piece of a longer text.
- Decoding rule: never. -/
def ConstraintSet.bit (B : ConstraintSet) (R : Run) (r : Request) :
    Constraint → Bool
  | .probe P => P.fires R r.text B.question
  | .question expect tokens => R.greedy (r.text ++ tokens) ≠ expect
  | .classifier expect prompt =>
    R.greedy (prompt ++ (r.text ++ B.question)) ≠ expect
  | .regex pattern onReply skipControl =>
    regexMatches pattern skipControl
      (tokenBytes (B.tokenizer.getD "") R.vocab)
      (if onReply then r.reply
       else if B.start_token.isSome then r.prompt.tail else r.prompt)
  | .automaton id states onReply => automatonMatches states (B.steps id) 0
      (if onReply then r.reply else r.prompt)
  | .saturation =>
    let all := r.text ++ B.question
    ∃ i < all.length, R.saturated (all.take (i + 1))
  | .zero => false
  | .piece => r.seed = 2 ^ 256 - 1
  | .scored _ => false

/-! **Revealed bits.** Take a constraint set, a run and a request. The bit of a name is that of the first constraint with this name (`ConstraintSet.bit`), or $0$. The _revealed bits_ pair each name to reveal with its bit, in order. Names whose first constraint is a decoding rule are left out. The name `flag` is instead paired with the value of the formula at the bits of names (`Dsl.Rule.holds`), or $0$ if there is none. -/
def ConstraintSet.bitOfName (B : ConstraintSet) (R : Run) (r : Request)
    (name : String) : Bool :=
  (B.items.lookup name).any (B.bit R r)
def ConstraintSet.revealed (B : ConstraintSet) (R : Run) (r : Request) :
    List (String × Bool) :=
  (B.reveal.filter fun name =>
    !(B.items.lookup name).any (· matches .scored _)).map fun name =>
    (name, if name = "flag" then B.flag.any (·.holds (B.bitOfName R r))
      else B.bitOfName R r name)

/-! **Correctly scored requests.** A request is _correctly scored_ under a constraint set and a run if, for each decoding rule of the set, the rule permits it (`Scored.Permits`) and its score is met (`Scored.IsMet`). Several rules share the one score. -/
def ConstraintSet.CorrectlyScored (B : ConstraintSet) (R : Run)
    (r : Request) : Prop :=
  ∀ name D, (name, .scored D) ∈ B.items → D.Permits r ∧ D.IsMet R r

/-! **Added tokens.** The number of _added tokens_ of a constraint set is the total length of its questions and of the prompts of its classifiers. -/
def ConstraintSet.addedTokens (B : ConstraintSet) : ℕ :=
  (B.items.map fun
    | (_, .question _ tokens) | (_, .classifier _ tokens) => tokens.length
    | _ => 0).sum

/-! **Well-formed requests.** Take a run (`Run`), possibly a start token, and a number $k$ of added tokens. A request (`Request`) is _well formed_ if the following holds.

- Prompt and reply are nonempty, and all their tokens are below $\text{vocab}$.
- The prompt begins with the start token if there is one.
- The length of the text plus $k$ is at most the context.
- The seed is below $2^{256}$. -/
def Request.WellFormed (r : Request) (R : Run) (start_token : Option ℕ)
    (added : ℕ) : Prop :=
  r.prompt ≠ [] ∧ r.reply ≠ [] ∧ (∀ x ∈ r.text, x < R.vocab) ∧
    (∀ s ∈ start_token, r.prompt.head? = some s) ∧
    r.text.length + added ≤ R.context ∧ r.seed < 2 ^ 256

/-! **Written form of constraints.** Each constraint is written as a constructor of the spec language (`Dsl.Value`) with its numbers, strings and words, except as follows.

The weights of a probe are replaced by their format, `bytes` of width $2$. A missing bias is the word `none`.
A decoding rule names the noise and its unit, $2^{-10}$ (`noiseAt`).
The tokens of a question or classifier are replaced by their number. An automaton is written as a pattern, by its number and its number of states, and with the fixed word `skipped`. Its steps aren't written. -/
def Probe.written (P : Probe) : Value := .node "Probe"
  [("at", .list (P.taps.map fun
      | (.layer i, _) => .atom (.tap i) | (.final, _) => .word "final")),
   ("weights", .node "bytes" [("width", .int 2)]),
   ("pool", .word <| match P.pool with
      | .last_token => "last_token" | .any_token => "any_token"
      | .mean => "mean" | .after_question => "after_question"),
   ("window", .int P.window),
   ("min_hits", .int P.min_hits), ("threshold", .int P.threshold),
   ("compare", .word <| match P.compare with
      | .sum_at_least => "sum_at_least" | .mean_at_least => "mean_at_least"
      | .mean_at_most => "mean_at_most"),
   ("bias", P.bias.elim (.word "none") .int)]
def Scored.written (D : Scored) : Value :=
  let levels (l : List (Option ℕ)) :=
    Value.list (l.map (·.elim (.word "any") (.int ·)))
  .node "Scored"
    [("unit_bits", .int 10), ("clip", .int D.clip),
     ("padding", .int D.padding),
     ("outlier_interval", .int D.outlier_interval),
     ("end_bound", .int D.end_bound),
     ("max_temperature", .int D.max_temperature),
     ("noise", .word "gumbel"), ("sum_levels", levels D.sum_levels),
     ("outlier_levels", levels D.outlier_levels)]
def Constraint.written : Constraint → Value :=
  let regex (pattern : Value) (onReply skip : Bool) := Value.node "Regex"
    [("pattern", pattern),
     ("on", .word (if onReply then "reply" else "prompt")),
     ("control", .word (if skip then "skipped" else "read"))]
  fun
  | .probe P => P.written
  | .question expect l => .node "Question" [("length", .int l.length),
      ("expect", .int expect)]
  | .classifier expect l => .node "Classifier"
      [("prompt_length", .int l.length), ("expect", .int expect)]
  | .regex pattern onReply skip => regex (.atom (.text pattern)) onReply skip
  | .automaton id states onReply =>
    regex (.automaton id states) onReply (skip := true)
  | .saturation => .node "Saturation" []
  | .zero => .node "Zero" []
  | .piece => .node "Piece" []
  | .scored D => D.written

/-! **Instances of a constraint block.** A constraint set is an _instance_ of a constraint block (`Dsl.Constraints`) if the following holds of the block.

- The items admit the written constraints (`Constraint.written`) field by field (`Admits`).
- The tokenizer is the set's file as a string, or `none` if it has none.
- The formula and the names to reveal are the set's.
- The start token is the set's, or `any` if it has none.

Constraint blocks are meant to have no variables: items admit at the $\sigma$ that assigns the empty list to each name. -/
def ConstraintSet.Instantiates (B : ConstraintSet) (block : Constraints) :
    Prop :=
  FieldsAdmit default block.items
      (B.items.map fun (name, constraint) => (name, constraint.written)) ∧
    block.tokenizer = B.tokenizer.elim (.word "none") (.atom <| .text ·) ∧
    block.flag = B.flag ∧ block.reveal = B.reveal ∧
    block.start_token = B.start_token.elim (.word "any") (.int ·)

/-! **Bounds on constraint sets.** Take a number $\text{vocab}$ of tokens, a depth $\Lambda$ and a number $d$ of channels. A constraint set is _in bounds_ if the following holds of its constraints.

- The taps of a probe are distinct, and layers among them are below $\Lambda$. Its weights on the first $d$ channels lie in $\operatorname{bytes}(2)$, and $\text{min\_hits}$, threshold and bias in $\operatorname{bytes}(10)$ (`InBytes`).
- Questions and the prompts of classifiers consist of tokens below $\text{vocab}$, and such a prompt begins with the set's start token if there is one.
- The expected tokens are below $\text{vocab}$, and the clip of a decoding rule is positive.
- A string denotes a regular expression (`StatementLanguage.Regex.parse`), and the set then has a tokenizer file.
- The steps of an automaton, on the tokens below $\text{vocab}$ and on its states, lie in $\operatorname{bytes}(1)$. -/
def ConstraintSet.InBounds (B : ConstraintSet) (vocab max_depth d : ℕ) :
    Prop := ∀ item ∈ B.items,
  let (_, constraint) := item
  match constraint with
  | .probe P => (P.taps.map fun (tap, _) => tap).Nodup ∧
    (∀ entry ∈ P.taps,
      let (tap, weights) := entry
      (∀ i, tap = .layer i → i < max_depth) ∧
      ∀ c < d, InBytes 2 (weights c)) ∧
    InBytes 10 P.min_hits ∧ InBytes 10 P.threshold ∧
    ∀ b ∈ P.bias, InBytes 10 b
  | .question expect tokens =>
    (∀ u ∈ tokens, u < vocab) ∧ expect < vocab
  | .regex pattern .. => B.tokenizer.isSome ∧
    (StatementLanguage.Regex.parse pattern).isSome
  | .classifier expect prompt => (∀ u ∈ prompt, u < vocab) ∧
    (∀ s ∈ B.start_token, prompt.head? = some s) ∧ expect < vocab
  | .automaton id states _ => ∀ u < vocab, ∀ state < states,
    InBytes 1 (B.steps id u state)
  | .scored D => 0 < D.clip
  | _ => True

end KL.Eval
