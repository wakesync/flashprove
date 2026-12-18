-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalTop
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL KL.Eval

/-! **Sampled tokens.** Take a model behavior (`KL.Eval.Run`), a seed, a temperature and a token sequence of length $n$. For each token $u < \text{vocab}$, add its logit after the token sequence to the noise at position $n - 1$ and $u$ (`KL.Eval.noiseAt`). The _sampled token_ is the least $u$ at which this sum is largest (`KL.Eval.firstMaximum`). -/
def sampledToken (R : Run) (seed temperature : ℕ) (text : List ℕ) : ℕ :=
  let noisy (u : ℕ) :=
    R.logits text u + noiseAt seed temperature (text.length - 1) u
  firstMaximum noisy (R.vocab - 1)

/-! **Standard decoding rules.** A _standard decoding rule_ is a decoding rule (`KL.Eval.Scored`) whose clip, padding, outlier interval and end bound are $2816$, $128$, $1024$ and $512$, whose sum levels are among $0, 4, 8, 16, 32, 64$ and `any`, and whose outlier levels are among $0$, $1$ and `any`. -/
def IsStandard (D : Scored) : Prop :=
  (D.clip = 2816 ∧ D.padding = 128 ∧ D.outlier_interval = 1024 ∧
    D.end_bound = 512) ∧
  D.sum_levels ⊆ none :: [0, 4, 8, 16, 32, 64].map some ∧
  D.outlier_levels ⊆ [none, some 0, some 1]

/-! **Score parameters.** Take a score (`KL.Eval.Score`) with sum level $a$, outlier level $b$ and end bit $\beta$. For an output of $m$ tokens, its _score parameters_ are
$$G = \min(2816\, m,\, (m + 128)\, a), \qquad K = \min\big(m,\, (1 + \lfloor m / 1024 \rfloor)\, b\big)$$
and $\beta$. The sum level `any` gives $G = 2816\, m$, and the outlier level `any` gives $K = m$. -/
def numbersOfScore (s : Score) (m : ℕ) : ℕ × ℕ × ℕ :=
  let sum (a : ℕ) := min (2816 * m) ((m + 128) * a)
  let outliers (b : ℕ) := min m ((1 + m / 1024) * b)
  (s.sum_level.elim (2816 * m) sum, s.outlier_level.elim m outliers,
    s.end_bit.toNat)

/-! **The client's score threshold.** Let a request (`KL.Eval.Request`) have an output of $m$ tokens, and let $G$ be its first score parameter (`numbersOfScore`). The request _passes the score threshold_ if $G \le 64 (m + 128)$, and also $G \le 96 m$ if $m < 64$. -/
def PassesThreshold (r : Eval.Request) : Prop :=
  let m := r.reply.length
  let (G, _) := numbersOfScore r.score m
  G ≤ 64 * (m + 128) ∧ (m < 64 → G ≤ 96 * m)

/-! **Low-gap outputs.** Take a model behavior (`KL.Eval.Run`), a number $N(t, u)$ for each position $t$ and token $u$, a prompt and a score level $a$ that is a number. Let logit gaps $g_j$ (`KL.Eval.Run.gap`) be computed with the noise of these numbers (`KL.Eval.noiseOfNumber`) in place of the noise of a seed. An output of $m$ tokens below $\text{vocab}$ is _low-gap at score level $a$_ if $\sum_{j < m} \min(g_j, 2816) \le (m + 128)\, a$. -/
def closeReplies (R : Run) (N : ℕ → ℕ → ℕ) (prompt : List ℕ) (m a : ℕ) :
    Set (List ℕ) :=
  let logit (text : List ℕ) (u : ℕ) :=
    R.logits text u + noiseOfNumber (N (text.length - 1) u)
  let noisy : Run := { R with logits text := vec R.vocab (logit text) }
  {reply | reply.length = m ∧ (∀ u ∈ reply, u < R.vocab) ∧
    -- at the temperature 0, a gap adds no noise of its own
    let r : Eval.Request := ⟨prompt, reply, 0, 0, none, none, false⟩
    ∑ j ∈ Finset.range m, min (noisy.gap r j) 2816 ≤ (m + 128) * a}

/-! **The bound on low-gap outputs.** The _bound on low-gap outputs_ is $B(m, a) = 2^{\lfloor c m / 1000 \rfloor + d}$, where $(c, d)$ is $(214, 14)$, $(286, 19)$, $(393, 26)$, $(557, 40)$, $(844, 72)$ for $a = 4, 8, 16, 32, 64$, and $(0, 0)$ otherwise. -/
def replyBound (m a : ℕ) : ℕ :=
  let (c, d) := ([(4, 214, 14), (8, 286, 19), (16, 393, 26), (32, 557, 40),
    (64, 844, 72)].lookup a).getD (0, 0)
  2 ^ (c * m / 1000 + d)

/-! **The worst-case fraction of permissive seeds.** Take a set $\Lambda$ of model behaviors (`KL.Eval.Run`) and numbers $L$ and $s$, and let each seed below $2^{256}$ give numbers $N(t, u)$.

A seed is _permissive_ for a model behavior and a prompt if the following holds for some $a \in \{4, 8, 16, 32, 64\}$ and some $m$. The prompt has at most $L - m$ tokens, and at least $2^s B(m, a)$ outputs of $m$ tokens are low-gap at score level $a$ under the seed's numbers (`closeReplies`, `replyBound`).

The _worst-case fraction of permissive seeds_ is the supremum of the fraction of permissive seeds, over all model behaviors in $\Lambda$ and all nonempty prompts of tokens below $\text{vocab}$. -/
def permissiveShare (Λ : Set Run) (L s : ℕ) (N : (seed t u : ℕ) → ℕ) :
    ℝ≥0∞ :=
  ⨆ (R ∈ Λ) (prompt : List ℕ)
    (_ : prompt ≠ [] ∧ ∀ u ∈ prompt, u < R.vocab),
    ({seed : Fin (2 ^ 256) | ∃ a ∈ [4, 8, 16, 32, 64], ∃ m,
      prompt.length + m ≤ L ∧ 2 ^ s * replyBound m a ≤
        (closeReplies R (N seed) prompt m a).ncard}.ncard : ℝ≥0∞) / 2 ^ 256

/-! **Noise tables.** A _noise table_ for $L$ positions and $n$ tokens gives a number $N(t, u) < 2^{32}$ for each position $t < L$ and token $u < n$. -/
abbrev TableOfNoise (L n : ℕ) := Fin L → Fin n → Fin (2 ^ 32)

/-! **The numbers of a noise table.** Outside these ranges, $N(t, u) = 0$. -/
def TableOfNoise.numbers {L n : ℕ} (N : TableOfNoise L n) (t u : ℕ) : ℕ :=
  if h : t < L ∧ u < n then N ⟨t, h.left⟩ ⟨u, h.right⟩ else 0

end Statements
