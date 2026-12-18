-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.DecodingRules
import Proofs.Extra.DecodingRules
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL KL.Eval

/-! **At sum level 0, an output meets its score if and only if the model samples it.** Take a decoding rule (`KL.Eval.Scored`) with positive clip and end bound, a model behavior (`KL.Eval.Run`), and a request with sum level $0$ that is well formed for some start token and number of added tokens (`KL.Eval.Request.WellFormed`). Its score is met (`KL.Eval.Scored.IsMet`) if and only if each token of the output is the sampled token (`sampledToken`) after the prompt and the earlier tokens of the output. -/
theorem exactScoreGivesModelOutput (D : Scored) (clip : 0 < D.clip)
    (bound : 0 < D.end_bound) (R : Run) (r : Eval.Request) (start added)
    (wellFormed : r.WellFormed R start added)
    (exact : r.score.sum_level = some 0) :
    D.IsMet R r ↔ ∀ j < r.reply.length, r.reply[j]? = some
      (sampledToken R r.seed r.temperature (r.prompt ++ r.reply.take j)) := by
  with_reducible_and_instances exact @Proved.exactScoreGivesModelOutput D clip bound R r start added wellFormed exact

/-! **A met score within the threshold bounds the mean clipped logit gap by 3/16 nat.** Let a request with an output of $m$ tokens pass the score threshold (`PassesThreshold`), and let its score be met (`KL.Eval.Scored.IsMet`) under a model behavior and a standard decoding rule (`IsStandard`). Then its logit gaps $g_j$ (`KL.Eval.Run.gap`) satisfy $\sum_{j < m} \min(g_j, 2816) \le 192 m$. -/
theorem thresholdBoundsGaps (D : Scored) (standard : IsStandard D)
    (R : Run) (r : Eval.Request) (passes : PassesThreshold r)
    (meets : D.IsMet R r) :
    let m := r.reply.length
    ∑ j ∈ Finset.range m, min (R.gap r j) 2816 ≤ 192 * m := by
  with_reducible_and_instances exact @Proved.thresholdBoundsGaps D standard R r passes meets

/-! **Under zero logits and temperature zero, every score is met unless its sum level is 0.** Let all logits of a model behavior be $0$, and take a standard decoding rule (`IsStandard`). Then every request of temperature $0$ meets its score (`KL.Eval.Scored.IsMet`), unless the sum level is $0$. -/
theorem flatLogitsPassAll (D : Scored) (standard : IsStandard D) (R : Run)
    (flat : ∀ text u, R.logits text u = 0) (r : Eval.Request)
    (cold : r.temperature = 0) (inexact : r.score.sum_level ≠ some 0) :
    D.IsMet R r := by
  with_reducible_and_instances exact @Proved.flatLogitsPassAll D standard R flat r cold inexact

/-! **Among the permitted scores that are met, one is strictest.** Take a decoding rule, a model behavior and a request. Call a score _attainable_ if, in place of the request's score, it is permitted (`KL.Eval.Scored.Permits`) and met (`KL.Eval.Scored.IsMet`). Score levels are ordered as numbers, with `any` as the greatest.
If some score is attainable, then there is an attainable score whose sum level and outlier level are at most those of every attainable score, and whose end bit is at least theirs. -/
theorem strictestScoreExists (D : Scored) (R : Run) (r : Eval.Request) :
    let Available (score : Score) :=
      D.Permits { r with score } ∧ D.IsMet R { r with score }
    let AtMost (a b : Option ℕ) := ∀ y ∈ b, ∃ x ∈ a, x ≤ y
    (∃ s, Available s) → ∃ s, Available s ∧ ∀ s', Available s' →
      AtMost s.sum_level s'.sum_level ∧
      AtMost s.outlier_level s'.outlier_level ∧
      (s'.end_bit → s.end_bit) := by
  with_reducible_and_instances exact @Proved.strictestScoreExists D R r

/-! **A well-formed and permitted request is valid if its score sets no bound.** Take a parsed class definition, a model, a constraint set, and a request that is well formed for the model and the set (`KL.Eval.Request.WellFormed`). Let the sum level and the outlier level of its score be `any` and its end bit $0$, and let each decoding rule of the set permit it (`KL.Eval.Scored.Permits`). If the set has no decoding rule, let the temperature be $0$. Then the request is valid with some safeguard bits (`KL.Eval.IsValid`). -/
theorem unboundedScoreIsValid (spec : Dsl.Spec) (M : LanguageModel)
    (B : ConstraintSet) (r : Eval.Request)
    (wellFormed : r.WellFormed (eval spec M) B.start_token B.addedTokens)
    (unbounded : r.score = ⟨none, none, false⟩)
    (cold : (∀ name D, (name, .scored D) ∉ B.items) → r.temperature = 0)
    (permitted : ∀ name D, (name, .scored D) ∈ B.items → D.Permits r) :
    ∃ bits, IsValid spec M B r bits := by
  with_reducible_and_instances exact @Proved.unboundedScoreIsValid spec M B r wellFormed unbounded cold permitted

/-! **For nearly all assignments of noise numbers to seeds, few seeds are permissive.** Let $n \le 2^{18}$, $L \le 2^{21}$ and $s \le 128$, and let $\Lambda$ be a set of fewer than $2^{2^{256 - s}}$ model behaviors (`KL.Eval.Run`) with a vocabulary of $n$ tokens. Consider all ways to assign to each seed below $2^{256}$ a noise table for $L$ positions and $n$ tokens (`TableOfNoise`).
For at most a fraction $2^{-2^{127}}$ of these assignments, the worst-case fraction of permissive seeds for $\Lambda$, $L$, $s$ and the numbers in the noise tables (`permissiveShare`) exceeds $20 L / 2^s$. -/
theorem permissiveSeedsAreRare (n : ℕ) (tokens : n ≤ 2 ^ 18)
    (L : ℕ) (short : L ≤ 2 ^ 21) (s : ℕ) (small : s ≤ 128)
    (Λ : Finset Run) (few : Λ.card.size ≤ 2 ^ (256 - s))
    (vocab : ∀ R ∈ Λ, R.vocab = n) :
    let numbers (N : Fin (2 ^ 256) → TableOfNoise L n) (seed : ℕ) :=
      if h : seed < 2 ^ 256 then (N ⟨seed, h⟩).numbers else 0
    ∀ r ≤ 2 ^ 127, -- a variable, so that Lean doesn't evaluate the power
      2 ^ r * {N | 20 * L / 2 ^ s <
          permissiveShare Λ L s (numbers N)}.ncard ≤
        Nat.card (Fin (2 ^ 256) → TableOfNoise L n) := by
  with_reducible_and_instances exact @Proved.permissiveSeedsAreRare n tokens L short s small Λ few vocab

end Statements
