-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.DecodingRules
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL KL.Eval

def Goal.exactScoreGivesModelOutput : Prop :=
  ∀ (D : Scored) (clip : 0 < D.clip)
    (bound : 0 < D.end_bound) (R : Run) (r : Eval.Request) (start added)
    (wellFormed : r.WellFormed R start added)
    (exact : r.score.sum_level = some 0),
    D.IsMet R r ↔ ∀ j < r.reply.length, r.reply[j]? = some
      (sampledToken R r.seed r.temperature (r.prompt ++ r.reply.take j))

def Goal.thresholdBoundsGaps : Prop :=
  ∀ (D : Scored) (standard : IsStandard D)
    (R : Run) (r : Eval.Request) (passes : PassesThreshold r)
    (meets : D.IsMet R r),
    let m := r.reply.length
    ∑ j ∈ Finset.range m, min (R.gap r j) 2816 ≤ 192 * m

def Goal.flatLogitsPassAll : Prop :=
  ∀ (D : Scored) (standard : IsStandard D) (R : Run)
    (flat : ∀ text u, R.logits text u = 0) (r : Eval.Request)
    (cold : r.temperature = 0) (inexact : r.score.sum_level ≠ some 0),
    D.IsMet R r

def Goal.strictestScoreExists : Prop :=
  ∀ (D : Scored) (R : Run) (r : Eval.Request),
    let Available (score : Score) :=
      D.Permits { r with score } ∧ D.IsMet R { r with score }
    let AtMost (a b : Option ℕ) := ∀ y ∈ b, ∃ x ∈ a, x ≤ y
    (∃ s, Available s) → ∃ s, Available s ∧ ∀ s', Available s' →
      AtMost s.sum_level s'.sum_level ∧
      AtMost s.outlier_level s'.outlier_level ∧
      (s'.end_bit → s.end_bit)

def Goal.unboundedScoreIsValid : Prop :=
  ∀ (spec : Dsl.Spec) (M : LanguageModel)
    (B : ConstraintSet) (r : Eval.Request)
    (wellFormed : r.WellFormed (eval spec M) B.start_token B.addedTokens)
    (unbounded : r.score = ⟨none, none, false⟩)
    (cold : (∀ name D, (name, .scored D) ∉ B.items) → r.temperature = 0)
    (permitted : ∀ name D, (name, .scored D) ∈ B.items → D.Permits r),
    ∃ bits, IsValid spec M B r bits

def Goal.revealedValuesAreFew : Prop :=
  ∀ (spec : Dsl.Spec) (D : Scored)
    (names : List String) (r : Eval.Request),
    {(score, bits) : Score × List (String × Bool) |
      bits.map (fun (name, _) => name) = names ∧
      ∃ M, ∃ B : ConstraintSet,
        (∃ name, (name, .scored D) ∈ B.items) ∧
        IsValid spec M B { r with score } bits}.encard ≤
      2 * D.sum_levels.length * D.outlier_levels.length *
        2 ^ names.length

def Goal.permissiveSeedsAreRare : Prop :=
  ∀ (n : ℕ) (tokens : n ≤ 2 ^ 18)
    (L : ℕ) (short : L ≤ 2 ^ 21) (s : ℕ) (small : s ≤ 128)
    (Λ : Finset Run) (few : Λ.card.size ≤ 2 ^ (256 - s))
    (vocab : ∀ R ∈ Λ, R.vocab = n),
    let numbers (N : Fin (2 ^ 256) → TableOfNoise L n) (seed : ℕ) :=
      if h : seed < 2 ^ 256 then (N ⟨seed, h⟩).numbers else 0
    ∀ r ≤ 2 ^ 127, -- a variable, so that Lean doesn't evaluate the power
      2 ^ r * {N | 20 * L / 2 ^ s <
          permissiveShare Λ L s (numbers N)}.ncard ≤
        Nat.card (Fin (2 ^ 256) → TableOfNoise L n)

end Statements
