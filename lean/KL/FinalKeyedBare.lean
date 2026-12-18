-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedBare.lean: statement 18 for the verifier under a key. After KL/FinalKeyedMany, proofs copied. -/
import KL.FinalKeyed
import KL.PathsBare
noncomputable section
namespace KL.Final.Keyed.Proof
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open scoped ENNReal NNRat Classical
variable {J : Type} {f : J → Setup} {round total : ℚ≥0}
theorem idly {S : Guarded p128} (k : S.toPair.Counted round total) : S.Idly (max round (1 / 2 ^ 128)) total := by
  obtain ⟨x, y, ⟨⟨-, a, b⟩, c⟩, d, le⟩ := k
  refine ⟨⟨fun g l s e m => (a g l s e m).trans (le_max_left ..), fun s e m => (b s e m).trans (le_max_left ..)⟩, fun u u' v v' w => le_trans ?_ ((add_le_add (c u v w) (d u' v')).trans le)⟩
  exact le_of_le_of_eq (le_add_left le_rfl : _ ≤ 4 * S.sample + _) (by ring)
def bareAt (round total : ℚ≥0) (s q n : ℕ) : ℝ≥0∞ := s * up (max round (1 / 2 ^ 128)) + n * up (total + 65 / 2 ^ 132) + setupError + 2 * collisionError (q + n * 2 ^ 49)
theorem counted_le {A W S : Type} {B : BitCheck A} {variants} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right counted ε ε'} (k : VerdictsSoundAdaptiveCounting B variants e e' right counted ε)
    (le : ∀ s q n, ε s q n ≤ ε' s q n) : VerdictsSoundAdaptiveCounting B variants e e' right counted ε' := fun a b c d n x g h i j l m => (k a b c d n x g h i j l m).trans (le ..)
theorem plainly_ruled {W S : Type} {A : BitCheck} {variants} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right counted ε} (s : VerdictsSoundAdaptiveCounting A variants e e' right counted ε) :
    VerdictsSoundAdaptiveCounting (A.underRule endRule) variants e e' right counted fun k q n => ε k q n + 1 / 2 ^ 250 := by
  have same (x) (y : x = A.check) (h : VerdictsSoundAdaptiveCounting (BitCheck.underRule endRule { A with check := x }) variants e e' right counted fun k q n => ε k q n + 1 / 2 ^ 250) :
      VerdictsSoundAdaptiveCounting (A.underRule endRule) variants e e' right counted fun k q n => ε k q n + 1 / 2 ^ 250 := by subst y; exact h
  exact same _ (Final.Proof.trying_check _) (counted_ruled endRule_rare s)
end KL.Final.Keyed.Proof
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
/-- The error of 18, with the samples and the seal at each check, and the collision term once more. -/
def keyedUnworked (round total : ℚ≥0) (steps queries checks : ℕ) : ℝ≥0∞ :=
  Cards.Thin.unworked (max round (1 / 2 ^ 128)) (total + 65 / 2 ^ 132) steps queries checks + collisionError (queries + checks * 2 ^ 49)
namespace Keyed.Proof
theorem kept {α : Type} (x : Option α) : x.filter (fun _ => true) = x := by cases x <;> rfl
theorem bareAt_le {round total s q n} : bareAt round total s q n + 1 / 2 ^ 250 ≤ keyedUnworked round total s q n := by
  have := setup_le_string
  rw [bareAt, keyedUnworked, Cards.Thin.unworked, two_mul, ← add_assoc, add_right_comm _ _ (1 / 2 ^ 250)]
  gcongr
end Keyed.Proof
end KL.Final
