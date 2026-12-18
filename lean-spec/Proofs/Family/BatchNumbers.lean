-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Hides
import Proofs.Extra.SharpHides

/-! The general error lies below the errors that were stated for one request and for batch provers. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Family.Batched
open Statements Proofs.Core.Hand Proofs.Front Proofs.Core.At Proofs.Core.Shared Proofs.Blind.Kernel

/-- The error of zero knowledge for providers. -/
def sharp (r n k : ℕ) : ℝ≥0∞ := generalZeroKnowledgeError (2 ^ 51) r k (n + k + 2 ^ 54) + k * (3 * n + (5 * 2 ^ 48 + 2 ^ 26) * k + 2 ^ 56) / 2 ^ 231

theorem handAt_sharp (r n m k : ℕ) : handAt (2 ^ 51) r n (m + 2 ^ 54) k + (1 : ℕ) / 2 ^ 250 ≤ sharp r (m + n) k := by
  rw [handAt, setAt, sharp, link_eq, Nat.cast_one, add_assoc (KL.Klv.linkBound _ _ _ _), add_right_comm]
  refine add_le_add (add_le_add (most_mono (by omega) le_rfl) le_rfl) ?_
  rw [Proofs.Core.Shared.opened, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  have a : (0 : ℝ) ≤ n := n.cast_nonneg
  have c : (0 : ℝ) ≤ m := m.cast_nonneg
  have d : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  linarith [mul_nonneg a d, mul_nonneg c d, mul_nonneg d d]

theorem below_general (r n k : ℕ) : sharp r n k ≤ general (2 ^ 51) r n k := by
  simp only [sharp, general]; gcongr; norm_num

theorem sharp_mono {r r' n n' k k'} (a : r ≤ r') (b : n ≤ n') (c : k ≤ k') : sharp r n k ≤ sharp r' n' k' := by
  simp only [sharp, generalZeroKnowledgeError]; gcongr

theorem below_single (n k : ℕ) (few : k ≤ 2 ^ 15) : sharp 0 n k ≤ zeroKnowledgeErrorAt n k + k * n / 2 ^ 230 := by
  simp only [sharp, generalZeroKnowledgeError, zeroKnowledgeErrorAt]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_one, ENNReal.toReal_natCast]
  have room : (0 : ℝ) ≤ 2 ^ 15 - k := sub_nonneg.2 (by exact_mod_cast few)
  have a : (0 : ℝ) ≤ n := n.cast_nonneg
  have b : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  linarith [mul_nonneg room a, mul_nonneg room b, mul_nonneg a b, mul_nonneg b b]

theorem below_copy : sharp 0 (2 ^ 64) (2 ^ 15) ≤ 1 / 2 ^ 146 := by
  simp only [sharp, generalZeroKnowledgeError]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num

theorem below_links (t : StepCount) : sharp (2 ^ 15) (2 ^ 64) t ≤ renewalError t + 5 * t ^ 2 / 2 ^ 183 := by
  obtain ⟨t, low, high⟩ := t
  simp only [sharp, generalZeroKnowledgeError, renewalError]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  have a : (0 : ℝ) ≤ t - 2 ^ 22 := sub_nonneg.2 (by exact_mod_cast low)
  have b : (0 : ℝ) ≤ 2 ^ 30 - t := sub_nonneg.2 (by exact_mod_cast high)
  push_cast
  nlinarith [mul_nonneg a b]

theorem at_low : sharp 18989 (2 ^ 64) (2 ^ 22) ≤ 1 / 2 ^ 132 ∧ sharp 18989 (2 ^ 64) (2 ^ 30) ≤ 1 / 2 ^ 116 := by
  constructor <;> simp only [sharp, generalZeroKnowledgeError] <;> rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] <;>
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast] <;> norm_num

end Proofs.Family.Batched
