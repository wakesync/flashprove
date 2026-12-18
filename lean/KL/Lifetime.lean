-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Lifetime.lean: how many turns the statements on renewals cover. -/
import KL.CardsThinHide
set_option autoImplicit false
open scoped ENNReal
/-- **The number of turns** (batches, renewals and refused asks) that a statement with renewals covers. It holds for each such number; the errors of hiding grow with it. -/
class Lifetime where
  turns : ℕ
  least : 2 ^ 22 ≤ turns
  most : turns ≤ 2 ^ 30
namespace Lifetime
@[instance_reducible] def shortest : Lifetime := ⟨2 ^ 22, le_rfl, by norm_num⟩
variable [Lifetime]
noncomputable def square : ℝ≥0∞ := turns ^ 2
/-- **The error of hiding** for one setup or one set of rooms with renewals, by the bound on the hash queries for a batch. -/
noncomputable def error (hashes : ℕ) : ℝ≥0∞ := hashes * (turns + 2 ^ 18) ^ 2 / 2 ^ 228
theorem le {a : ℕ} (h : a ≤ 2 ^ 22 := by norm_num) : a ≤ turns := h.trans least
theorem real : let t : ℝ := turns; 2 ^ 22 ≤ t ∧ t ≤ 2 ^ 30 ∧ 2 ^ 22 * t ≤ t * t ∧ t * t ≤ 2 ^ 30 * t := by
  have a : (2 ^ 22 : ℝ) ≤ turns := by exact_mod_cast least
  have b : (turns : ℝ) ≤ 2 ^ 30 := by exact_mod_cast most
  exact ⟨a, b, by gcongr, by gcongr⟩
end Lifetime
/-- Closes a bound between sums of the second degree in the turns. -/
macro "over_turns" : tactic => `(tactic| set_option exponentiation.threshold 600 in (
  try unfold Lifetime.square
  try unfold Lifetime.error
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_zero, ENNReal.toReal_natCast]
  try simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  linarith [Lifetime.real.1, Lifetime.real.2.1, Lifetime.real.2.2.1, Lifetime.real.2.2.2]))
namespace Lifetime
open KL KL.Klv
variable [Lifetime]
omit [Lifetime] in
theorem tiers (S) : tier S = 2 ^ 48 ∨ tier S = 2 ^ 51 := by unfold tier; split <;> simp
theorem links_le {links batches queries most : ℕ} (few : links ≤ 2 ^ 15) (b : batches ≤ turns := by exact le_rfl) (q : queries ≤ 2 ^ 64 + 2 ^ 32 := by omega) (m : most = 2 ^ 48 ∨ most = 2 ^ 51 := by first | exact Lifetime.tiers _ | exact .inr rfl) :
    linkBound links batches queries most + 1 / 2 ^ 250 ≤ error most := by
  obtain rfl | rfl := m <;> (simp only [linkBound]; grw [few, b, q]; over_turns)
theorem price_le {a b : ℕ} (u : a ≤ 2 ^ 74 + 2 ^ 70) (v : b ≤ 7 * 2 ^ 53) : KeyPlan.price (a + turns * b) turns ≤ square / 2 ^ 195 := by
  simp only [KeyPlan.price, VerifiableInference.sharedError]; grw [u, v]; over_turns
theorem keys {start effort : ℕ} (first : start ≤ 2 ^ 48) (each : effort ≤ 4 * 2 ^ 51 + 2 ^ 48) : KeyPlan.price (2 ^ 64 + start + turns * effort) turns ≤ square / 2 ^ 195 := price_le (by omega) (by omega)
end Lifetime
