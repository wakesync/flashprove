-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.ErrorFormula
import Proofs.Prover.Main
import Proofs.Prover.Sharp

/-! The services' zero knowledge for any numbers of batches and queries. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Prover
open Statements
open Proofs.Witnesses (src requestsOf)
open KL.Klv (linkBound)

theorem generalError_eq (b r k n) : generalZeroKnowledgeError b r k n = keyedBound r k n b := by
  have half (x : ℝ≥0∞) (m : ℕ) : 2 * (x / 2 ^ (m + 1)) = x / 2 ^ m := by
    rw [← mul_div_assoc, pow_succ', ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
  have twice (a b c d : ℝ≥0∞) : 2 * (a / 2 ^ 180 + b / 2 ^ 256 + c / 2 ^ 380 + d / 2 ^ 369) =
      a / 2 ^ 179 + b / 2 ^ 255 + c / 2 ^ 379 + d / 2 ^ 368 := by
    rw [mul_add, mul_add, mul_add, half a 179, half b 255, half c 379, half d 368]
  simp only [generalZeroKnowledgeError, keyedBound, linkBound, twice]
  push_cast
  simp only [div_eq_mul_inv]
  generalize ((2 : ℝ≥0∞) ^ 179)⁻¹ = t, ((2 : ℝ≥0∞) ^ 255)⁻¹ = x, ((2 : ℝ≥0∞) ^ 379)⁻¹ = y, ((2 : ℝ≥0∞) ^ 368)⁻¹ = z, ((2 : ℝ≥0∞) ^ 250)⁻¹ = u
  ring

theorem renews_iff (T X n m limit) : AllowsLinks T X n m limit ↔
    KL.Klv.honestLinks T X ∧ (n ≤ limit ∧ n * KL.Klv.Scrolls.reads T.pair ≤ X.spare T.pair) ∧ m ≤ X.serves T.pair := by
  have r : KL.Klv.Scrolls.reads T.pair = max (KL.asked (listedOneTimeProgram T X false true).moves.1 1)
    (KL.asked (listedOneTimeProgram T X true true).moves.1 1) := congrArg _ (Nat.max_zero _)
  simp only [AllowsLinks, Counts.serves_eq, Counts.opened_eq, Counts.left_eq T X _ _ 1 (by decide), r]; rfl

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope}

variable (files) in
/-- The bound on a batch's hash queries. -/
def most : ℕ := if files.Small then 2 ^ 48 else 2 ^ 51

theorem most_of_one (one : files.last = 0) : most files = KL.Klv.tier (files.contents 0).schedules.pair := by
  unfold most
  split
  · next small => exact small.2.symm
  · next large =>
    have : KL.Klv.tier (files.contents 0).schedules.pair ≠ 2 ^ 48 := fun e => large ⟨one, e⟩
    unfold KL.Klv.tier at this ⊢
    split
    · next c => exact (this (if_pos c)).elim
    · rfl

theorem most_bounds : most files = 2 ^ 51 ∨ ∀ i, (files.rooms.files i).schedules.pair.sizes.batch ≤ most files := by
  unfold most
  split
  · next small =>
    refine .inr fun i => ?_
    obtain rfl := files.room_eq_zero i small.1
    have : KL.Klv.tier (files.contents 0).schedules.pair = 2 ^ 48 := small.2
    unfold KL.Klv.tier at this
    split at this
    · next c => exact c.1
    · norm_num at this
  · exact .inl rfl

variable (O : files.OutputsAgree) (V : files.VerdictsAgree)
include O V

section
variable {H : HonestProvers files.iop} {secrets : files.iop.Secrets}

section
variable (provider : KL.Final.Provider (files.rooms.setup 0)) (one : files.last = 0)
  {μ : files.iop.BatchLayout → (files.rooms.setup 0).Places} (place : ∀ p, μ ⟨0, p⟩ = files.placeEquiv 0 p)
include one place

omit O V in
theorem provider_admits (p requests) (a : files.iop.Admitted p requests) : provider.tables.admits (μ p) (classed H secrets.1 requests) := by
  obtain ⟨i, p⟩ := p
  obtain rfl := files.room_eq_zero i one
  exact (provider.admits _ _).2 (place p ▸ admitted_classed a)

end
end

omit O V in
theorem general_le (b r k n) : keyedBound r k n b ≤ generalZeroKnowledgeError b r k (n + 1) := by
  rw [generalError_eq]; exact add_le_add_left (linkBound_mono (by omega)) _

end Proofs.Prover
