-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsHide.lean: completeness and zero knowledge for the hidden pair, of the verifier that KL/Cards finds sound.
The texts and plans are untrusted: three programs check them. -/
import KL.Cards
import KL.BridgeKlvBlank
import KL.KlpTop
namespace KL.Cards
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

variable (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named) (X : Scrolls)
/-- The plans pass, with so many hashes a batch at most; the pair's tables meet what they ask, and each branch has weights. -/
def planned (most : ℕ := 2 ^ 48) : Bool := honest T X proofs most && (pairBack T laid (X.plans T.pair) once batch ++ pairBlank T laid).isEmpty
set_option exponentiation.threshold 600 in
/-- **10.** The error of zero knowledge at 2^15 batches and 2^64 queries; and with 2^15 links, at 2^24 and at 2^30 turns. -/
theorem leak {batches queries : ℕ} (few : batches ≤ 2 ^ 15) (asked : queries ≤ 2 ^ 64) : closedError (1 / 2 ^ 180) (2 ^ 24) (2 ^ 48) batches (queries + (1 + batches)) + 1 / 2 ^ 250 ≤ 1 / 2 ^ 148 := by
  grw [closedError_mono le_rfl few (show _ ≤ 2 ^ 64 + (1 + 2 ^ 15) by omega)]
  simp only [closedError]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
set_option exponentiation.threshold 600 in
/-- The same where a batch takes up to 2^51 hashes: at 2^14 and at 2^15 batches, and with links at 2^22 turns. -/
theorem leakMore {batches links queries : ℕ} (asked : queries ≤ 2 ^ 64) : let ζ := closedError (1 / 2 ^ 180) (2 ^ 24) (2 ^ 51) batches (queries + (1 + batches)) + 1 / 2 ^ 250
    (batches ≤ 2 ^ 14 → ζ ≤ 1 / 2 ^ 148) ∧ (batches ≤ 2 ^ 15 → ζ ≤ 1 / 2 ^ 146) ∧ (links ≤ 2 ^ 15 → batches ≤ 2 ^ 22 → linkBound links batches queries (2 ^ 51) + 1 / 2 ^ 250 ≤ 1 / 2 ^ 131) := by
  refine ⟨fun few => ?_, fun few => ?_, fun few' few => ?_⟩
  all_goals
  simp only [closedError, linkBound]
  grw [few, asked]
  try grw [few']
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
end KL.Cards
