-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedMore.lean: further statements under a key: numbers, the count over rooms, the client's bar, pieces, and 1 and 2 of FlashProve 0.16.0. -/
import KL.FinalKeyed
import KL.FinalRoomsCount
import KL.FinalRule
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve.Compiler
open VerifiableInference hiding finalSoundnessError finalBindingError soundnessErrorInQueries errorFactorPerQuery verifierQueryAllowance
open scoped ENNReal NNRat
/-- At 2^64 queries, for one check and for up to 2^15. -/
theorem keyedError_le {queries checks : ℕ} (few : queries ≤ 2 ^ 64 ∧ checks ≤ 2 ^ 15) : keyedError queries ≤ 1 / 2 ^ 64 + 1 / 2 ^ 119 ∧ keyedErrorForMany queries checks ≤ 1 / 2 ^ 64 + 1 / 2 ^ 104 := by
  unfold keyedError keyedErrorForMany setupError collisionError; grw [few.1, few.2]
  constructor <;> rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] <;>
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one] <;> norm_num
open FlashProve0160 KL.Published in
set_option exponentiation.threshold 300 in
theorem Keyed.Proof.published {A : VerifiableInference.ArgumentSystem} (k : VerifiableInference.SoundAndBinding A keyedError) :
    FlashProve0160.Sound (Bridge.toPublished A) finalSoundnessError ∧ FlashProve0160.SoundAndBinding (Bridge.toPublished A) finalBindingError := by
  have le (q : ℕ) (small : finalSoundnessError q < 1) : keyedError q ≤ finalSoundnessError q := by
    unfold keyedError keyedErrorForMany setupError collisionError finalSoundnessError soundnessErrorInQueries errorFactorPerQuery verifierQueryAllowance at *
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)] at small
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one] at *
    push_cast at *
    have a : (0 : ℝ) ≤ q := q.cast_nonneg
    have b : (0 : ℝ) ≤ (q + 1 + 8388608 + 2) ^ 2 / 2 ^ 256 := by positivity
    have c : (q : ℝ) * q ≤ q * 2 ^ 124 := mul_le_mul_of_nonneg_left (by linarith) a
    linarith
  have k := (Bridge.soundAndBinding_iff ..).1 k
  exact ⟨let ⟨e, h⟩ := k; (Bridge.sound_upTo le).1 ⟨e, fun a b c d q => (h a b c d q).1⟩, (Bridge.sound_upTo fun q h => (le q ((sound_le_binding q).trans_lt h)).trans (sound_le_binding q)).2 k⟩
end KL.Final
