-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ScoredBound.lean: a closed bound on the error of hiding; and systems whose format is narrowed. -/
import KL.Zk
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

/-- For first attempts dropped with chance ε, m moves and slots, h hashes for the commitment and for a batch, b batches and q queries. -/
def closedError (ε : ℝ≥0∞) (m h b q : ℕ) : ℝ≥0∞ :=
  let all : ℝ≥0∞ := q + 2 * h + 4 * m + 11 + b * (h + 8 * m + 4)
  let each : ℝ≥0∞ := 3 * (m + 1) * (2 * h + 8 * m)
  2 * ((b + 1) * ε + all * ((b + 5) * (8 * m + 4) + 12) / 2 ^ 256 + (b + 4) * each * (all + each) / 2 ^ 380 + (b + 2) * (4 * m + 2) / 2 ^ 369)
set_option exponentiation.threshold 600 in
theorem closedError_value : closedError (1 / 2 ^ 180) (2 ^ 20) (2 ^ 48) 2427 (2 ^ 64 + (1 + 2427)) + 1 / 2 ^ 250 ≤ 1 / 2 ^ 156 := by
  simp only [closedError]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_one]
  norm_num
theorem closedError_mono {ε ε' m h b b' q q'} (e : ε ≤ ε') (few : b ≤ b') (asked : q ≤ q') : closedError ε m h b q ≤ closedError ε' m h b' q' := by
  simp only [closedError]; gcongr

variable {p : ℕ} [Big p] (S : System p) (H : Plans)
set_option exponentiation.threshold 600 in
theorem System.guess_small (shut : S.cards = [] ∨ S.Away ∧ 3 ≤ H.hidden S.toPrograms) : S.guess H + 1 / 2 ^ 512 ≤ 1 / 2 ^ 380 := by
  have : S.guess H ≤ 1 / 2 ^ 381 := by
    unfold System.guess
    split
    · exact zero_le
    obtain ⟨away, three⟩ := shut.resolve_left ‹_›
    have low : (2 : ℝ≥0∞) ^ 127 ≤ p := by exact_mod_cast (Nat.le_add_right _ 2).trans (Big.low (p := p)).le
    rw [if_pos away, show 381 = 127 * 3 from rfl, pow_mul]
    exact ENNReal.div_le_div_left ((pow_le_pow_left' low 3).trans (pow_le_pow_right₀ ((one_le_pow₀ one_le_two).trans low) three)) _
  grw [this]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num
theorem System.hidingError_le {ε m h b q} (few : b ≤ H.serves) (shut : S.cards = [] ∨ S.Away ∧ 3 ≤ H.hidden S.toPrograms) (moves : S.longest ≤ m) (slots : S.slots ≤ m)
    (start : S.proverSizes.start ≤ h) (batch : S.proverSizes.batch ≤ h) : S.hidingError H ε b q ≤ closedError ε m h b q := by
  simp only [System.hidingError, Compiler.hidingError, System.overload_zero b few, show S.proverSizes.states = 4 * S.longest + 2 from rfl, show S.proverSizes.oracles = S.longest from rfl,
    show S.proverSizes.slots = S.slots from rfl]
  grw [S.guess_small H shut, moves, slots, start, batch]
  refine le_of_eq ?_
  simp only [closedError, div_eq_mul_inv]
  generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = x, ((2 : ℝ≥0∞) ^ 380)⁻¹ = y, ((2 : ℝ≥0∞) ^ 369)⁻¹ = z
  push_cast
  ring

/-! ## A narrower format -/

variable (Valid : (List ℕ → ZMod p) → Prop)
/-- The same programs, data and claim on the valid weights of the format. -/
def System.narrow : System p := { S with Format := fun w => S.Format w ∧ Valid w }
def System.widen (w : (S.narrow Valid).Weights) : S.Weights := ⟨w.1, w.2.1, w.2.2.1⟩
section
variable {Mode A B : Type} (model : Iop.Scheme ℕ A) (batch : Mode → Iop.Online ℕ Unit) (layout : Iop.FamilyLayout Mode ℕ ProofFiles) (mode : Mode)
def verifyOf : Commitment → List Token → List Token → ProofFiles → DeterministicOracleAlgorithm Bool :=
  let family : Iop.Family Mode A Unit Unit := { Name := ℕ, stringLength := 0, model, safeguard := none, batch }
  ((Iop.Family.at (T := plainTypes Mode A Unit) family mode).laidOut (Iop.FamilyLayout.at (T := plainTypes Mode A Unit) family layout mode)).verify
end
end KL
