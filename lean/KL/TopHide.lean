-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TopHide.lean: further statements on hiding: named simulators, pairs under the rule, the service that scores, a closed error, valid weights. -/
import KL.Top
import KL.Scored
import KL.ScoredBound
namespace KL.Top
open FlashProve FlashProve.Compiler VerifiableInference _root_.KL.System
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {S : System p} {H : Plans} {W : Witness S} {round all : ℚ≥0} {certs : List TailCert} {tails : Tails} (first : S.Mode) (batches queries : ℕ)

/-! ## The error -/

/-- The batches fit the plans; all leaves have salts, or the parts without salt end with three hidden rows; m bounds moves and slots, n the hashes of the commitment and of a batch. -/
structure Sized (S : System p) (H : Plans) (batches m n : ℕ) : Prop where
  few : batches ≤ H.serves
  shut : S.cards = [] ∨ S.Away ∧ 3 ≤ H.hidden S.toPrograms
  moves : S.longest ≤ m ∧ S.slots ≤ m
  hashes : S.proverSizes.start ≤ n ∧ S.proverSizes.batch ≤ n
theorem hidingError_closed {m n} (h : Sized S H batches m n) (ε) : S.hidingError H ε batches queries ≤ closedError ε m n batches queries :=
  S.hidingError_le H h.few h.shut h.moves.1 h.moves.2 h.hashes.1 h.hashes.2
/-- At 2^20 moves and slots, 2^48 hashes, 2,427 batches, 2^64 queries and drops of chance 2^-180, the error of the cards is at most 2^-156, and that of the pairs at most 2^-154. -/
theorem hidingError_value (h : Sized S H batches (2 ^ 20) (2 ^ 48)) (few : batches ≤ 2427) (asked : queries ≤ 2 ^ 64) {ε} (rare : ε ≤ 1 / 2 ^ 180) :
    let error := S.hidingError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250
    error ≤ 1 / 2 ^ 156 ∧ 2 * error ≤ 1 / 2 ^ 154 := by
  intro error
  have le : error ≤ 1 / 2 ^ 156 := (add_le_add ((hidingError_closed _ _ h ε).trans (closedError_mono rare few (by omega))) le_rfl).trans closedError_value
  refine ⟨le, (mul_le_mul_right le 2).trans ?_⟩
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num
end KL.Top
