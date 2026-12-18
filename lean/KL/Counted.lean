-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Counted.lean: the error of a check as the program counts it on given texts, which kept files note. -/
import KL.KlvKept
namespace KL
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
/-- Four samples, two one-time proofs, two links and the batch, with work credited. -/
def Klv.Ready.credited (R : Ready) (T : Papers) : ℚ≥0 := let sum (A) := (larger (pick A)).2
  4 * T.pair.sample + (sum (R.model false) + sum (R.model true) + sum (R.guard false) + sum (R.guard true) + sum R.batch : ℕ) / 2 ^ 256
theorem Klv.credited_ok {T round total R} (h : prepared T true round total = some R) : T.pair.bounded round (R.credited T) ∧ R.credited T ≤ total := by
  obtain ⟨-, -, v, y⟩ := prepared_safe (M := ⟨fun _ => True, fun _ => True, fun _ _ _ => True, fun _ _ _ _ _ => True⟩) h
  simp only [prepared, told_eq, Task.spawn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, if_true] at h
  obtain ⟨c, -, a, -, b, -, ⟨-, g⟩, ⟨⟩⟩ := h
  replace g := of_decide_eq_true g
  exact ⟨Pair.bounded_of v y (decide_eq_true ⟨g.1, g.2.1, le_rfl⟩), g.2.2⟩
def Klv.Kept.credited (k : Kept) : ℚ≥0 := k.ready.credited k.papers
theorem Guarded.Vouched.within {p} [Big p] {S : Guarded p} {round total total'} (c : S.Vouched round total) (h : S.bounded round total') : S.Vouched round total' := { c with count := ⟨h, c.count.2⟩ }
namespace Cards.Thin
/-- The error of card 5 where a check errs so much. -/
noncomputable def errorAt (total : ℚ≥0) (q n : ℕ) : ℝ≥0∞ := q / 2 ^ 128 + n * up total + Compiler.collisionError (q + n * 2 ^ 49) + 1 / 2 ^ 250 + stringError
theorem many_at {total} {a q n : ℕ} (h : a ≤ 2 ^ 49) : Errors.compiledForMany ⟨up (1 / 2 ^ 128), up total, up strung⟩ a q n + 1 / 2 ^ 250 ≤ errorAt total q n := by
  have u (k : ℕ) : up (1 / 2 ^ k) = (2 ^ k)⁻¹ := by simp [up]
  rw [u, up_strung]; simp only [Errors.compiledForMany, errorAt, div_eq_mul_inv, one_mul, Compiler.collisionError]
  rw [add_right_comm _ stringError, add_right_comm _ stringError]; gcongr
/-- **15/2^124 a check, and stringError once.** -/
theorem errorAt_le {total} (h : total ≤ 15 / 2 ^ 124) {q n : ℕ} (_ : 0 < n) : errorAt total q n ≤ q / 2 ^ 128 + 15 * n / 2 ^ 124 + Compiler.collisionError (q + n * 2 ^ 49) + 1 / 2 ^ 250 + stringError := by
  unfold errorAt; gcongr _ + ?_ + _ + _ + _
  exact (mul_le_mul_right (up_mono h) _).trans_eq (by simp [up, div_eq_mul_inv, mul_left_comm, mul_assoc])
end Cards.Thin
end KL
