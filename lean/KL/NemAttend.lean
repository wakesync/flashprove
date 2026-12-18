-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemAttend.lean: a lemma for attention's rules. -/
import KL.NemScores
namespace KL.Nemotron.AttentionRules
open Finset Function Spec Axis
variable {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {x : Ex} {X : ℕ → ℕ → ℤ}

theorem stored_round {t : Cell} {total cut spare u y} (h : (prescribed t (total + 1) spare [roundRule t 0 total cut u]).own.At W e) (z : prime ∣ (y - rounded t 0 total cut).val W e)
    (small : 2 * |y.val W e| < prime) (hu : |u.val W e| ≤ 2 ^ 120) (hc : cut ≤ total ∧ total ≤ 100 := by omega) : y.val W e = near (u.val W e) cut ∧ |near (u.val W e) cut| ≤ 2 ^ (total - cut) := by
  obtain ⟨b, q⟩ := laid_at h
  have l := rounded_le (f := 0) b hc.1
  rw [← round_forces b (q _ (.head _)) hu]
  exact ⟨eq_of_small (by simpa using z) small (l.trans (two_pow_le (by omega))), l⟩
end KL.Nemotron.AttentionRules
