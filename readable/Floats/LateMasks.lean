-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The bits of long masks. -/
import Prover.LateMasks
noncomputable section
namespace Readable.Direct
open KL Finset
theorem lateKey_lt {t i} (a : t < 2 ^ 24) (b : i < 2 ^ 18) : 2 ^ 18 * t ≤ lateKey t i ∧ lateKey t i < 2 ^ 18 * (t + 1) ∧ lateKey t i < 2 ^ 42 := by
  unfold lateKey; omega
/-- The bits spell the mask. -/
theorem long_spelt (h : Hid) (c) : ∑ p ∈ range 11, ∑ l ∈ range 32, 2 ^ (32 * p) * (2 ^ l * (h.long c / 2 ^ (32 * p + l) % 2)) = h.long c := by
  have two (x : ℕ) : ∑ l ∈ range 32, 2 ^ l * (x / 2 ^ l % 2) = x % 2 ^ 32 := by simpa only [mul_comm] using sum_places 2 x 32
  simp only [← mul_sum, pow_add, ← Nat.div_div_eq_div_mul, two, pow_mul]
  refine .trans (by simpa only [mul_comm] using sum_places (2 ^ 32) (h.long c) 11) (Nat.mod_eq_of_lt ?_)
  rw [← pow_mul]; exact Nat.mod_lt _ (by positivity)
variable [Setting] {L : Ledger} {t : Table.V} {h : Hid}
theorem maskBits_settled : L.Settled (·.maskBits t) := fun h h' s => by
  simp only [Hid.maskBits, Hid.long, Hid.wide, s.longs]
theorem maskBits_bit (l) : Bit (h.maskBits t l) := by
  unfold Hid.maskBits clip; split; swap; · exact .inl rfl
  exact (Nat.mod_two_eq_zero_or_one _).imp (fun e => (congrArg Nat.cast e).trans Nat.cast_zero) fun e => (congrArg Nat.cast e).trans Nat.cast_one
theorem maskBits_at {card j1 slot plane lane} (u : In [card, j1, 0, 11 * slot + plane, lane] (t.slab.shape Setting.parameters.cards)) (v : plane < 11) :
    h.maskBits t [card, j1, 0, 11 * slot + plane, lane] =
      (h.long (longCell (lateKey t.id (4 * (t.J1 * card + j1) + slot))) / 2 ^ (32 * plane + lane) % 2 : ℕ) := by
  simp [Hid.maskBits, clip_in _ u, Nat.mul_add_div, Nat.div_eq_of_lt v, Nat.mod_eq_of_lt v]
end Readable.Direct
