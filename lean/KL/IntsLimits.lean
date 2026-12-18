-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsLimits.lean: the marks of a norm's clamp. -/
import KL.IntsNorm
import KL.SpecLimits
namespace KL.Ints
open Finset Function Spec Nemotron
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {N : Norm} {A : ℤ}
/-- What the clamp takes off an entry, in steps of the held bits. -/
def Norm.over (N : Norm) (w : Layer) (V : ℕ → ℤ) (c : ℕ) : ℤ := let x := (N.target / N.length w V * V c / 2 ^ N.shift + 2 ^ 13 + 4) / 2 ^ (14 - N.top); x - max 0 (min x (2 ^ N.top - 1))
/-- The bits of E from k - 1 to n - 1 that differ from its sign, counted with a sign: 0 just if -2^(k-1) ≤ E < 2^(k-1). -/
def differing (k n : ℕ) (E : ℤ) : ℤ := ∑ j ∈ range (n + 1 - k), (bit E (k - 1 + j) - bit E n)
def counted (t : Cell) (first k n : ℕ) : Ex := .upTo (n + 1 - k) fun j => t.plane (first + (k - 1 + j)) - t.plane (first + n)
theorem abs_differing (k n E) : |differing k n E| ≤ (n + 1 - k : ℕ) := abs_sum_le (A := 1) (fun j _ => by have := bit_bits E (n + k + j + 1); have := this (k - 1 + j) (by omega); have := ‹Bits _ _› n (by omega); rw [abs_le]; omega) |>.trans_eq (mul_one _)
theorem bit_signed {b w f n k} (h : Bits b w) (hw : f + (n + 1) ≤ w) (m : k ≤ n) : b (f + k) = bit (spell b f (n + 1) - 2 ^ (n + 1) * b (f + n)) k := by
  rw [h.bit_spell (first := f) (n := n + 1) (Nat.lt_succ_of_le m) hw, bit, bit, show (2 : ℤ) ^ (n + 1) * b (f + n) = 2 ^ k * (2 * (2 ^ (n - k) * b (f + n))) by rw [show n + 1 = k + (1 + (n - k)) by omega, pow_add, pow_add]; ring,
    Int.sub_mul_ediv_left _ _ (by positivity)]; omega
theorem val_counted {x : Cell} {w f k n} (h : Bits (x.bits W e) w) (hw : f + (n + 1) ≤ w) (hk : 0 < k) : (counted x f k n).val W e = differing k n (spell (x.bits W e) f (n + 1) - 2 ^ (n + 1) * x.bits W e (f + n)) := by
  simp only [counted, Ex.val_upTo, Ex.val_sub, Cell.val_plane]
  exact sum_congr rfl fun j m => by rw [← bit_signed h hw (by have := mem_range.1 m; omega), ← bit_signed h hw le_rfl]
end KL.Ints
