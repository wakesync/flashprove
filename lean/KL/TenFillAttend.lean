-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenFillAttend.lean: the tables of k and v can be filled (after IntsFillAttend). -/
import KL.TenAttend
import KL.TenFillSteps
import KL.SoftFill
namespace KL.Ten
open Finset Function Spec
open Nemotron hiding cell
open Ints hiding keys coarse_far gap weighed mix averaged headFields weighed_range attend_le power_range
variable {W : World} {e : Env} {B : Batch} {i : ℕ} {l : List ℕ} {v : Value}

def Value.fields (v : Value) (n : ℕ) (Y Z : ℤ) : List (ℕ × ℤ) := (n, (Y + 2 ^ (n - 1)) % 2 ^ n) :: (v.shift, (Z + 2 ^ (v.shift - 1)) % 2 ^ v.shift) :: (v.bits, v.code Z) ::
  Ints.excess v.excess (round Z v.shift + 2 ^ (v.bits - 1)) (v.bits - v.top) v.top []
/-- The excess has planes for sums up to R. -/
def Value.suits (v : Value) (R : ℤ) : Bool := -2 ^ v.excess ≤ (round (-R) v.shift + 2 ^ (v.bits - 1)) / 2 ^ (v.bits - v.top) ∧ (round R v.shift + 2 ^ (v.bits - 1)) / 2 ^ (v.bits - v.top) - (2 ^ v.top - 1) < 2 ^ v.excess
theorem keys_fill (ok : v.ok) {K n y x Y Z R} (hl : vals e (tok B K) = l) (h : Laid W ⟨.cell, i, "keys"⟩ l (v.fields n Y Z)) (hy : y.val W e = Y) (hv : x.val W e = Z) (hq : W ⟨.cell, i, "k"⟩ l = round Y n)
    (small : |round Y n| ≤ 2 ^ 94) (hR : v.suits R) (hZ : |Z| ≤ R) : (keys B i K n v y x).own.At W e ∧ spell (planes W ⟨.cell, i, "keys"⟩ l) (n + v.shift) v.bits = v.code Z := by
  subst hl
  have p := spell_mod h.2.2; have q := h.2.2.2.1 (v.code_range ok Z).1 (v.code_range ok Z).2; have r := h.2.2.2.2
  simp only [zero_add] at p q r
  have m {x y : ℤ} (h : x ≤ y) : (round x v.shift + 2 ^ (v.bits - 1)) / 2 ^ (v.bits - v.top) ≤ (round y v.shift + 2 ^ (v.bits - 1)) / 2 ^ (v.bits - v.top) :=
    Int.ediv_le_ediv (two_pow_pos _) (add_le_add_left (Int.ediv_le_ediv (two_pow_pos _) (add_le_add_left h _)) _)
  have cl := clamp_fill (c := cell i "keys" (tok B K)) (f := n + v.shift + (v.bits - v.top)) r (clamp_top' h.1 (by rw [Nat.sub_add_cancel (of_decide_eq_true ok).2.2.2.2.1]; exact q))
    (by have := m (abs_le.1 hZ).1; have := m (abs_le.1 hZ).2; have := of_decide_eq_true hR; omega)
  refine ⟨tab_of h.1 (zero_cons.2 ⟨rounded_fill h.2 hy hq, zero_cons.2 ⟨?_, cl.1⟩⟩) (whole_of (hq ▸ small)), q⟩
  have u := cl.2
  values [hv, p, q] at u ⊢
  rw [Value.code, u, add_sub_cancel_right]
  exact dvd_eq (Int.emod_add_mul_ediv ..).symm
end KL.Ten
