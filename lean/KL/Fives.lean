-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Fives.lean: the tokens ahead of the all-clear word, where entries are cut into fours. -/
import KL.ModelKit
namespace KL.Ends.Model
open Finset Function Spec
def lessBy : List Var → ℕ → Ex | [], _ => 0 | v :: vs, x => less v (x / volume (tops vs)) (lessBy vs (x % volume (tops vs)))
abbrev fives (S : Model) : List Var := [part S.cut, block S.cut, ⟨(S.cut.2.2 - 1) / 4, 97⟩, ⟨3, 98⟩, lane]
/-- 1 at these tokens. -/
def underFives (S : Model) : Ex := .sums S.fives (.tie (radix S.fives) (var S.word) * lessBy S.fives S.clear)
variable {S : Model} {W : World} {e : Env} {a : Ex}
theorem _root_.KL.Far.sum_rows (k n : ℕ) (F : ℕ → ℤ) : ∑ p ∈ range k, ∑ t ∈ range n, F (p * n + t) = ∑ t ∈ range (k * n), F t := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, add_mul, one_mul, sum_range_add]
theorem lessBy_val (he : Ok e) : ∀ (vs : List Var) (x : ℕ), x < volume (tops vs) → (lessBy vs x).val W e = if (radix vs).val e < x then 1 else 0
  | [], x, h => by obtain rfl : x = 0 := by simpa [volume, tops] using h
                   rfl
  | v :: vs, x, _ => by
    have l := radix_lt he vs; have p := Nat.zero_lt_of_lt l; have ih := lessBy_val he vs _ (Nat.mod_lt x p); have d := Nat.div_add_mod x (volume (tops vs)); have m := Nat.mod_lt x p
    have r : (radix (v :: vs)).val e = volume (tops vs) * e v + (radix vs).val e := by simp
    have k : (radix (v :: vs)).val e < x ↔ e v < x / volume (tops vs) ∨ e v = x / volume (tops vs) ∧ (radix vs).val e < x % volume (tops vs) := by
      rw [r]; generalize volume (tops vs) = n at *; generalize x / n = q at *
      rcases lt_trichotomy (e v) q with g | g | g; exacts [by have := Nat.mul_le_mul_left n g; simp only [Nat.mul_succ] at this; omega, by subst g; omega, by have := Nat.mul_le_mul_left n g; simp only [Nat.mul_succ] at this; omega]
    simp only [k]; simp [lessBy, less, comp_def, sum_map_range, ih]; split_ifs <;> omega
theorem sums_radix : ∀ {vs : List Var}, vs.Nodup → ∀ {e} (g : ℕ → ℤ), Ok e → (∀ x, Ok x → (∀ u ∉ vs, x u = e u) → a.val W x = g ((radix vs).val x)) → (Ex.sums vs a).val W e = ∑ n ∈ range (volume (tops vs)), g n
  | [], _, e, g, he, h => by simpa [volume, tops, radix] using h e he fun _ _ => rfl
  | v :: vs, n, e, g, he, h => by
    rw [Ex.sums_cons, Ex.val_sum, show volume (tops (v :: vs)) = (v.top + 1) * volume (tops vs) by simp [volume, tops], ← Far.sum_rows]
    refine sum_congr rfl fun i m => sums_radix n.of_cons (fun t => g (i * volume (tops vs) + t)) (he.update (Nat.le_of_lt_succ (mem_range.1 m))) fun x o k => ?_
    rw [h x o fun u z => (k u fun y => z (.tail _ y)).trans (update_of_ne (List.ne_of_not_mem_cons z) ..)]; simp [k v n.notMem, mul_comm]
theorem underFives_val (ok : S.Cuts S.cut) (he : Ok e) (k : S.clear < S.lines) : S.underFives.val W e = if e S.word < S.clear then 1 else 0 := by
  obtain ⟨-, a, b, -, n, -⟩ := ok
  have all : S.lines ≤ volume (tops S.fives) := by
    have := Nat.mul_le_mul_left (S.cut.1 * S.cut.2.1 * 32) (show S.cut.2.2 ≤ ((S.cut.2.2 - 1) / 4 + 1) * 4 by omega)
    simp only [volume, tops, List.map, List.prod_cons, List.prod_nil, Nat.sub_add_cancel a, Nat.sub_add_cancel b, ← n]; linarith
  rw [underFives, sums_radix (by simp) (fun n => if n = e S.word ∧ n < S.clear then 1 else 0) he fun x o s => by rw [Ex.val_mul, Ex.val_tie, lessBy_val o _ _ (k.trans_le all), val_var, s _ (by simp), ite_zero_mul_ite_zero, mul_one]]
  simp only [ite_and]; rw [sum_ite_eq', if_pos (mem_range.2 ((Nat.lt_of_le_sub_one (Nat.zero_lt_of_lt k) (he _)).trans_le all))]
end KL.Ends.Model
