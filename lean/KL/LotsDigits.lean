-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsDigits.lean: numbers by their bits, and counts in a list. -/
import KL.LotsKit
namespace KL.Lots
open Finset Function _root_.KL.Even Bridge
variable {e : Env} {F : Type} [CommRing F]
def Keeps (w : List ℕ → ℤ) (p : ℕ) (q : Said) : Prop := q.1.Holds (fun _ l => (w l : ZMod p)) 0 fun _ s => ∃ n : ℤ, q.2.1 ≤ n ∧ n ≤ q.2.2 ∧ s = n
theorem keeps_zero {w : List ℕ → ℤ} {p ts} (h : ∀ e, Ok e → sumT (fun _ l => (w l : ZMod p)) e ts 0 = 0) : Keeps w p (zero ts) := fun e he => ⟨0, le_rfl, le_rfl, (h e he.1).trans Int.cast_zero.symm⟩
theorem spelled_cons (d ds) : (spelled (d :: ds)).val e = d.val e + 2 * (spelled ds).val e := by simp [spelled]
theorem vars_spelled {v} : ∀ {ds}, v ∈ (spelled ds).vars → ∃ d ∈ ds, v ∈ d.vars
  | [], h => nomatch h
  | d :: ds, h => by
    have : v ∈ d.vars ∨ v ∈ (spelled ds).vars := by simpa [spelled, Aff.add, Aff.scale, Aff.vars, or_and_right, exists_or] using h
    exact this.elim (⟨d, .head _, ·⟩) fun h => let ⟨x, a, b⟩ := vars_spelled h; ⟨x, .tail _ a, b⟩
/-- Factors that test one bit each test the number. -/
theorem prod_digits {τ : Leaves F} : ∀ {ds : List Aff} {f : ℕ → Aff → Factor} {y : ℕ}, (∀ d ∈ ds, d.val e ≤ 1) → y < 2 ^ ds.length →
    (∀ k < ds.length, ∀ d ∈ ds, (f k d).1.val τ 0 ((f k d).2.map (Aff.val e)) = if y / 2 ^ k % 2 = d.val e then 1 else 0) → prodF τ 0 (ds.mapIdx f) e = if y = (spelled ds).val e then 1 else 0
  | [], _, y, _, l, _ => by simp at l; simp [l, spelled]
  | d :: ds, f, y, h, l, g => by
    rw [List.length_cons, pow_succ] at l; have := h d (.head _)
    rw [List.mapIdx_cons, prodF_cons, g 0 (by simp) d (.head _), prod_digits (y := y / 2) (fun x m => h x (.tail _ m)) (by omega) fun k u x m => by rw [g (k + 1) (by simpa) x (.tail _ m), Nat.div_div_eq_div_mul, pow_succ'], spelled_cons]
    simp only [pow_zero, Nat.div_one, ite_zero_mul_ite_zero, mul_one]; exact if_congr (by omega) rfl rfl
theorem sum_spelled (c : F) : ∀ {vs : List Var} {y e}, vs.Nodup → (∀ v ∈ vs, v.top = 1) → y < 2 ^ vs.length → sumOver vs (fun e => if y = (spelled (vs.map var)).val e then c else 0) e = c
  | [], y, _, _, _, h => by simp [spelled] at h ⊢; omega
  | v :: vs, y, e, n, t, h => by
    obtain ⟨n, n'⟩ := List.nodup_cons.1 n
    have k (i) (hi : i < 2) : sumOver vs (fun e => if y = (spelled ((v :: vs).map var)).val e then c else 0) (update e v i) = if i = y % 2 then c else 0 := by
      rw [← sum_spelled (if i = y % 2 then c else 0) (y := y / 2) (e := update e v i) n' (fun u m => t u (.tail _ m)) (by rw [List.length_cons, pow_succ] at h; omega)]
      exact sumOver_ext _ _ fun x u => by rw [List.map_cons, spelled_cons, val_var, u v n, update_self, ← ite_and]; exact if_congr (by omega) rfl rfl
    rw [sumOver_cons, t v (.head _), sum_congr rfl fun i m => k i (mem_range.1 m), sum_ite_eq', if_pos (mem_range.2 (by omega))]
theorem mem_bitsOf {n v} (m : v ∈ bitsOf n) : v.top = 1 ∧ 2 ^ 55 + 9 ≤ v.name ∧ v.name < 2 ^ 55 + 9 + n := by
  obtain ⟨k, j, rfl⟩ := List.mem_map.1 m; have := List.mem_range.1 j; simp only [fresh, true_and]; omega
@[simp] theorem length_bitsOf (n) : (bitsOf n).length = n := by simp [bitsOf]
theorem sum_bits (c : F) {n y} (h : y < 2 ^ n) : sumOver (bitsOf n) (fun e => if y = (spelled ((bitsOf n).map var)).val e then c else 0) e = c :=
  sum_spelled c (List.nodup_range.map fun _ _ h => by simpa [fresh] using h) (fun _ m => (mem_bitsOf m).1) (by simpa)
theorem sum_count {α} [DecidableEq α] [BEq α] [LawfulBEq α] (a : α) : ∀ {l : List α} {T}, l.length ≤ T → ∑ t ∈ range T, (if l[t]? = some a then 1 else 0 : F) = l.count a
  | [], _, _ => by simp
  | b :: l, T + 1, h => by rw [sum_range_succ']; simp only [List.getElem?_cons_succ, sum_count a (Nat.le_of_succ_le_succ h), List.count_cons]; simp
theorem sum_pick {α} {τ : Leaves F} (g : α → F) : ∀ {l : List α} {f : ℕ → α → Term} (j : ℕ), (∀ n x, l[n]? = some x → (f n x).val τ 0 e = if j = n then g x else 0) → sumT τ e (l.mapIdx f) 0 = l[j]?.elim 0 g
  | [], _, _, _ => rfl
  | a :: l, _, 0, h => by rw [List.mapIdx_cons, sumT_cons, h 0 a rfl, sum_pick g l.length fun n x m => by rw [h (n + 1) x m, if_neg nofun, if_neg (List.getElem?_eq_some_iff.1 m).1.ne']]; simp
  | a :: l, _, j + 1, h => by rw [List.mapIdx_cons, sumT_cons, h 0 a rfl, sum_pick g j fun n x m => by simpa using h (n + 1) x m]; simp
end KL.Lots
