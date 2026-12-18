-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsPages.lean: labels of pages. -/
import KL.LotsMarks
import KL.LotsDigits
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
variable {p : ℕ} [Big p] (M : Marks) (W : World) (w : List ℕ → ℤ) {e : Env}
theorem prod_on {F α} [CommRing F] {τ : Leaves F} (a : α → Aff) : ∀ {ds : List α} {f : ℕ → α → Factor} {y : ℕ}, (∀ d ∈ ds, (a d).val e ≤ 1) → y < 2 ^ ds.length →
    (∀ k < ds.length, ∀ d ∈ ds, (f k d).1.val τ 0 ((f k d).2.map (Aff.val e)) = if y / 2 ^ k % 2 = (a d).val e then 1 else 0) → prodF τ 0 (ds.mapIdx f) e = if y = (spelled (ds.map a)).val e then 1 else 0
  | [], _, y, _, l, _ => by simp at l; simp [l, spelled]
  | d :: ds, f, y, h, l, g => by
    rw [List.length_cons, pow_succ] at l; have := h d (.head _)
    rw [List.mapIdx_cons, prodF_cons, g 0 (by simp) d (.head _), prod_on a (y := y / 2) (fun x m => h x (.tail _ m)) (by omega) fun k u x m => by rw [g (k + 1) (by simpa) x (.tail _ m), Nat.div_div_eq_div_mul, pow_succ'], List.map_cons, spelled_cons]
    simp only [pow_zero, Nat.div_one, ite_zero_mul_ite_zero, mul_one]; exact if_congr (by omega) rfl rfl
namespace Pages
variable (G : Pages)
def value (x : ℕ) : ℤ := if (G.pieces.flatMap (·.numbers M W)).getD (x / (2 * G.bits)) G.blank / 2 ^ (x % (2 * G.bits) / 2) % 2 = x % 2 then 1 else 0
variable {M W w G} {F : Type} [CommRing F]
theorem sum_getD (a b : ℕ) : ∀ {l : List ℕ} {n}, l.length ≤ n → ∑ i ∈ range n, (if l.getD i b = a then 1 else 0 : F) = l.count a + (n - l.length) * if a = b then 1 else 0
  | [], _, _ => by simp [eq_comm (a := a)]
  | c :: l, n + 1, h => by rw [sum_range_succ']; simp only [List.getD_cons_succ, sum_getD a b (Nat.le_of_succ_le_succ h), List.count_cons]; simp [add_right_comm]
theorem lines_ok (h : M.Seat W w) (c : G.fits M) (met : (G.demand M).Met W) (put : ∀ x < G.count * (2 * G.bits), w [G.words + x, M.row] = G.value M W x) : ∀ q ∈ G.lines M, Keeps w p q := by
  simp only [fits, decide_eq_true_eq, List.all_eq_true] at c; obtain ⟨⟨c0, b0, -, blank⟩, c⟩ := c
  have top : G.count - 1 + 1 = G.count := by omega
  have at' {d k x} (hd : d < G.count) (hk : k < G.bits) (hx : x ≤ 1) : w [G.words + (2 * k + x + 2 * G.bits * d), M.row] = if (G.pieces.flatMap (·.numbers M W)).getD d G.blank / 2 ^ k % 2 = x then 1 else 0 := by
    have l : 2 * k + x < 2 * G.bits := by omega
    rw [put _ (by nlinarith), value, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l, zero_add, mul_assoc, Nat.add_mul_mod_self_left, show (2 * k + x) / 2 = k by omega, show (2 * k + x) % 2 = x by omega]
  refine List.forall_mem_cons.2 ⟨keeps_zero fun e he => ?_, List.forall_mem_singleton.2 (keeps_zero fun e he => ?_)⟩
  · have := he (fresh (G.count * G.bits - 1) 0); have := Nat.mul_pos c0 b0
    simp only [sumT_cons, Term.val, one, Marks.word, sumOver_nil, prodF_cons, Head.val_leaf, List.map_cons, val_num, List.map_nil, show ∀ c v, Aff.val e ⟨c, [(2, v)]⟩ = c + 2 * e v by simp [Aff.val]]
    generalize e _ = j at *; have u : j / G.bits < G.count := Nat.div_lt_of_lt_mul (by simp only [fresh] at *; rw [mul_comm]; omega)
    have a := at' u (Nat.mod_lt j b0) zero_le_one; have b := at' u (Nat.mod_lt j b0) le_rfl; have := Nat.mod_add_div j G.bits
    rw [mul_assoc] at a b; rw [show 2 * j = 2 * (j % G.bits) + 0 + 2 * (G.bits * (j / G.bits)) by omega, a, show G.words + 1 + _ = G.words + (2 * (j % G.bits) + 1 + 2 * (G.bits * (j / G.bits))) by omega, b]
    split_ifs <;> first | omega | simp
  generalize hy : fresh (2 ^ G.bits - 1) 0 = y; have lt : e y < 2 ^ G.bits := by have := he y; rw [← hy] at this ⊢; exact Nat.lt_of_le_pred (by positivity) this
  have name : y.name = 2 ^ 55 := hy ▸ rfl
  have rest : sumT (fun _ l => (w l : ZMod p)) e (G.pieces.flatMap fun s => [⟨-1, s.vars, s.live M (var y)⟩, ⟨1, s.vars, (.tie 0, [var y, num G.blank]) :: s.masks M⟩]) 0 =
      (G.pieces.flatMap (·.numbers M W)).length * (if e y = G.blank then 1 else 0) - (G.pieces.flatMap (·.numbers M W)).count (e y) := by
    clear at' put met; generalize G.pieces = l at c; induction l with
    | nil => simp
    | cons s l ih =>
      have k := c s (.head _)
      simp only [List.flatMap_cons, sumT_append, ih fun x m => c x (.tail _ m), sumT_cons, Term.val, prodF_cons_fun, Piece.live_sum h k (y := var y) (by simp [name]) he]
      rw [sumOver_mul_left _ _ _ _ fun x u => by simp [u y fun m => by have := Piece.vars_high y m; omega], Piece.masks_sum h k he]; simp; split_ifs <;> ring
  have len : (G.pieces.flatMap (·.numbers M W)).length ≤ G.count := by simpa [Demand.Met, demand, comp_def, Piece.length_numbers] using met
  have small (d) : (G.pieces.flatMap (·.numbers M W)).getD d G.blank < 2 ^ G.bits := by
    rw [List.getD_eq_getElem?_getD]; cases k : (G.pieces.flatMap (·.numbers M W))[d]?; · exact blank
    obtain ⟨s, a, b⟩ := List.mem_flatMap.1 (List.mem_of_getElem? k); exact Piece.numbers_lt (c s a) _ b
  rw [sumT_cons, sumT_cons, rest, Term.val, sumOver_cons, show (fresh (G.count - 1) 1).top + 1 = _ from top, sum_congr rfl (g := fun d => if (G.pieces.flatMap (·.numbers M W)).getD d G.blank = e y then 1 else 0) fun d m => ?_, sum_getD _ _ len]
  · simp [Term.val, one]; split_ifs <;> ring
  replace m := mem_range.1 m
  refine .trans (sumOver_congr _ (he.update (Nat.le_pred_of_lt m)) fun x hx u => ?_) (sum_bits _ lt)
  have a : x y = e y := (u y fun k => by have := mem_bitsOf k; omega).trans (update_of_ne (fun k => by simp [k, fresh] at name) ..)
  have b : x (fresh (G.count - 1) 1) = d := (u _ fun k => by have := mem_bitsOf k; simp only [fresh] at this; omega).trans (update_self ..)
  rw [prodF_cons, prod_on var (fun v k => by simpa [(mem_bitsOf k).1] using hx v) (by simpa using small d) fun k i v o => by simpa [Marks.word, Aff.val, num, var, b, add_assoc] using congrArg (Int.cast (R := ZMod p)) (at' m (by simpa using i) ((mem_bitsOf o).1 ▸ hx v))]
  simp only [List.map_cons, List.map_nil, Head.val_tie, pow_zero, Nat.div_one, val_var, a, List.getD_eq_getElem?_getD]; split_ifs <;> first | omega | simp
end Pages
end KL.Lots
