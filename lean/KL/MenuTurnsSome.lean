-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuTurnsSome.lean: turning tables and windows pass the rules on positions. -/
import KL.MenuTurnsNear
namespace KL.Menu
open Finset Function Spec Nemotron
open Ints (weight pow2)
open Llama (cA)
open Wide (yA keysApart)
theorem grow {y : ℕ → ℤ × ℤ} {z : ℤ × ℤ} {A δ ε : ℝ} {N : ℕ} (y0 : ‖whole (y 0)‖ ≤ A) (step : ∀ n, y (n + 1) = spin 46 (y n) z) (hz : ‖whole z‖ ≤ 2 ^ 46 * (1 + δ)) (d : 0 ≤ δ ∧ 0 ≤ ε) (room : (A + N * ε) * δ + 1 ≤ ε) :
    ∀ n ≤ N, ‖whole (y n)‖ ≤ A + n * ε := fun n hn => by
  induction n with
  | zero => simpa
  | succ n ih =>
    have ih := ih (by omega); have s := (norm_le_norm_sub_add _ _).trans (add_le_add (spin_near 45 (y n) z) le_rfl)
    have le : (n : ℝ) * ε * δ ≤ N * ε * δ := by have := d.1; have := d.2; gcongr; omega
    have r : ‖whole z / 2 ^ (45 + 1)‖ ≤ 1 + δ := by rw [norm_div, div_le_iff₀ (by simp)]; simpa [mul_comm] using hz
    rw [step]; rw [norm_mul] at s; push_cast
    nlinarith [mul_le_mul ih r (norm_nonneg _) ((norm_nonneg _).trans ih)]
theorem small_of {x : ℤ × ℤ} {k : ℤ} (h : ‖whole x‖ < k + 1) : Small k x := by
  have a := (Complex.abs_re_le_norm (whole x)).trans_lt h; have b := (Complex.abs_im_le_norm (whole x)).trans_lt h
  simp only [whole, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at a b
  exact ⟨Int.lt_add_one_iff.1 (by exact_mod_cast a), Int.lt_add_one_iff.1 (by exact_mod_cast b)⟩
/-- An amplitude from 512 to 8,190, and a turn of length 1. -/
def Fair (a : ℤ) (z : ℤ × ℤ) : Prop := (2 ^ 40 ≤ a ∧ a ≤ 8190 * 2 ^ 31) ∧ -2 ^ 48 ≤ z.1 ^ 2 + z.2 ^ 2 - 2 ^ 92 ∧ z.1 ^ 2 + z.2 ^ 2 - 2 ^ 92 < 2 ^ 48
theorem Fair.sizes {a z} (h : Fair a z) : (∀ u ≤ 32, Small (2 ^ 47 - 1) (powers z u)) ∧ (∀ s ≤ 256, Small (2 ^ 46 - 1) (starts a z s)) ∧ ∀ t < 8192, Small 8190 (turnAt a z t) := by
  have n : ‖whole z‖ ≤ 2 ^ 46 * (1 + 1 / 2 ^ 45) := by
    have : ‖whole z‖ ^ 2 = (z.1 ^ 2 + z.2 ^ 2 : ℤ) := by rw [Complex.sq_norm, show whole z = (z.1 : ℝ) + (z.2 : ℝ) * .I by simp [whole], Complex.normSq_add_mul_I]; push_cast; rfl
    have k : ((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) - 2 ^ 92 < 2 ^ 48 := by exact_mod_cast h.2.2
    exact abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  have p := grow (y := powers z) (A := 2 ^ 46) (ε := 4) (N := 32) (by norm_num [whole, powers]) (fun _ => rfl) n (by norm_num) (by norm_num)
  have A : ‖whole (starts a z 0)‖ ≤ 2 ^ 44 := by simp only [whole, starts, Int.cast_zero, zero_mul, add_zero, Complex.norm_intCast]; exact_mod_cast abs_le.2 (by have := h.1; omega)
  have s := grow (y := starts a z) (δ := 1 / 2 ^ 39) (ε := 64) (N := 256) A (fun _ => rfl) ((p 32 le_rfl).trans (by norm_num)) (by norm_num) (by norm_num)
  refine ⟨fun u m => small_of ((p u m).trans_lt ?_), fun u m => small_of ((s u m).trans_lt ?_), fun t m => small_of ?_⟩
  iterate 2 (have := (Nat.cast_le (α := ℝ)).2 m; push_cast at this ⊢; linarith)
  obtain ⟨θ, k⟩ := turnAt_near (a := a) (z := z) (by have := h.1; omega) (abs_le.2 ⟨h.2.1, h.2.2.le⟩)
  have e : ‖(a / 2 ^ 31 * .exp (t * θ * .I) : ℂ)‖ ≤ 8190 := by
    rw [norm_mul, show (t * θ * .I : ℂ) = (t * θ : ℝ) * .I by push_cast; rfl, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, div_le_iff₀ (by simp), Complex.norm_intCast]
    simp only [norm_pow, Complex.norm_ofNat]; exact_mod_cast abs_le.2 (by have := h.1; omega)
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add (k t m) e)).trans_lt (by norm_num)
variable [Reach] (h : String) (w : Tensors)
abbrev pairOf (key : String) (l : List ℕ) : ℤ × ℤ := (w 0 (h ++ "words/" ++ key ++ "cos") l, w 0 (h ++ "words/" ++ key ++ "sin") l)
/-- The words and the table of the pair at l. -/
def Lays (l : List ℕ) (B A T : ℕ → ℤ × ℤ) : Prop := (∀ u ≤ 31, pairOf h w "within_" (u :: l) = B u) ∧ pairOf h w "step_" l = B 32 ∧ (∀ s < Reach.spans, pairOf h w "span_" (s :: l) = A s) ∧ ∀ t < 32 * Reach.spans, pairOf h w "" (t :: l) = T t
/-- A pair is silent, or has the words of a turn. -/
def Spun (l : List ℕ) : Prop := Lays h w l 0 0 0 ∨ ∃ a z, Fair a z ∧ Lays h w l (powers z) (starts a z) (turnAt a z)
variable {h w} {W : World} {e : Env}
theorem Spun.chain {l} (k : Spun h w l) : ∃ B A T, Lays h w l B A T ∧ ((∀ u, B (u + 1) = spin 46 (B u) (B 1)) ∧ (∀ s, A (s + 1) = spin 46 (A s) (B 32)) ∧ ∀ s u, u < 32 → T (32 * s + u) = spin 77 (A s) (B u)) ∧
    ((∀ u ≤ 32, Small (2 ^ 47 - 1) (B u)) ∧ ∀ s ≤ 256, Small (2 ^ 46 - 1) (A s)) ∧ ((B 0).1 * ((B 0).1 - 2 ^ 46) = 0 ∧ (B 0).2 = 0 ∧ (A 0).2 = 0) ∧ (0 ≤ 2 ^ 6 * (A 0).1 - (B 0).1 ∧ 2 ^ 6 * (A 0).1 - (B 0).1 < 128 ^ 8) ∧
    let x := (B 1).1 * (B 1).1 + (B 1).2 * (B 1).2 - (B 0).1 * (B 0).1 + 2 ^ 48; 0 ≤ x ∧ x < 128 ^ 7 := by
  obtain k | ⟨a, z, f, k⟩ := k; · exact ⟨_, _, _, k, by simp [spin, Ints.round, Small]; exact ⟨rfl, fun _ _ => rfl⟩⟩
  have one : powers z 1 = z := by simp only [powers, spin, Ints.round]; ext <;> simp <;> omega
  obtain ⟨⟨a₁, a₂⟩, z₁, z₂⟩ := id f
  refine ⟨_, _, _, k, ⟨fun u => by rw [one]; rfl, fun _ => rfl, fun s u m => by rw [turnAt]; congr 2 <;> omega⟩, ⟨f.sizes.1, f.sizes.2.1⟩, by simp [powers, starts], by simp only [powers, starts]; omega, ?_⟩
  rw [one]; simp only [powers, sq] at *; omega
omit [Reach] in
theorem spun_fits {ps key us n j a b c} (hn : n = 7 ∧ j = 46 ∨ n = 11 ∧ j = 77) (k : pairAt W e c = spin j (pairAt W e a) (pairAt W e b)) : ∀ q ∈ spun h ps key us n j a b c, 0 ≤ q.a.val W e ∧ q.a.val W e < 128 ^ q.limbs := by
  simp only [spun, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, pow2, Ex.val_num, spin, Ints.round, Prod.mk.injEq] at *
  rw [k.1, k.2]; generalize a.1.val W e * _ - _ = x, a.1.val W e * _ + _ = y
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Nat.reduceMul, Nat.reduceSub] <;> refine ⟨by omega, by omega, nofun⟩
theorem turning_fits {ps} (ok : ∀ v ∈ ps, v.name ∉ [2, 3, 26, 182, 183]) (k : ∀ l, List.Forall₂ (· ≤ ·) l (tops ps) → Spun h W.weights l) (he : Ok e) :
    (∀ q ∈ turnRooms h ps, 0 ≤ q.a.val W e ∧ q.a.val W e < 128 ^ q.limbs) ∧ (∀ r ∈ turnRanges h ps, (r.rules 0).At W e) ∧
      let B := both' h ps "within_" [.num 0]; ∀ a ∈ [B.1 * (B.1 - pow2 46), B.2, (both' h ps "span_" [.num 0]).2], a.val W e = 0 := by
  obtain ⟨B, A, T, ⟨lB, lS, lA, lT⟩, ⟨sB, sA, sT⟩, ⟨rB, rA⟩, zero, loud, unit⟩ := (k _ (Ok.tops he ps)).chain
  have up (v : Var) (i) (m : v.name ∈ [2, 3, 26, 182, 183] := by simp [pos]) : ps.map (update e v i) = ps.map e := List.map_congr_left fun u k => update_other fun z => ok u k (z ▸ m)
  have sp : 2 ≤ Reach.spans ∧ Reach.spans ≤ 256 := by rcases Reach.is with p | p <;> omega
  have at' (key ixs) {e'} (m : ps.map e' = ps.map e) : pairAt W e' (both' h ps key ixs) = pairOf h W.weights key (vals e' ixs ++ ps.map e) := by simp [both', m, World.weights, weight]
  have b (u) (m : u ≤ 31) : pairAt W e (both' h ps "within_" [.num u]) = B u := (at' _ _ rfl).trans (lB u m)
  have a0 : pairAt W e (both' h ps "span_" [.num 0]) = A 0 := (at' _ _ rfl).trans (lA 0 (by omega))
  have st : pairAt W e (both' h ps "step_" []) = B 32 := (at' _ _ rfl).trans lS
  have p : e pos ≤ 31 := he _; have s : e anySpan < Reach.spans := by have := he anySpan; simp at this; omega
  have bp : pairAt W e (both' h ps "within_" [.on [pos]]) = B (e pos) := (at' _ _ rfl).trans (by simpa using lB _ p)
  have as : pairAt W e (both' h ps "span_" [.on [anySpan]]) = A (e anySpan) := (at' _ _ rfl).trans (by simpa using lA _ s)
  have b0 := Prod.ext_iff.1 (b 0 (by omega)); have b1 := Prod.ext_iff.1 (b 1 (by omega)); replace a0 := Prod.ext_iff.1 a0; dsimp only at a0 b0 b1
  refine ⟨?_, ?_, by simp only [List.forall_mem_cons, Ex.val_mul, Ex.val_sub, pow2, Ex.val_num, b0, a0]; exact ⟨zero.1, zero.2.1, zero.2.2, nofun⟩⟩
  · simp only [turnRooms, List.forall_mem_append, List.forall_mem_cons (a := Room.mk ..), Ex.val_add, Ex.val_mul, Ex.val_sub, pow2, Ex.val_num, a0, b0, b1]
    refine ⟨⟨⟨⟨⟨loud, unit, nofun⟩, spun_fits (.inl ⟨rfl, rfl⟩) ?_⟩, spun_fits (.inl ⟨rfl, rfl⟩) (by rw [st, b 31 le_rfl, b 1 (by omega), sB])⟩, spun_fits (.inl ⟨rfl, rfl⟩) ?_⟩, spun_fits (.inr ⟨rfl, rfl⟩) ?_⟩
    · have m : e placeBefore ≤ 30 := he _
      rw [b 1 (by omega), at' "within_" [.on [placeBefore]] rfl, pairAt, val_ahead (by simp [pos]; omega) (by simp [pos]), val_ahead (by simp [pos]; omega) (by simp [pos])]
      exact (at' "within_" [.on [pos]] (up ..)).trans (by simpa [add_comm 1, lB _ (Nat.succ_le_succ m), lB _ (Nat.le_succ_of_le m)] using sB _)
    · have m : e spanBefore + 1 < Reach.spans := by have := he spanBefore; simp at this; omega
      rw [st, at' "span_" [.on [spanBefore]] rfl, pairAt, val_ahead (by simp; omega) (by simp), val_ahead (by simp; omega) (by simp)]
      exact (at' "span_" [.on [anySpan]] (up ..)).trans (by simpa [add_comm 1, lA _ m, lA _ (Nat.lt_of_succ_lt m)] using sA _)
    rw [as, bp, ← sT _ _ (by omega), ← lT _ (by omega), at' _ _ rfl]; simp [Ix.val, pos]
  have x := rB _ (p.trans (by omega)); have y := rB 32 le_rfl; have z := rA _ (s.le.trans sp.2)
  rw [← bp] at x; rw [← st] at y; rw [← as] at z
  simp only [Small, both', weight, Ex.val_leaf, abs_le, vals_each, vals_cons, Ix.val_one, List.cons_append, List.nil_append] at x y z
  simp only [turnRanges, List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append, List.nil_append, List.forall_mem_cons, Range.rules, if_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> exact ⟨nofun, nofun, List.forall_mem_singleton.2 (by simp only [vals_each, List.map]; omega)⟩
theorem rooms_free (h ps) (keys : List String) : ∀ q ∈ turnRooms h ps, q.a.free ⊆ q.axes ∧ ∀ x ∈ q.a.names, ¬(x.kind = .cell ∧ x.key ∈ keys) := by
  have f (a b : Ex) : ((a + b).free = a.free ++ b.free ∧ (a * b).free = a.free ++ b.free ∧ (a - b).free = a.free ++ b.free) ∧ (a + b).names = a.names ++ b.names ∧ (a * b).names = a.names ++ b.names ∧ (a - b).names = a.names ++ b.names := by refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rfl
  simp only [turnRooms, spun, List.forall_mem_append, List.forall_mem_cons (a := Room.mk ..), both', ahead, weight, pow2, Ex.free, Ex.names, f, List.flatMap_append]
  simp +contextual [List.subset_def, or_imp, pos, Aff.vars, var, shift, Nemotron.each]
end KL.Menu
