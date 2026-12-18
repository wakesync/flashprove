-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Once.lean: what the exact function's format gives. -/
import KL.Bf16Ends
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Function Spec Ends Nemotron
variable {X : Whole} {w : Tensors} {W : World} {e : Env} {q : Among} {i : ℕ}

theorem numbers_eq (key l) : numbers w i key l = limbed (fun h => w i key (l ++ [h])) / 2 ^ 133 := rfl
theorem _root_.KL.Spec.Among.Holds.number (h : q.Holds w) (he : Ok e) : let x := numbers w q.layer q.key (vals e q.ixs); q.least ≤ x ∧ x ≤ q.most := by
  have := h.range he
  simp only [numbers_eq, le_div_iff₀ (show (0 : ℚ) < 2 ^ 133 by positivity), div_le_iff₀ (show (0 : ℚ) < 2 ^ 133 by positivity)]
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2.1⟩
/-- A rule reads the number's multiple of 2 ^ -unit. -/
theorem counted_val (h : q.Holds W.weights) (he : Ok e) (u : q.unit ≤ 133) : ∃ x : ℤ, numbers W.weights q.layer q.key (vals e q.ixs) = x / 2 ^ q.unit ∧ (q.least * 2 ^ q.unit ≤ x ∧ x ≤ q.most * 2 ^ q.unit) ∧
    (Whole.counted q.layer q.key q.ixs q.unit).val W e ≡ x [ZMOD prime] := by
  obtain ⟨a, b, c⟩ := h.range he
  obtain ⟨x, c⟩ := Int.dvd_of_emod_eq_zero c
  have p : (2 : ℤ) ^ 133 = 2 ^ (133 - q.unit) * 2 ^ q.unit := by rw [← pow_add, Nat.sub_add_cancel u]
  rw [c, p, mul_left_comm, mul_le_mul_iff_right₀ (two_pow_pos _)] at a b
  refine ⟨x, by rw [numbers_eq, c, show (2 : ℚ) ^ 133 = 2 ^ (133 - q.unit) * 2 ^ q.unit by exact_mod_cast p]; push_cast; field_simp, ⟨a, b⟩, .trans (b := ((prime + 1) / 2) ^ 133 * 2 ^ q.unit * limbed fun k => W.weights q.layer q.key (vals e q.ixs ++ [k])) ?_ ?_⟩
  · simp only [Whole.counted, Ex.val_upTo, limbed, mul_sum, Ex.val_mul, Ex.val_num, Ex.val_leaf, vals_append]
    exact Int.ModEq.sum fun k _ => ((Int.mod_modEq ..).mul_right _).trans (by rw [pow_add, ← mul_assoc, mul_comm (_ ^ 133 * _), mul_comm (_ ^ 133), ← mul_assoc]; rfl)
  · rw [c, mul_assoc, ← mul_assoc (2 ^ _), mul_comm (2 ^ q.unit), ← p, ← mul_assoc]
    simpa using (show ((prime + 1) / 2) ^ 133 * 2 ^ 133 ≡ 1 [ZMOD prime] by decide +kernel).mul_right x
/-- Of the bf16 numbers only 0 is a multiple of the prime. -/
theorem _root_.KL.Spec.Among.Holds.zero (h : q.Holds w) (he : Ok e) {x : ℤ} (k : numbers w q.layer q.key (vals e q.ixs) = x / 2 ^ 133) (z : prime ∣ x) : x = 0 := by
  obtain ⟨n, l, -, b⟩ := h e he
  rw [numbers_eq, div_left_inj' (by positivity), Int.cast_inj, limbed, sum_congr rfl fun k m => by rw [b k (mem_range.1 m)],
    sum_eq_single_of_mem ((n / 128 % 256 - 1) / 64) (mem_range.2 (by omega)) fun k _ m => by simp [limbOf, m]] at k
  rw [← k] at z ⊢
  rw [zero_of_small ((IsCoprime.pow_right (⟨1, (1 - prime) / 2, by decide +kernel⟩ : IsCoprime prime 2)).dvd_of_dvd_mul_left z) ((abs_limbOf l _).trans (by decide)), mul_zero]
/-- Of the bf16 numbers only 1 is 1 modulo the prime. -/
theorem _root_.KL.Spec.Among.Holds.one {q : Among} (h : q.Holds w) (he : Ok e) {x : ℤ} (k : numbers w q.layer q.key (vals e q.ixs) = x / 2 ^ 133) (z : prime ∣ x - 2 ^ 133) : x = 2 ^ 133 := by
  obtain ⟨n, l, -, b⟩ := h e he
  rw [numbers_eq, div_left_inj' (by positivity), Int.cast_inj, Spec.limbed, sum_congr rfl fun k m => by rw [b k (mem_range.1 m)],
    sum_eq_single_of_mem ((n / 128 % 256 - 1) / 64) (mem_range.2 (by omega)) fun k _ m => by simp [limbOf, m], limbOf, if_pos rfl, mul_left_comm, ← pow_add, Nat.div_add_mod] at k
  obtain ⟨m, a, lt⟩ : ∃ m : ℤ, (-1) ^ (n / 2 ^ 15) * (n % 2 ^ 15 - 128 * (n / 128 % 256 - 1 : ℕ)) = m ∧ |m| < 256 := ⟨_, rfl, by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_lt]; omega⟩
  have : n / 128 % 256 - 1 < 255 := by omega
  rw [a] at k; subst k; generalize n / 128 % 256 - 1 = s at *
  have y := (show ∀ s < 255, let r := 2 ^ 133 * ((prime + 1) / 2) ^ s % prime; prime ∣ r * 2 ^ s - 2 ^ 133 ∧ 0 ≤ r ∧ r + 256 < prime ∧ (r < 256 → r * 2 ^ s = 2 ^ 133) by decide +kernel) s this
  generalize _ % prime = r at y
  have d := (IsCoprime.pow_right (n := s) (⟨1, (1 - prime) / 2, by decide +kernel⟩ : IsCoprime prime 2)).dvd_of_dvd_mul_right (show prime ∣ (m - r) * 2 ^ s by rw [sub_mul, ← sub_sub_sub_cancel_right _ _ (2 ^ 133)]; exact z.sub y.1)
  rw [abs_lt] at lt
  obtain rfl : m = r := by have := zero_of_small d (by rw [abs_lt]; omega); omega
  exact y.2.2.2 lt.2
theorem halves_val {key ixs u} (h : Among.Holds ⟨i, key, ixs, -2, 2, u⟩ W.weights) (hu : u ≤ 117) (he : Ok e) {v : Var} (m : v.top = 1) {y : ℤ} (hy : |y| ≤ 2 ^ 120) (z : prime ∣ (Ex.sum v (Whole.counted i key ixs u)).val W e - y) :
    numbers W.weights i key (vals (update e v 0) ixs) + numbers W.weights i key (vals (update e v 1) ixs) = y / 2 ^ u := by
  obtain ⟨a, a1, a2, a3⟩ := counted_val h (he.update (v := v) (Nat.zero_le _)) (by simp only; omega)
  obtain ⟨b, b1, b2, b3⟩ := counted_val h (he.update (v := v) m.ge) (by simp only; omega)
  rw [Ex.val_sum, m, sum_range_succ, sum_range_one] at z
  have := two_pow_le hu; rw [abs_le] at hy; simp only at a1 a2 b1 b2
  have := zero_of_le (Int.modEq_zero_iff_dvd.1 (((a3.add b3).sub_right y).symm.trans (Int.modEq_zero_iff_dvd.2 z))) (by omega) (by omega)
  rw [a1, b1, show y = a + b by omega]; push_cast; ring

namespace Whole.Format
variable (F : X.Format w)
include F
theorem word (hi : i < X.Z.layers) {s} (m : s ∈ words X.Z i) : (X.among i s).Holds w := F.1 _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem m⟩))
theorem layer (hi : i < X.Z.layers) {s} (m : s ∈ shapes X.Z i) : (X.among i s).Holds w := F.word hi (List.mem_append_left _ m)
theorem further (hi : i < X.Z.layers) (bound : X.Z.bound) {s} (m : s ∈ farShapes X.Z) : (X.among i s).Holds w := F.word hi (List.mem_append_right _ (by rwa [if_pos bound]))
/-- The rules of a bound frame. -/
theorem bound_rules (hi : i < X.Z.layers) (bound : X.Z.bound) : ∃ W : World, W.weights = w ∧ ∀ e, Ok e → (∀ x ∈ X.hearing i, prime ∣ x.val W e) ∧ ∀ x ∈ X.pins i, prime ∣ x.val W e := by
  obtain ⟨-, W, -, rfl, R⟩ := F
  refine ⟨W, rfl, fun e o => List.forall_mem_append.1 fun x m => (((R.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hi))))).of_all (.tail _ (.tail _ (.tail _ (.head _))))) _ o).zero _ ?_⟩
  rwa [if_pos bound]
theorem last {s} (m : s ∈ lastShapes X.Z ++ X.endShapes) : (X.among 0 s).Holds w := F.1 _ (List.mem_append_right _ (List.mem_map_of_mem m))
theorem unused : numbers w 0 "head/unused" [0] = 0 ∧ ∀ v < X.ends.lines, numbers w 0 "head/unused" [v] = 0 ∨ numbers w 0 "head/unused" [v] = 1 ∧ ∀ c < X.Z.width, numbers w 0 "head/lines" [v, c] = 0 := by
  have U : Among.Holds ⟨0, "head/unused", each [X.ends.word], 0, 1, 0⟩ w := F.last (s := (_, _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have H : Among.Holds { layer := 0, key := "head/lines", ixs := each [X.ends.word, X.Z.d] } w := F.last (s := (_, _)) (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨-, W, -, rfl, R⟩ := F
  replace R := R.of_all (.head _)
  refine ⟨?_, fun v hv => ?_⟩
  · obtain ⟨x, a, b, c⟩ := counted_val U ok_zero (by simp)
    have z := ((Int.modEq_zero_iff_dvd.2 ((R _ ok_zero).zero _ (.tail _ (.head _)))).symm.trans c).dvd
    rw [show x = 0 by have := zero_of_le z (by simp at b; omega) (by simp at b; omega); omega] at a; simpa using a
  have o := ok_zero.update (v := X.ends.word) (Nat.le_sub_one_of_lt hv)
  obtain ⟨x, a, b, -⟩ := counted_val U o (by simp)
  simp at a b
  refine (show x = 0 ∨ x = 1 by omega).imp (by simp +contextual [a]) fun k => ⟨by simp [a, k], fun c hc => ?_⟩
  have o := o.update (v := X.Z.d) (Nat.le_sub_one_of_lt hc)
  obtain ⟨y, a', -, c'⟩ := counted_val U o (by simp)
  obtain ⟨z, d, -, d'⟩ := counted_val H o le_rfl
  obtain rfl : 1 = y := by simp [a, k] at a'; exact_mod_cast a'
  have := H.zero o d (by simpa using ((Int.modEq_zero_iff_dvd.2 ((R _ o).zero _ (.tail _ (.tail _ (.head _))))).symm.trans (c'.mul d')).dvd)
  simpa [this] using d
omit F in
theorem norm_of {key} (ok : X.Z.width < 2 ^ 14) (h : Among.Holds ⟨i, key, each [number, piece], 0, X.Z.width, 64⟩ W.weights) (R : (X.normOnce i key).Hold W) : let N k := ∑ j ∈ range 4, numbers W.weights i key [k, j]
    1 ≤ N 0 ∧ N 0 ≤ 1 + (X.Z.width - 1 : ℕ) ∧ 1 / 2 ^ 64 ≤ N 1 ∧ N 1 ≤ 1 / 2 ^ 64 + (X.Z.width - 1 : ℕ) := by
  have l : (((X.Z.width - 1) * 2 ^ 64).size + 6) / 7 ≤ 17 := by have := Nat.size_le.2 (show (X.Z.width - 1) * 2 ^ 64 < 2 ^ 80 by omega); omega
  have p (k) (hk : k ≤ 1) : ∃ y : ℤ, ∑ j ∈ range 4, numbers W.weights i key [k, j] = y / 2 ^ 64 ∧ let z := y - if k = 0 then 2 ^ 64 else 1; 0 ≤ z ∧ z ≤ (X.Z.width - 1 : ℕ) * 2 ^ 64 := by
    have o := ok_zero.update (v := number) hk
    choose! x a b c using fun j (hj : j ∈ range 4) => counted_val h (o.update (v := piece) (Nat.le_of_lt_succ (mem_range.1 hj))) (by simp)
    obtain ⟨u, u0, u1, u2⟩ := room_spelled (R.of_all (.head _)) (by simp) l o
    obtain ⟨v, v0, v1, v2⟩ := room_spelled (R.of_all (.tail _ (.head _))) (by simp) l o
    have s := (Int.ModEq.sum c).dvd; have t := abs_le.1 (abs_sum_le (n := 4) (f := x) (A := 2 ^ 80) fun j m => by have := b j (mem_range.2 m); simp only [abs_le] at *; omega)
    simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_sum, Ex.val_tie, val_var, val_num, update_self, piece_top, Nat.reduceAdd] at u2 v2 s
    have := zero_of_le (u2.add s) (by omega) (by omega); have := zero_of_le (v2.sub s) (by omega) (by omega)
    exact ⟨∑ j ∈ range 4, x j, by push_cast; rw [sum_div]; exact sum_congr rfl fun j m => by simpa using a j m, by omega⟩
  obtain ⟨y, a, b⟩ := p 0 zero_le_one
  obtain ⟨z, c, d⟩ := p 1 le_rfl
  simp only [a, c, if_true, one_ne_zero, if_false, ← Int.cast_le (R := ℚ)] at b d ⊢; push_cast at b d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [b.1, b.2, d.1, d.2]
/-- A norm's width lies from 1 to the frame's, and its epsilon is positive. -/
theorem norms (ok : X.Z.width < 2 ^ 14) {key} (h : i < X.Z.layers ∧ (key = "numbers1" ∨ key = "numbers2") ∨ i = 0 ∧ key = "last/numbers") : let N k := ∑ j ∈ range 4, numbers w i key [k, j]
    1 ≤ N 0 ∧ N 0 ≤ 1 + (X.Z.width - 1 : ℕ) ∧ 1 / 2 ^ 64 ≤ N 1 ∧ N 1 ≤ 1 / 2 ^ 64 + (X.Z.width - 1 : ℕ) := by
  obtain ⟨-, W, -, rfl, R⟩ := id F
  have p (h : i < X.Z.layers) : (X.layerOnce i).Hold W := R.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 h))))
  rcases h with ⟨h, rfl | rfl⟩ | ⟨rfl, rfl⟩
  exacts [norm_of ok (F.layer h (s := ("numbers1", _)) (by simp [shapes, each])) ((p h).of_all (.head _)), norm_of ok (F.layer h (s := ("numbers2", _)) (by simp [shapes, each])) ((p h).of_all (.tail _ (.head _))),
    norm_of ok (F.last (.head _)) (R.of_all (by simp))]
/-- Each head has one source. -/
theorem sources (hi : i < X.Z.layers) (ok : 0 < X.Z.sources ∧ X.Z.sources < 2 ^ 100) {h} (hh : h < X.Z.heads) : ∃ g < X.Z.sources, ∀ k < X.Z.sources, numbers w i "sources" [h, k] = if k = g then 1 else 0 := by
  have U : Among.Holds ⟨i, "sources", each [X.Z.head, X.Z.source], 0, 1, 0⟩ w := F.layer hi (s := ("sources", _)) (by simp [shapes, each])
  obtain ⟨-, W, -, rfl, R⟩ := F
  have o := ok_zero.update (v := X.Z.head) (Nat.le_sub_one_of_lt hh)
  have z := (((R.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hi))))).of_all (.tail _ (.tail _ (.head _)))) _ o).zero _ (.head _)
  choose! x a b c using fun k (hk : k ∈ range X.Z.sources) => counted_val U (o.update (v := X.Z.source) (Nat.le_sub_one_of_lt (mem_range.1 hk))) (by simp)
  have B : Bits x X.Z.sources := fun k m => by have := b k (mem_range.2 m); simp only at this; omega
  rw [Ex.val_sub, Ex.val_sum, Frame.source_top, Nat.sub_add_cancel ok.1, Ex.val_one] at z
  have := B.sum; have := zero_of_le (z.add (Int.ModEq.sum c).dvd) (by simp only; omega) (by simp only; omega)
  obtain ⟨g, m, k⟩ := B.one_hot (by simp only at this; omega)
  exact ⟨g, m, fun j l => by simpa [k j l] using a j (mem_range.2 l)⟩
/-- **A head hears its own source or none, and a head that hears none has no lines in o.** -/
theorem heard (hi : i < X.Z.layers) (bound : X.Z.bound) (ok : 0 < X.Z.sources ∧ X.Z.sources < 2 ^ 100) {h} (hh : h < X.Z.heads) : let N := numbers w i
    (∀ k < X.Z.sources, N "heard" [h, k] = N "sources" [h, k]) ∨ (∀ k < X.Z.sources, N "heard" [h, k] = 0) ∧ ∀ d < X.Z.width, ∀ c < 128, N "o" [d, h, c] = 0 := by
  have U : Among.Holds ⟨i, "heard", each [X.Z.head, X.Z.source], 0, 1, 0⟩ w := F.further hi bound (s := ("heard", _)) (by simp [farShapes, each])
  have S : Among.Holds ⟨i, "sources", each [X.Z.head, X.Z.source], 0, 1, 0⟩ w := F.layer hi (s := ("sources", _)) (by simp [shapes, each])
  have O : Among.Holds { layer := i, key := "o", ixs := .on [X.Z.d] :: channel X.Z.head } w := F.layer hi (s := ("o", _)) (by simp [shapes, each])
  obtain ⟨g, hg, one⟩ := F.sources hi ok hh
  obtain ⟨W, rfl, R⟩ := F.bound_rules hi bound
  have o := ok_zero.update (v := X.Z.head) (Nat.le_sub_one_of_lt hh)
  have at' {e} (o : Ok e) (k) (hk : k < X.Z.sources) := o.update (v := X.Z.source) (Nat.le_sub_one_of_lt hk)
  have only (k) (hk : k < X.Z.sources) : numbers W.weights i "heard" [h, k] = 0 ∨ k = g ∧ numbers W.weights i "heard" [h, k] = 1 := by
    obtain ⟨x, a, b, c⟩ := counted_val U (at' o k hk) (by simp)
    obtain ⟨y, a', -, c'⟩ := counted_val S (at' o k hk) (by simp)
    have z := (R _ (at' o k hk)).1 _ (.head _)
    simp at a b a'
    refine (show x = 0 ∨ x = 1 by omega).imp (by simp +contextual [a]) fun u => ⟨by_contra fun n => ?_, by simp [a, u]⟩
    obtain rfl : 0 = y := by rw [one k hk, if_neg n] at a'; exact_mod_cast a'
    subst u; simp only [Ex.val_mul, Ex.val_sub, Ex.val_one] at z
    exact absurd ((Int.modEq_zero_iff_dvd.2 z).symm.trans (c.mul (c'.sub_left 1))).dvd (by decide +kernel)
  rcases only g hg with z | ⟨-, z⟩; swap
  · exact .inl fun k hk => by rw [one k hk]; split_ifs with u; exacts [u ▸ z, (only k hk).resolve_right (u ·.1)]
  have none (k) (hk : k < X.Z.sources) : numbers W.weights i "heard" [h, k] = 0 := (only k hk).elim id fun u => u.1 ▸ z
  refine .inr ⟨none, fun d hd c hc => ?_⟩
  have p := ((o.update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)).update (v := pair) (i := c / 2) (by simp; omega)).update (v := side) (i := c % 2) (by simp; omega)
  have z := (R _ p).1 _ (.tail _ (.head _))
  obtain ⟨y, a, -, b⟩ := counted_val O p le_rfl
  simp only [Ex.val_mul, Ex.val_sub, Ex.val_one, Ex.val_sum, Frame.source_top, Nat.sub_add_cancel ok.1] at z
  have s := Int.ModEq.sum (n := prime) (s := range X.Z.sources) (g := fun _ => 0) fun k m => by
    obtain ⟨x, a, -, c⟩ := counted_val U (at' p k (mem_range.1 m)) (by simp)
    obtain rfl : 0 = x := by simp [none k (mem_range.1 m)] at a; exact_mod_cast a
    exact c
  have := O.zero p a (by simpa using ((Int.modEq_zero_iff_dvd.2 z).symm.trans ((s.sub_left 1).mul b)).dvd)
  simpa [this, channel, Nat.div_add_mod] using a
theorem still (hi : i < X.Z.layers) (bound : X.Z.bound) (far : X.Z.isFar i) {t c j} (ht : t < X.Z.turns) (hc : c < 64) (m : j ≤ 1) : let N := numbers w i
    N "turn_q" [t, c, j, 0] + N "turn_q" [t, c, j, 1] = (if j = 0 then 66856 / 2 ^ 16 else 0) ∧ ∀ l ≤ 1, N "turn_k" [t, c, j, l] = if j = 0 ∧ l = 0 then 1 else 0 := by
  have n : ¬X.fixed i := (·.2 ⟨bound, far⟩)
  have q : Among.Holds ⟨i, "turn_q", each [X.Z.turn, pair, trig, half], -2, 2, 117⟩ w := by have := F.layer hi (s := ("turn_q", each [X.Z.turn, pair, trig, half])) (by simp [shapes]); simpa [among, turnSet, if_neg n, bound] using this
  have k : Among.Holds ⟨i, "turn_k", each [X.Z.turn, pair, trig, half], -7, 7, 133⟩ w := by have := F.layer hi (s := ("turn_k", each [X.Z.turn, pair, trig, half])) (by simp [shapes]); simpa [among, turnSet, if_neg n, bound] using this
  obtain ⟨W, rfl, R⟩ := F.bound_rules hi bound
  have z {e} (o : Ok e) := (R e o).2
  simp only [pins, eq_true far, if_true, List.forall_mem_cons, Ex.val_sub, Ex.val_num, Ex.val_mul] at z
  have o := ((ok_zero.update (v := X.Z.turn) (Nat.le_sub_one_of_lt ht)).update (v := pair) (Nat.le_of_lt_succ hc)).update (v := trig) m
  refine ⟨?_, fun l m' => ?_⟩
  · have := halves_val q le_rfl o rfl (by simp only [Ex.val_tie]; split_ifs <;> norm_num) (z o).2.2.1
    simp at this; rw [this]; split_ifs <;> norm_num
  replace o := o.update (v := half) m'; have y := (z o).2.2.2.1
  obtain ⟨x, a, -, c⟩ := counted_val k o le_rfl
  replace y := Int.modEq_zero_iff_dvd.1 ((c.sub_right _).symm.trans (Int.modEq_zero_iff_dvd.2 y))
  split_ifs with u
  · rw [k.one o a (by simp only [u] at y; simp at y; exact (Int.ModEq.dvd ((Int.mod_modEq ..).symm.trans (Int.modEq_iff_dvd.2 y)))), Int.cast_pow, Int.cast_ofNat, div_self (by positivity)] at a; simpa using a
  · rw [k.zero o a (by rcases not_and_or.1 u with u | u <;> simpa [u] using y)] at a; simpa using a
/-- **The format fixes the far layers, the heats and the far layers' turns.** -/
theorem pinned (hi : i < X.Z.layers) (bound : X.Z.bound) : let N := numbers w i
    (N "far" [0, 0] = 1 ↔ X.Z.isFar i) ∧ (∀ k ≤ 16, N "heat" [k, 0] + N "heat" [k, 1] = if X.Z.isFar i then (X.Z.heat k / 2 ^ 16 : ℚ) else 1) ∧
    (X.Z.isFar i → ∀ t < X.Z.turns, ∀ c < 128, ∀ a, turned (N "turn_q") t a c = 66856 / 2 ^ 16 * a c ∧ turned (N "turn_k") t a c = a c) := by
  have f : Among.Holds ⟨i, "far", each [number, piece], 0, 1, 0⟩ w := F.further hi bound (s := ("far", _)) (by simp [farShapes, each])
  have h : Among.Holds ⟨i, "heat", each [warmth, portion], -2, 2, 16⟩ w := F.further hi bound (s := ("heat", _)) (by simp [farShapes, each])
  refine and_assoc.1 ⟨?_, fun far t ht c hc a => ?_⟩; swap
  · have u {j} := F.still hi bound far (c := c / 2) (j := j) ht (by omega)
    simp only [turned, (u zero_le_one).1, (u le_rfl).1, (u zero_le_one).2, (u le_rfl).2, zero_le_one, le_rfl]; constructor <;> split_ifs <;> simp at * <;> ring
  obtain ⟨W, rfl, R⟩ := F.bound_rules hi bound
  have z {e} (o : Ok e) := (R e o).2
  obtain ⟨x, a, b, c⟩ := counted_val f ok_zero (by simp)
  have hot {n} (m : n ≤ 16) := ok_zero.update (v := warmth) (i := n) (by simp; omega)
  simp at a b; unfold pins at z
  obtain far | far := (em (X.Z.isFar i)).imp eq_true eq_false <;> simp only [far, if_true, if_false, List.forall_mem_cons, Ex.val_sub, Ex.val_one, Ex.val_num, Ex.val_mul, iff_true, iff_false] at z ⊢; swap
  · have := zero_of_le (Int.modEq_zero_iff_dvd.1 (c.symm.trans (Int.modEq_zero_iff_dvd.2 (z ok_zero).1))) (by omega) (by omega)
    exact ⟨by simp [a, this], fun n m => by have := halves_val h (by omega) (hot m) rfl (by norm_num) (z (hot m)).2.1; norm_num at this; simpa using this⟩
  have := zero_of_le (Int.modEq_zero_iff_dvd.1 ((c.sub_right 1).symm.trans (Int.modEq_zero_iff_dvd.2 (z ok_zero).1))) (by omega) (by omega)
  refine ⟨by simp [a, show x = 1 by omega], fun n m => ?_⟩
  · have y := (z (hot m)).2.1; have m' := mem_range.2 (Nat.lt_succ_of_le m)
    simp only [Ex.val_upTo (n := 17), Ex.val_mul, Ex.val_num, Ex.val_tie, val_var, val_num, update_self, ite_mul, one_mul, zero_mul, sum_ite_eq, if_pos m'] at y
    simpa using halves_val h (by omega) (hot m) rfl (by obtain ⟨y, e, -, l⟩ := heat_even (X.Z.late 1) n; rw [Frame.heat, e, abs_le]; omega) y
end Whole.Format

theorem inverseRoot_le {n total : ℚ} (hn : 0 ≤ n) (ht : 0 ≤ total) : inverseRoot n total ^ 2 * total ≤ n := by
  rcases ht.eq_or_lt with rfl | ht; · simpa
  have p : 0 ≤ ⌊2 ^ 296 * n / total⌋ := Int.floor_nonneg.2 (by positivity)
  have q := (le_div_iff₀ ht).1 (Int.floor_le (2 ^ 296 * n / total))
  simp only [inverseRoot]
  lift ⌊2 ^ 296 * n / total⌋ to ℕ using p with m
  have r : ((m.sqrt / 2 ^ (m.sqrt.size - 14) * 2 ^ (m.sqrt.size - 14) : ℕ) : ℚ) ^ 2 ≤ m := by exact_mod_cast (Nat.pow_le_pow_left (Nat.div_mul_le_self ..) 2).trans (Nat.sqrt_le' m)
  rw [Int.toNat_natCast, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right r ht.le; push_cast at q; linarith
/-- A line on a normed row is under 2 ^ 270. -/
theorem normed_le {Z : Frame} {N gain u : List ℕ → ℚ} {x l} {A : ℚ} (hN : 0 ≤ ∑ j ∈ range 4, N [0, j] ∧ ∑ j ∈ range 4, N [0, j] ≤ Z.width ∧ 0 ≤ ∑ j ∈ range 4, N [1, j])
    (hA : 0 ≤ A) (h : ∀ d < Z.width, |gain [d] * u (l ++ [d])| ≤ A) : |line Z.width (normed Z N gain x) u l| ≤ Z.width * A := by
  have s := sum_nonneg (s := range Z.width) fun d _ => mul_self_nonneg (x d)
  have r := inverseRoot_le hN.1 (add_nonneg s hN.2.2); rw [← factor, mul_add] at r
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  simp only [line, normed, mul_assoc (_ * _)]
  refine (sum_mul_sq_le_sq_mul_sq ..).trans ((mul_le_mul (b := (Z.width : ℚ)) ?_ (sum_le_card_nsmul _ _ (A ^ 2) fun d m => sq_le_sq' (abs_le.1 (h d (mem_range.1 m))).1 (abs_le.1 (h d (mem_range.1 m))).2)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by rw [card_range, nsmul_eq_mul]; ring))
  simp only [mul_pow, ← sum_mul, sq (x _)]; linarith [mul_nonneg (sq_nonneg (factor Z N x)) hN.2.2, hN.2.1]
theorem Whole.Format.head (F : X.Format w) (ok : X.Z.ok X.B) (tokens) {v} (hv : v < X.ends.lines) : |line X.Z.width (X.seen w tokens X.Z.layers) (numbers w 0 "head/lines") [v]| ≤ 2 ^ 270 := by
  have n := F.norms ok.2.1 (.inr ⟨rfl, rfl⟩); have := ok.1; have : (X.Z.width : ℚ) ≤ 2 ^ 14 := by exact_mod_cast ok.2.1.le
  rw [Whole.seen]
  rw [probed, if_neg (lt_irrefl _)]
  refine (normed_le (A := 2 ^ 128 * 2 ^ 128) ⟨zero_le_one.trans n.1, n.2.1.trans (by norm_cast; omega), le_trans (by positivity) n.2.2.1⟩ (by positivity) fun d hd => ?_).trans (by linarith)
  have o := (ok_zero.update (v := X.ends.word) (Nat.le_sub_one_of_lt hv)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)
  have a := (F.last (.tail _ (.head _))).number o; have b := (F.last (.tail _ (.tail _ (.tail _ (.head _))))).number o
  simp [Whole.among] at a b
  rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by simp; linarith, by simp; linarith⟩) (abs_nonneg _) (by positivity)
end KL.Bf16
