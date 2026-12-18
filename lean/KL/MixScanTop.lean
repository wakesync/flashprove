-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanTop.lean: the state-space mixer pays a part's debts. -/
import KL.MixScanFill
import KL.SpecOnceFill
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix.Scan
open Finset Function Spec Nemotron Dy
open _root_.KL.Bf16.Whole (counted)
variable {K : Scan} {Z : Frame} {B : Batch} {i : ℕ} (ok : K.ok)

theorem fill_number (key vs n) (v : Var) (m : v ∈ vs) (x : ℕ → ℤ) (h : ∀ k, 0 ≤ x k ∧ x k < 128 ^ n) : Fills (KeyedAt i [key]) fun W => ∀ a : Ex, (∀ e, Ok e → prime ∣ a.val W e - x (e v)) → (room ⟨.cell, i, key⟩ vs n a).Hold W :=
  (fill_limbs key vs n (fun e => x (e v)) (fun _ _ k => congrArg x (k v m)) fun _ _ => h _).imp fun _ p _ q e he => ⟨List.forall_mem_singleton.2 (by rw [Ex.val_sub, p.2 e he]; exact q e he), nofun, List.forall_mem_singleton.2 (p.1 _)⟩
include ok
theorem wide : 0 < K.frame.width ∧ K.frame.width < 2 ^ 14 ∧ K.groups * K.frame.width < 2 ^ 14 := by
  obtain ⟨g, m, h, l⟩ := of_decide_eq_true ok; have := Nat.le_mul_of_pos_left K.members g; simp only [frame, ← mul_assoc]; omega
/-- **The rules force the update.** -/
theorem forced : (K.part Z).Forced Z B "norm1" "numbers1" where
  tabs _ _ := List.forall_mem_cons.2 ⟨Site.coded_one (by listed) (by decide +kernel), List.forall_mem_singleton.2 (Site.coded_one (by listed) (by decide +kernel))⟩
  plates := List.forall_mem_cons.2 ⟨by exact (single_one (X' := 0) (by listed) (by decide +kernel) (absurd · (by decide))).wide, List.forall_mem_cons.2
    ⟨by exact Plate.One.wide (double_one (by listed) (by listed) rfl (.inr ⟨rfl, .head _⟩) (by decide +kernel)), List.forall_mem_singleton.2 (by exact Plate.One.wide (double_one (by listed) (by listed) rfl (.inr ⟨rfl, .head _⟩) (by decide +kernel)))⟩⟩
  forces := fun _ _ _ _ _ _ _ _ _ _ _ C R st hx _ H => Rows.out_val ⟨C, ok, st, hx⟩ le_rfl H fun _ => R.of_all
  fits := by
    rintro _ i w sets ⟨W, -, rfl, R⟩ same
    have m : ("scan_numbers", each [number, piece]) ∈ K.shapes Z ∧ ("scan_rate", each (K.heads' ++ [piece])) ∈ K.shapes Z := by simp [shapes]
    have n := Bf16.Whole.Format.norm_of (X := K.near) (wide ok).2.1 (sets _ (List.mem_map_of_mem m.1)) (R.of_all (.head _))
    have u (k) (l : k ≤ 1) : ∑ j ∈ range 4, w "scan_numbers" [k, j] = ∑ j ∈ range 4, numbers W.weights i "scan_numbers" [k, j] := sum_congr rfl fun j g => by
      simpa using same _ m.1 _ ((ok_zero.update (v := number) l).update (v := piece) (Nat.le_of_lt_succ (mem_range.1 g)))
    refine ⟨?_, fun g hg h hh => ?_⟩
    · simp only [near, Nat.cast_sub (wide ok).1, u 0 zero_le_one, u 1 le_rfl] at n ⊢; exact ⟨⟨n.1, by norm_num at n; linarith [n.2.1]⟩, n.2.2.1, by norm_num at n; linarith [n.2.2.2]⟩
    have o := (ok_zero.update (v := K.group) (Nat.le_sub_one_of_lt hg)).update (v := K.member) (Nat.le_sub_one_of_lt hh)
    have q : Among.Holds ⟨i, "scan_rate", each (K.heads' ++ [piece]), -128, 128, 20⟩ W.weights := sets _ (List.mem_map_of_mem m.2)
    choose! x a b c using fun j (hj : j ∈ range 4) => counted_val q (o.update (v := piece) (Nat.le_of_lt_succ (mem_range.1 hj))) (by simp)
    obtain ⟨u, u0, u1, u2⟩ := room_spelled (R.of_all (.tail _ (.head _))) (by simp [heads']) (by omega) o
    obtain ⟨v, v0, v1, v2⟩ := room_spelled (R.of_all (.tail _ (.tail _ (.head _)))) (by simp [heads']) (by omega) o
    have s := (Int.ModEq.sum c).dvd; have t := abs_le.1 (abs_sum_le (n := 4) (f := x) (A := 2 ^ 27) fun j m => by have := b j (mem_range.2 m); simp only [abs_le] at *; omega)
    simp only [Ex.val_sub, Ex.val_add, Ex.val_num, Ex.val_sum, piece_top, Nat.reduceAdd] at u2 v2 s
    have := zero_of_le (u2.add s) (by omega) (by omega); have := zero_of_le (v2.sub s) (by omega) (by omega)
    refine ⟨∑ j ∈ range 4, x j, ?_, abs_le.2 (by omega)⟩
    push_cast; rw [rate, sum_mul]
    exact sum_congr rfl fun j g => (eq_div_iff (by positivity)).1 (by simpa [heads'] using (same _ m.2 _ (o.update (v := piece) (Nat.le_of_lt_succ (mem_range.1 g)))).trans (a j g))
theorem blank_fits {W} (l : Ends.Lies ((K.part Z).blank i) W) : (∀ q ∈ (K.part Z).sets i, q.Holds W.weights) ∧ Fills (KeyedAt i (K.part Z).onceKeys) fun V => V.weights = W.weights → (K.once i).Hold V := by
  have z (q) (m : q ∈ (K.shapes Z).dropLast) : W.weights i q.1 = 0 := l.zero (.tail _ (List.mem_map.2 ⟨q, m, rfl⟩)) (List.Nodup.of_map Var.name (by
    clear l; revert q; simp [shapes, matrices, channels, sides, heads', each]))
  have mb : 0 < K.members ∧ K.members < 256 := by obtain ⟨g, m, h, l⟩ := of_decide_eq_true ok; have := Nat.le_mul_of_pos_left K.members g; omega
  let word (m n p : ℕ) := if p = 0 then 128 * ((if n = 0 then 132 else 112) + m.log2) + m * 128 / 2 ^ m.log2 else 0
  have y₁ : ∀ m < 256, 0 < m → ∀ n ≤ 1, ∀ p ≤ 3, word m n p < 2 ^ 16 ∧ Among.has ⟨0, "", [], 0, (m * 64 : ℕ), 64⟩ (word m n p) := by decide +kernel
  have y₂ : ∀ m < 256, 0 < m → ∀ n ≤ 1, ∀ p ≤ 3, ∀ k < 4, limbOf (word m n p) k = (if p = 0 then m * ((if k = 2 ∧ n = 0 then 2 ^ 11 else 0) + if k = 1 ∧ n = 1 then 2 ^ 55 else 0) else 0 : ℕ) := by decide +kernel
  have y (e) (he : Ok e) := and_assoc.1 (And.intro (y₁ _ mb.2 mb.1 (e number) (he number) (e piece) (he piece)) (y₂ _ mb.2 mb.1 (e number) (he number) (e piece) (he piece)))
  have n (e) (he : Ok e) (k) (hk : k < 4) : W.weights i "scan_numbers" [e number, e piece, k] = limbOf (word K.members (e number) (e piece)) k := by
    have := l.at (.head _) (fun e => by simp; split_ifs <;> rw [abs_le] <;> omega) (he.update (v := Axis.limb 4) (Nat.le_of_lt_succ hk))
    simp at this; rw [World.weights, this, (y e he).2.2 k hk]; simp [ite_and]
  have := (wide ok).1
  refine ⟨List.forall_mem_map.2 ((List.forall_mem_append (l₁ := (K.shapes Z).dropLast) (l₂ := [("scan_numbers", each [number, piece])])).2 ⟨fun q m e _ => ⟨0, by norm_num, ?_, by simp [z q m, limbOf]⟩,
    List.forall_mem_singleton.2 fun e he => ⟨word K.members (e number) (e piece), (y e he).1, (y e he).2.1, by simpa using n e he⟩⟩), ?_⟩
  · simp only [Among.has, show Spec.limbed (limbOf 0) = 0 by decide +kernel, part]; split_ifs <;> simp
  let most : ℕ := (K.frame.width - 1) * 2 ^ 64
  have lt (x : ℕ) : (x : ℤ) < 128 ^ ((x.size + 6) / 7) := by
    have := (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right two_pos (show _ ≤ 7 * ((x.size + 6) / 7) by omega)); rw [pow_mul] at this; exact_mod_cast this
  have big : 64 ≤ K.frame.width := by simp only [frame] at *; omega
  let low (k : ℕ) : ℤ := if k = 0 then K.members * 2 ^ 70 - 2 ^ 64 else K.members * 2 ^ 50 - 1
  have lo (k) : 0 ≤ low k ∧ low k ≤ most := by simp only [low, most, frame]; split <;> omega
  refine ((fill_number _ [K.near.B.card, number] ((most.size + 6) / 7) number (by simp) low fun k => ⟨(lo k).1, (lo k).2.trans_lt (lt _)⟩).appendAt
    ((fill_number _ [K.near.B.card, number] ((most.size + 6) / 7) number (by simp) (most - low ·) fun k => by have := lo k; have := lt most; omega).appendAt
    ((fill_number _ K.heads' 5 K.group (.head _) (fun _ => 2 ^ 27) (by norm_num)).appendAt ((fill_number _ K.heads' 5 K.group (.head _) (fun _ => 2 ^ 27) (by norm_num)).appendAt
    (fill_number _ [K.near.B.card, which] (((K.frame.width * 2 ^ 84).size + 6) / 7) which (by simp) (if · = 0 then K.members * 2 ^ 70 else 0) fun k => by have := lt (K.frame.width * 2 ^ 84); simp only [frame] at *; split <;> omega))))).imp fun V ⟨p1, p2, p3, p4, p5⟩ same => ?_
  have r : V ⟨.weight, i, "scan_rate"⟩ = 0 := (congrFun₂ same ..).trans (z (_, _) (List.mem_of_getElem? (i := 12) rfl))
  have a (e) (he : Ok e) : prime ∣ (Ex.sum piece (counted i "scan_numbers" (each [number, piece]) 64) - (.num (2 ^ 64) * Ends.Model.is number 0 + Ends.Model.is number 1)).val V e - low (e number) := by
    have : e number ≤ 1 := he number
    rw [Ex.val_sub, Ex.val_sum, sum_congr rfl (g := fun j => ∑ k ∈ range 4, 2 ^ (64 * k + 64) * ((prime + 1) / 2) ^ 133 % prime * limbOf (word K.members (e number) j) k) fun j hj => by
      rw [counted, Ex.val_upTo]; exact sum_congr rfl fun k hk => by
        have := n _ (he.update (Nat.le_of_lt_succ (mem_range.1 hj))) k (mem_range.1 hk); rw [← same] at this; rw [Ex.val_mul, Ex.val_num]; congr 1; simpa [World.weights] using this]
    simp only [Ends.Model.is, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_tie, val_var, val_num]
    simp only [low]; obtain ⟨a, b⟩ := mb; generalize e number = n, K.members = m at *; clear * - this a b; interval_cases n <;> revert a <;> revert m <;> decide +kernel
  refine .all (List.forall_mem_cons.2 ⟨.all (List.forall_mem_cons.2 ⟨p1 _ a, List.forall_mem_singleton.2 (p2 _ fun e he => ?_)⟩),
    List.forall_mem_cons.2 ⟨p3 _ (by simp [counted, r]), List.forall_mem_cons.2 ⟨p4 _ (by simp [counted, r]), List.forall_mem_cons.2 ⟨p5 _ fun e he => ?_, List.forall_mem_singleton.2 fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩⟩⟩⟩⟩)
  rotate_right
  · have u := a _ (he.update (v := number) zero_le_one)
    simp [Ends.Model.is, low, counted, frame] at u ⊢
    exact u.trans (dvd_of_eq (by ring))
  · rw [Ex.val_sub, Ex.val_num]; exact (a e he).neg_right.trans (dvd_of_eq (by simp only [most, near]; ring))
  have u := a _ (he.update (v := number) zero_le_one); have v := a _ (he.update (v := number) le_rfl); have : e which ≤ 1 := he _
  generalize Ex.sum piece _ = T at *
  simp [Ends.Model.is, low, sum_range_succ] at u v ⊢
  obtain c | c : e which = 0 ∨ e which = 1 := by omega
  · exact u.trans (dvd_of_eq (by simp [c]))
  exact ((v.mul_left (2 ^ 20)).sub u).trans (dvd_of_eq (by simp [c]; ring))
/-- **The mixer is total.** -/
theorem total (hZ : Z.width < 2 ^ 14) : (K.part Z).Total Z B "norm1" "numbers1" 547 where
  small := by have := (wide ok).2.1; simp [part, shapes, matrices]; omega
  keys := nofun
  point i _ _ := show (K.updateEx Z B i).point ≤ 547 from le_of_eq rfl
  fill := fun S _ _ _ hw fit hX => by
    refine (Scan.fill (B := B) S ok hZ hw fit hX).imp fun _ h W x xp C hx => ?_
    have := List.forall_mem_append.1 (h W x xp fun _ _ _ => ⟨C, ok, by rw [Nat.add_sub_cancel' start_le], fun _ _ => hx _ _ _⟩)
    exact ⟨.all this.1, .all this.2⟩
  size w X t d hw fit := by
    have : ((K.groups * K.frame.width : ℕ) : ℚ) ≤ 2 ^ 14 := by exact_mod_cast (wide ok).2.2.le
    replace fit : K.Fit w := fit
    show |K.output Z w X t d| ≤ _; rw [output]
    refine (sum_le (A := K.frame.width * (2 ^ 128 * 2 ^ 128)) (fun g _ => normed_le (Z := K.frame) (gain := (w "scan_gain" <| g :: ·)) (u := w "scan_out") (l := [d, g]) (A := 2 ^ 128 * 2 ^ 128) ⟨zero_le_one.trans fit.1.1.1, fit.1.1.2, le_trans (by positivity) fit.1.2.1⟩ (by positivity) fun _ _ => mul_le (hw.short ..).2 (hw.short ..).2) le_rfl).trans ?_
    push_cast at this; linarith
  blank _ _ := blank_fits ok
end KL.Bf16.Mix.Scan
