-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarLabels.lean: the labels of a pair as integers, and their ranges. -/
import KL.FarGate
set_option exponentiation.threshold 900
namespace KL.Far
open Finset Function Spec Nemotron Bf16
open Nemotron.Axis (keyspan)
variable {P : Setting} {Z : Frame} {B : Seats} {Y : Plan} {i j : ℕ} {W : World} {e : Env} {Q R : List ℕ → States} {row key : List ℕ}

theorem dot_step (n : ℕ) (k m : ℤ) (h : (2 : ℚ) ^ m = 2 * n) : |dot P Q R row key (k + m) - 2 * n * dot P Q R row key k| ≤ 128 * n := by
  rw [dot, dot, mul_sum, ← sum_sub_distrib]
  exact abs_sum_le fun c _ => by rw [zpow_add₀ two_ne_zero, h, ← mul_assoc, mul_comm _ (2 * n : ℚ)]; exact near_scale ..
theorem States.abs_number (x : States) (hl : x.l < 16) : |x.number P| ≤ 256 * 2 ^ P.order x.p x.r :=
  have : P.upper x.h < 8 := Nat.mod_lt _ (by omega)
  abs_mul_le (abs_mul_le (A := 1) (B := 256) (abs_sign ..) (by rw [abs_le]; omega)) (abs_of_pos (two_pow_pos _)).le
def digitOf (b : ℕ → ℤ) (l : ℕ) : ℤ := if l < 2 then 0 else if l = 2 then 8 * b 0 else if l < 64 then spell b (4 * l - 11) 4 else spell b 245 13 - 4096
def distanceOf (P : Setting) (b c : ℕ → ℤ) (s late : ℤ) : ℕ → ℤ
  | 0 => (if P.total then 16 * c 1 + 16 * utmost 1 else 2048 * (spell b 0 7 - spell b 7 7)) - c 0 + (P.mid / 128 : ℕ) + P.apart * late
  | 1 => s - 128 * c 0 + P.mid
  | l + 1 => digitOf b l - c l + centre l + if l < 64 then 16 * c (l + 1) + 16 * utmost (l + 1) else 0
def phiOf (P : Setting) (o : ℕ → Option ℕ) (j : ℕ) : ℤ := (o j).elim 0 fun x => if x < (P.push j).labels then (P.push j).phi x else 0
def labelOf (P : Setting) (b c : ℕ → ℤ) (s late : ℤ) (o : ℕ → Option ℕ) (j : ℕ) : ℤ := distanceOf P b c s late j - ((P.serving j).map (phiOf P o)).sum
theorem phiOf_le (ok : P.ok Z B) (o) : (0 ≤ phiOf P o 1 ∧ phiOf P o 1 ≤ if P.total then 132 else 1024) ∧ ∀ l, 0 < l → 0 ≤ phiOf P o (l + 1) ∧ phiOf P o (l + 1) ≤ 16 * (utmost l + 70) := by
  have := ok.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, fun l m => ?_⟩
  · unfold phiOf; cases o 1 <;> simp only [Option.elim, Setting.push] <;> split_ifs <;> omega
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt m
    unfold phiOf; cases o _ <;> simp only [Option.elim, zero_add, Setting.push] <;> (try split) <;> omega
theorem digitOf_le {b} (h : Bits b 258) (l) (m : l ≤ 64) : if l < 64 then 0 ≤ digitOf b l ∧ digitOf b l ≤ 15 else -4096 ≤ digitOf b l ∧ digitOf b l < 4096 := by
  have := h.le (k := 0) (by omega); have := h.spell (4 * l - 11) 4; have := h.spell 245 13
  unfold digitOf; split_ifs <;> omega
/-- What bounds the labels. -/
structure Tame (P : Setting) (b c : ℕ → ℤ) (s late : ℤ) : Prop where
  late : late = 0 ∨ late = 1
  fine : |s - 128 * c 0| ≤ 8192
  first : P.total = false → |2048 * (spell b 0 7 - spell b 7 7) - c 0| ≤ 258112
  total : P.total = true → Bits b 258 ∧ (∀ l < 64, |c l - 16 * c (l + 1)| ≤ 1024) ∧ |c 64| ≤ 4096
theorem Tame.range (ok : P.ok Z B) {b c s late} (T : Tame P b c s late) (o) (hj : j < P.pushes) : let x := labelOf P b c s late o j + ((P.push j).lift - 1 : ℕ); 0 ≤ x ∧ x ≤ ((P.push j).count - 1 : ℕ) := by
  obtain ⟨p, q⟩ := phiOf_le ok o; have f := abs_le.1 T.fine
  obtain ⟨-, -, -, -, -, -, _, _, _, _, _⟩ := ok
  cases t : P.total <;> simp only [Setting.pushes, t, if_true, Bool.false_eq_true, if_false] at hj p
  · have := abs_le.1 (T.first t)
    interval_cases j <;> rcases T.late with l | l <;> simp [labelOf, distanceOf, Setting.serving, Setting.push, Setting.mid, Setting.apart, t, l] <;> omega
  obtain ⟨bits, st, top⟩ := T.total t
  rcases j with _ | _ | l
  · have := abs_le.1 (st 0 (by omega)); have := q 1 one_pos
    rcases T.late with l | l <;> simp [labelOf, distanceOf, Setting.serving, Setting.push, Setting.mid, Setting.apart, t, l, utmost] at * <;> omega
  · simp [labelOf, distanceOf, Setting.serving, Setting.push, Setting.mid, t]; omega
  have d := digitOf_le bits (l + 1) (by omega); rw [abs_le] at top
  by_cases m : l + 1 < 64
  · have := abs_le.1 (st _ m); have := q (l + 1 + 1) (by omega)
    simp only [labelOf, distanceOf, Setting.serving, Setting.push, centre, utmost, m, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_neg (show ¬l + 1 + 1 = 0 by omega), if_pos (show 2 ≤ l + 1 + 1 ∧ l + 1 + 1 < 65 by omega)] at *
    split_ifs at * <;> omega
  · obtain rfl : l = 63 := by omega
    simp [labelOf, distanceOf, Setting.serving, Setting.push, centre] at *; omega

def coarseOf (P : Setting) (Q R : List ℕ → States) (row key : List ℕ) (l : ℕ) : ℤ := dot P Q R row key (if P.total then -277 - 4 * l else -51)
def fineOf (P : Setting) (Q R : List ℕ → States) (row key : List ℕ) : ℤ := dot P Q R row key (if P.total then -270 else -44)
/-- The label that each push's one-hot picks. -/
def Picks (P : Setting) (Z : Frame) (B : Seats) (W : World) (i : ℕ) (e : Env) (o : ℕ → Option ℕ) : Prop := ∀ j < P.pushes, (∀ x ∈ o j, (ofPush Z B i j "pairs/b").val W e = ((P.push j).lift - 1 + x : ℕ)) ∧
  ∀ e' (a : Aff), vals e' (pairIx Z B) = vals e (pairIx Z B) → (∀ k, a.val (update e' (label P j) k) = a.val e') → (P.push j).lift - 1 + a.val e' < (P.push j).count → (hotAt P Z B i j a).val W e' = if o j = some (a.val e') then 1 else 0
theorem Picks.sum {o} (p : Picks P Z B W i e o) (hj : j < P.pushes) {n} (n0 : 0 < n) (hn : (P.push j).lift - 1 + n ≤ (P.push j).count) {x : Ex} {f : ℕ → ℤ} (hx : ∀ k < n, x.val W (update e (listed n) k) = f k) :
    (Ex.sum (listed n) (hotAt P Z B i j (var (listed n)) * x)).val W e = (o j).elim 0 fun y => if y < n then f y else 0 := by
  rw [Ex.val_sum, listed_top, Nat.sub_add_cancel n0, sum_congr rfl fun k m => by
    rw [Ex.val_mul, (p j hj).2 _ _ (by simp [pairIx, keyIx]) (by simp) (by have := mem_range.1 m; simp; omega), hx k (mem_range.1 m), val_var, update_self]]
  cases o j <;> simp
variable (ok : P.ok Z B) (he : Ok e) (K : Known P B Y W)
include ok he K
theorem exists_picks (D : (defined P Z B i).Hold W) : ∃ o, Picks P Z B W i e o := by
  choose o h using fun j (hj : j < P.pushes) => hot_at ok he K D hj
  exact ⟨fun j => if c : j < P.pushes then o j c else none, fun j hj => by simpa only [dif_pos hj] using h j hj⟩
theorem scores_val (L : Rules.Hold { zero := links P Z B i } W) (hQ : Reads P W i (queries Z B i) Q) (hR : Reads P W i (keys Z B i) R) : let row := vals e (tok B.toBatch [Z.head]); let key g := vals e (keyIx B) ++ [g]; let on' := onAt W i (e B.card) (e Z.head)
    ((products P Z B i (part i (queries Z B i) "fine" (linked P 0))).val W e : Residue) = (∑ g ∈ range Z.sources, on' g * fineOf P Q R row (key g) : ℤ) ∧
    ((products P Z B i (part i (queries Z B i) "coarse" ((if P.total then [rung] else []) ++ linked P 0))).val W e : Residue) = (∑ g ∈ range Z.sources, on' g * coarseOf P Q R row (key g) (e rung) : ℤ) := by
  have s0 := ok.1.2.2.2.2.1; have m : e rung ≤ 64 := he rung
  constructor
  · rw [← List.nil_append (linked P 0), products_val K L he s0 hQ hR (α := if P.total then 0 else 1) (β := if P.total then 7 else 0) (by simp) (by unfold Setting.reach; split_ifs <;> omega) fun e' h a m => (query_ranks K L h (hQ e' h) m).1]
    unfold fineOf; split_ifs <;> rfl
  · rw [products_val K L he s0 hQ hR (α := if P.total then 4 * e rung else 8) (β := 0) (by split_ifs <;> simp) (by unfold Setting.reach; split_ifs <;> omega) fun e' h a k => by
      rw [add_zero, ← (query_ranks K L h (hQ e' h) k).2 _ m]; split_ifs <;> simp]
    unfold coarseOf; split_ifs; swap; · rfl
    rw [show ((0 : ℕ) : ℤ) - (4 * e rung : ℕ) - 277 = -277 - 4 * e rung by omega]
theorem distance_val {c : ℕ → ℤ} {s : ℤ} (hs : ((onPair Z B i "pairs/s").val W e : Residue) = s) (hc : ∀ l ≤ 64, (P.total = false → l = 0) → ((coarse P Z B i l).val W e : Residue) = c l) (hj : j < P.pushes) :
    ((distance P Z B i j).val W e : Residue) = distanceOf P ((rows Z B i).bits W e) c s (truth (Later P B e)) j := by
  rcases j with _ | _ | l
  · cases t : P.total <;> simp [distance, distanceOf, t, hc 0 (by omega) (by simp), val_later ok he K]
    rw [hc 1 (by omega) (by simp [t])]
  · simp [distance, distanceOf, hs, hc 0 (by omega) (by simp)]
  · have t : P.total = true ∧ l < 64 := by unfold Setting.pushes at hj; split_ifs at hj; exacts [⟨‹_›, by omega⟩, by omega]
    have dg : (digit Z B i (l + 1)).val W e = digitOf ((rows Z B i).bits W e) (l + 1) := by unfold digit digitOf; dsimp only; split_ifs <;> simp
    simp only [distance, distanceOf, Ex.val_add, Ex.val_sub, dg, Ex.val_num, Int.cast_add, Int.cast_sub, hc (l + 1) (by omega) (by simp [t.1])]
    split_ifs; swap; · rfl
    simp [hc (l + 1 + 1) (by omega) (by simp [t.1])]
omit he in
theorem Picks.phi {o} (p : Picks P Z B W i e o) (hj : j < P.pushes) (k) (m : k ∈ P.serving j) : (phi P Z B i k).val W e = phiOf P o k := by
  have hk : k < P.pushes := by unfold Setting.serving Setting.pushes at *; split_ifs at * <;> simp at m <;> omega
  have z := push_sizes ok hk
  exact p.sum hk z.2.1 z.2.2.2.1 fun x h => by simpa using K.phi k hk x (Nat.le_sub_one_of_lt h)
theorem label_residue (N : (needs P Z B i).Hold W) (hQ : Reads P W i (queries Z B i) Q) (hR : Reads P W i (keys Z B i) R) {o} (p : Picks P Z B W i e o) {g} (hg : g < Z.sources)
    (one : ∀ k < Z.sources, onAt W i (e B.card) (e Z.head) k = if k = g then 1 else 0) (G : Open P Z B Y W i e) (hj : j < P.pushes) : let row := vals e (tok B.toBatch [Z.head]); let key := vals e (keyIx B) ++ [g]
    ((ofPush Z B i j "pairs/b").val W e : Residue) = (labelOf P ((rows Z B i).bits W e) (coarseOf P Q R row key) (fineOf P Q R row key) (truth (Later P B e)) o j + ((P.push j).lift - 1 : ℕ) : ℤ) := by
  intro row key
  have D : (defined P Z B i).Hold W := N.of_all (.tail _ (.tail _ (.tail _ (.head _)))); have D0 := D.of_all (.head _)
  have L : Rules.Hold { zero := links P Z B i } W := fun e he => ⟨fun x m => (D0 e he).zero x (List.mem_append_left _ m), nofun, nofun⟩
  have gt := (gates ok he K (N.of_all (.tail _ (.tail _ (.head _)))) D).1; rw [truth, if_pos G] at gt
  have s : ((onPair Z B i "pairs/s").val W e : Residue) = fineOf P Q R row key := by
    rw [residue_sub ((D0 e he).zero _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _)))))), (scores_val ok he K L hQ hR).1, sum_hot hg one]
  have c (l) (m : l ≤ 64) (t : P.total = false → l = 0) : ((coarse P Z B i l).val W e : Residue) = coarseOf P Q R row key l := by
    have o := he.update (v := rung) m
    have z := (residue_sub ((D0 _ o).zero _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).trans (scores_val ok o K L hQ hR).2
    rw [sum_hot hg (by simpa using one)] at z
    refine Eq.trans ?_ (z.trans (by simp [row, key, keyIx]))
    unfold coarse; split_ifs <;> simp [onPair, cell, pairIx, keyIx]
  have A := (D.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hj))) e he).zero
  rw [residue_sub (A _ (.tail _ (.tail _ (.head _)))), Ex.val_sub, Ex.val_add, Int.cast_sub, Int.cast_add, residue_sub (A _ (.tail _ (.head _))), Ex.val_mul, Int.cast_mul, residue_sub (A _ (.head _)), distance_val ok he K s c hj, Ex.val_mul, gt,
    Ex.val_total, List.map_map, List.map_congr_left (g := phiOf P o) fun k m => by simp [gt, p.phi ok K hj k m], labelOf]
  push_cast; simp; ring
end KL.Far
