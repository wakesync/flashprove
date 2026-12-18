-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMath.lean: a row's keys in segments, each weighed under a level of its own, and joined (after Every). -/
import KL.EveryRowFill
namespace KL.Reach
open Finset Spec Ten
open Ints (largest first first_is largest_eq dvd_eq dvd_or)
/-- A key's weight by its gap, the step between levels, and the weight of a level. -/
structure Fall where
  weight : ℤ → ℤ
  step : ℤ
  join : Join
namespace Fall
section
variable (C : Fall) (T : ℤ) (S V : ℕ → ℤ) (l : ℕ)
/-! ## A segment with the scores S up to l, under the row's top T -/
/-- The whole steps that lie between the row's top and the segment's. -/
def drop : ℕ := ((T - largest S l - 1) / C.step).toNat
def level : ℤ := T - C.drop T S l * C.step
def part : ℤ := ∑ r ∈ range (l + 1), C.weight (C.level T S l - S r) * V r
def share : ℤ := C.join.weight (C.drop T S l) * C.part T S V l
def ties : ℤ := ∑ r ∈ range (l + 1), if C.level T S l - S r = 0 then 1 else 0
def close : ℤ := ∑ r ∈ range (l + 1), if C.level T S l - S r ≤ C.step then 1 else 0
end
end Fall
/-! ## Row t. Its own chunk is one segment. A far row also has each earlier chunk, in four. -/
def since (far : Bool) (t : ℕ) : ℕ := if far then 0 else 8192 * (t / 8192)
def halves (far : Bool) (t : ℕ) : ℕ := if far then 4 * (t / 8192) else 0
def top (far : Bool) (t : ℕ) (S : ℕ → ℤ) : ℤ := largest (S <| since far t + ·) (t - since far t)
/-- The sum of f over the segments, each with its first key and its last from there. -/
def segs (far : Bool) (t : ℕ) (f : ℕ → ℕ → ℤ) : ℤ := f (8192 * (t / 8192)) (t % 8192) + ∑ σ ∈ range (halves far t), f (2048 * σ) 2047
def Fall.joined (C : Fall) (far : Bool) (t : ℕ) (S V : ℕ → ℤ) : ℤ := segs far t fun o l => C.share (top far t S) (S <| o + ·) (V <| o + ·) l
/-- The row reads this segment. -/
def Reads (far : Bool) (t o l : ℕ) : Prop := o = 8192 * (t / 8192) ∧ l = t % 8192 ∨ ∃ σ < halves far t, o = 2048 * σ ∧ l = 2047

variable {far : Bool} {t o l r : ℕ} {f g : ℕ → ℕ → ℤ} {S V : ℕ → ℤ} {T : ℤ}
theorem Reads.within (h : Reads far t o l) : since far t ≤ o ∧ o + l ≤ t ∧ l ≤ 8191 := by rcases h with ⟨rfl, rfl⟩ | ⟨σ, m, rfl, rfl⟩ <;> unfold since <;> (try unfold halves at m) <;> split_ifs at * <;> omega
theorem reads_key (h : since far t ≤ r) (h' : r ≤ t) : ∃ o l, Reads far t o l ∧ o ≤ r ∧ r ≤ o + l := by
  by_cases c : 8192 * (t / 8192) ≤ r; · exact ⟨_, _, .inl ⟨rfl, rfl⟩, c, by omega⟩
  exact ⟨_, _, .inr ⟨r / 2048, by unfold since halves at *; split_ifs at * <;> omega, rfl, rfl⟩, by omega, by omega⟩
theorem segs_le (h : ∀ o l, Reads far t o l → f o l ≤ g o l) : segs far t f ≤ segs far t g := add_le_add (h _ _ (.inl ⟨rfl, rfl⟩)) (sum_le_sum fun σ m => h _ _ (.inr ⟨σ, mem_range.1 m, rfl, rfl⟩))
theorem segs_congr (h : ∀ o l, Reads far t o l → f o l = g o l) : segs far t f = segs far t g := (segs_le fun o l k => (h o l k).le).antisymm (segs_le fun o l k => (h o l k).ge)
theorem segs_single (h : ∀ o l, Reads far t o l → 0 ≤ f o l) (k : Reads far t o l) : f o l ≤ segs far t f := by
  have a := h _ _ (.inl ⟨rfl, rfl⟩); have b (σ) (m : σ ∈ range (halves far t)) := h _ _ (.inr ⟨σ, mem_range.1 m, rfl, rfl⟩)
  rcases k with ⟨rfl, rfl⟩ | ⟨σ, m, rfl, rfl⟩
  exacts [le_add_of_nonneg_right (sum_nonneg b), (single_le_sum b (mem_range.2 m)).trans (le_add_of_nonneg_left a)]
theorem segs_abs (h : ∀ o l, Reads far t o l → |f o l| ≤ g o l) : |segs far t f| ≤ segs far t g :=
  abs_add_le' (h _ _ (.inl ⟨rfl, rfl⟩)) ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun σ m => h _ _ (.inr ⟨σ, mem_range.1 m, rfl, rfl⟩)))
theorem segs_mul (x : ℤ) : segs far t (fun o l => f o l * x) = segs far t f * x := by simp only [segs, add_mul, sum_mul]
/-- The segments have each key once. -/
theorem segs_keys (F : ℕ → ℤ) : segs far t (fun o l => ∑ r ∈ range (l + 1), F (o + r)) = ∑ r ∈ range (t - since far t + 1), F (since far t + r) := by
  have := Nat.div_add_mod t 8192
  cases far <;> simp only [segs, since, halves, if_true, if_false, Bool.false_eq_true, range_zero, sum_empty, add_zero, zero_add, Nat.sub_zero]
  · rw [show t - 8192 * (t / 8192) = t % 8192 by omega]
  rw [show t + 1 = 4 * (t / 8192) * 2048 + (t % 8192 + 1) by omega, sum_range_add F, sum_range_mul F, add_comm, show 4 * (t / 8192) * 2048 = 8192 * (t / 8192) by omega]
theorem top_ge (h : Reads far t o l) : largest (S <| o + ·) l ≤ top far t S := by
  have w := h.within; have f := (first_is (S <| o + ·) l).1
  have := (first_is (S <| since far t + ·) (t - since far t)).2.1 (o + first (S <| o + ·) l - since far t) (by omega)
  rwa [Nat.add_sub_cancel' (by omega)] at this
theorem top_abs {b} (h : ∀ r ≤ t, |S r| ≤ b) : |top far t S| ≤ b := h _ (by have := (first_is (S <| since far t + ·) (t - since far t)).1; unfold since at *; split_ifs at * <;> omega)
/-- No key lies over T, and one at it. -/
theorem top_eq (ge : ∀ o l, Reads far t o l → ∀ r ≤ l, S (o + r) ≤ T) (hit : segs far t (fun o l => ∑ r ∈ range (l + 1), if T - S (o + r) = 0 then 1 else 0) ≠ 0) : top far t S = T := by
  rw [segs_keys fun r => if T - S r = 0 then 1 else 0] at hit
  obtain ⟨j, hj, y⟩ := exists_of_sum_ne hit
  have : since far t ≤ t := by unfold since; split_ifs <;> omega
  refine largest_eq (fun k m => ?_) ⟨j, by omega, by omega⟩
  obtain ⟨o, l, a, b, c⟩ := reads_key (far := far) (t := t) (r := since far t + k) (by omega) (by omega)
  simpa [b] using ge o l a (since far t + k - o) (by omega)
theorem ties_range : let x := segs far t fun o l => ∑ r ∈ range (l + 1), if top far t S - S (o + r) = 0 then 1 else 0; 1 ≤ x ∧ x ≤ t + 1 := by
  intro x; simp only [x]; rw [segs_keys fun r => if top far t S - S r = 0 then 1 else 0]
  exact ⟨Every.Device.count_le.2 _ (Nat.lt_succ_of_le (first_is _ _).1) (sub_self _), Every.Device.count_le.1.2.trans (by omega)⟩

namespace Fall
/-- Weights lie between 0 and most, and that at the level is least. -/
structure Ok (C : Fall) (least most : ℤ) : Prop where
  step : 0 < C.step ∧ C.step ≤ 2 ^ 41
  range : ∀ x, 0 ≤ x → 0 ≤ C.weight x ∧ C.weight x ≤ most
  zero : C.weight 0 = least
  sizes : 0 < least ∧ most ≤ 2 ^ 32
  join : C.join.live ≤ 22 ∧ C.join.finer ≤ 8 ∧ C.join.weight 0 = 2 ^ C.join.live ∧ C.join.weights.length ≤ 32 ∧ ∀ x ∈ C.join.weights, 0 ≤ x ∧ x ≤ 2 ^ C.join.live
variable {C : Fall} {least most peak : ℤ}
/-- A level with no key above it and one within a step. -/
theorem drop_eq (p : 0 < C.step) {d : ℕ} (ge : ∀ k ≤ l, 0 ≤ T - d * C.step - S k) (near : ∃ k ≤ l, T - d * C.step - S k ≤ C.step) (hit : ∀ k ≤ l, T - d * C.step - S k = 0 → d = 0) : C.drop T S l = d := by
  obtain ⟨k, hk, y⟩ := near
  have f := first_is S l; have z' := f.2.1 k hk; have g := ge _ f.1; have h := hit _ f.1
  rw [drop]; simp only [largest] at z' ⊢
  generalize S (first S l) = x at *
  by_cases c : T - d * C.step - x = 0
  · have u := h c; rw [u] at c ⊢; rw [show T - x - 1 = -1 by simp at c; omega]
    exact Int.toNat_eq_zero.2 (Int.ediv_neg_of_neg_of_pos (by omega) p).le
  · rw [(floor_eq (q := d) (r := T - d * C.step - x - 1) (by ring) (by omega) (by omega)).1]; rfl
theorem level_is (p : 0 < C.step) (a : largest S l ≤ T) : (∀ r ≤ l, S r ≤ C.level T S l) ∧ C.level T S l ≤ T ∧
    (∃ r ≤ l, C.level T S l - S r ≤ C.step ∧ C.drop T S l * C.step ≤ T - S r) ∧ (0 < C.drop T S l → ∀ r ≤ l, S r < C.level T S l) := by
  have f := first_is S l; have c : largest S l = S (first S l) := rfl
  have d := Int.mul_ediv_add_emod (T - largest S l - 1) C.step; have := Int.emod_nonneg (T - largest S l - 1) p.ne'; have := Int.emod_lt_of_pos (T - largest S l - 1) p
  have k : 0 ≤ C.drop T S l * C.step ∧ largest S l ≤ C.level T S l ∧ C.level T S l - largest S l ≤ C.step ∧ (0 < C.drop T S l → largest S l < C.level T S l) := by
    unfold level drop
    rcases a.eq_or_lt with u | u
    · rw [Int.toNat_of_nonpos (Int.ediv_neg_of_neg_of_pos (by omega) p).le]; simp; omega
    · have q := Int.ediv_nonneg (show 0 ≤ T - largest S l - 1 by omega) p.le
      have := mul_nonneg q p.le
      rw [Int.toNat_of_nonneg q]; rw [mul_comm] at d; omega
  exact ⟨fun r m => (f.2.1 r m).trans k.2.1, by unfold level; omega, ⟨_, f.1, c ▸ ⟨k.2.2.1, by unfold level at k; omega⟩⟩, fun u r m => (f.2.1 r m).trans_lt (k.2.2.2 u)⟩
theorem level_own (p : 0 < C.step) : C.drop (largest S l) S l = 0 ∧ C.level (largest S l) S l = largest S l := by
  have d : C.drop (largest S l) S l = 0 := by rw [drop, sub_self]; exact Int.toNat_eq_zero.2 (Int.ediv_neg_of_neg_of_pos (by omega) p).le
  exact ⟨d, by simp [level, d]⟩
/-- The words of a segment. -/
theorem words_le (p : 0 < C.step) (a : largest S l ≤ T) {b} (hT : T ≤ b) (hS : ∀ r ≤ l, |S r| ≤ b) : (C.ties T S l = ∑ r ∈ range (l + 1), (if T - S r = 0 then 1 else 0) ∧ 0 ≤ C.ties T S l ∧ C.ties T S l ≤ l + 1) ∧
    (1 ≤ C.close T S l ∧ C.close T S l ≤ l + 1) ∧ (C.ties T S l = 0 ∨ C.drop T S l = 0) ∧ C.drop T S l ≤ 2 * b / C.step ∧ |C.level T S l| ≤ b := by
  obtain ⟨u, v, ⟨r, m, c, d⟩, f⟩ := level_is p a; have := abs_le.1 (hS _ m); have := u r m
  refine ⟨⟨sum_congr rfl fun r m => if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl, Every.Device.count_le.1.1, Every.Device.count_le.1.2⟩, ⟨Every.Device.count_le.2 r (by omega) c, Every.Device.count_le.1.2⟩,
    (Nat.eq_zero_or_pos _).symm.imp_left fun v => sum_eq_zero fun r m => if_neg (by have := f v r (Nat.lt_succ_iff.1 (mem_range.1 m)); omega), Int.le_ediv_of_mul_le p (by omega), abs_le.2 (by omega)⟩
  · rcases (C.drop T S l).eq_zero_or_pos with z | z
    exacts [by rw [level, z] at h; simpa using h, by have := f z r (Nat.lt_succ_iff.1 (mem_range.1 m)); omega]
  · have := u r (Nat.lt_succ_iff.1 (mem_range.1 m)); omega
variable (ok : C.Ok least most)
include ok
theorem part_le (a : largest S l ≤ T) : (0 ≤ C.part T S 1 l ∧ C.part T S 1 l ≤ (l + 1) * most) ∧ ((∀ r ≤ l, |V r| ≤ peak) → |C.part T S V l| ≤ C.part T S 1 l * peak) := by
  have p (r) (m : r ∈ range (l + 1)) := ok.range _ (sub_nonneg.2 ((level_is ok.step.1 a).1 r (Nat.lt_succ_iff.1 (mem_range.1 m))))
  simp only [part, Pi.one_apply, mul_one, sum_mul]
  exact ⟨⟨sum_nonneg fun r m => (p r m).1, (sum_le_card_nsmul _ _ _ fun r m => (p r m).2).trans (by rw [card_range, nsmul_eq_mul]; push_cast; rfl)⟩,
    fun h => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r m => abs_mul_le (abs_of_nonneg (p r m).1).le (h _ (Nat.lt_succ_iff.1 (mem_range.1 m))))⟩
theorem joined_le : (2 ^ C.join.live * least ≤ C.joined far t S 1 ∧ C.joined far t S 1 ≤ (t - since far t + 1 : ℕ) * (2 ^ C.join.live * most)) ∧
    ((∀ r ≤ t, |V r| ≤ peak) → |C.joined far t S V| ≤ C.joined far t S 1 * peak) := by
  have p (o l) (m : Reads far t o l) := part_le ok (S := (S <| o + ·)) (V := (V <| o + ·)) (peak := peak) (top_ge m)
  have g (d) := Every.weight_le ok.join.2.2.2.2 d
  have s : since far t ≤ t := by unfold since; split_ifs <;> omega
  refine ⟨⟨?_, (segs_le (g := fun o l => ∑ r ∈ range (l + 1), (fun _ => 2 ^ C.join.live * most) (o + r)) fun o l m => ?_).trans ((segs_keys fun _ => 2 ^ C.join.live * most).trans_le (by simp))⟩, fun h => ?_⟩
  · have f := first_is (S <| since far t + ·) (t - since far t)
    obtain ⟨o, l, a, b, c⟩ := reads_key (far := far) (t := t) (r := since far t + first (S <| since far t + ·) (t - since far t)) (by omega) (by omega)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le b
    have z : top far t S = S (o + r) := by rw [← hr]; rfl
    have k := level_is ok.step.1 (top_ge (S := S) a); have u := k.1 r (by omega)
    have d : C.drop (top far t S) (S <| o + ·) l = 0 := by by_contra n; have := k.2.2.2 (by omega) r (by omega); omega
    refine le_trans ?_ (segs_single (f := fun o l => C.share (top far t S) (S <| o + ·) 1 l) (fun o l m => mul_nonneg (g _).1 (p o l m).1.1) a)
    rw [share, d, ok.join.2.2.1]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (single_le_sum (fun r m => mul_nonneg (ok.range _ (sub_nonneg.2 (k.1 r (Nat.lt_succ_iff.1 (mem_range.1 m))))).1 zero_le_one) (mem_range.2 (show r < l + 1 by omega)))) (two_pow_pos _).le
    rw [show C.level (top far t S) (S <| o + ·) l - S (o + r) = 0 by omega, ok.zero, mul_one]
  · refine (mul_le_mul (g _).2 (p o l m).1.2 (p o l m).1.1 (two_pow_pos _).le).trans_eq (by simp; ring)
  · rw [joined, joined, ← segs_mul]
    exact segs_abs fun o l m => by rw [share, share, mul_assoc]; exact abs_mul_le (abs_of_nonneg (g _).1).le ((p o l m).2 fun r k => h _ (by have := m.within; omega))
/-- A row that has one segment. -/
theorem joined_alone (h : halves far t = 0) : let o := 8192 * (t / 8192); let own := (S <| o + ·)
    top far t S = largest own (t % 8192) ∧ C.joined far t S V = 2 ^ C.join.live * ∑ r ∈ range (t % 8192 + 1), C.weight (largest own (t % 8192) - own r) * V (o + r) := by
  intro o own
  have a : since far t = o := by unfold since halves at *; split_ifs at * <;> omega
  have b : top far t S = largest own (t % 8192) := by rw [top, a, show t - o = t % 8192 by omega]
  exact ⟨b, by simp only [joined, segs, h, b, range_zero, sum_empty, add_zero, share, part, level_own ok.step.1, ok.join.2.2.1, own, o]⟩
end Fall

/-! ## A segment's words: the steps as a one-hot, dead, over, the keys at the level, and one less than those within a step. -/
section
variable (J : Join) (step : ℤ) (past : ℕ) (t : Cell)
def topsWidth : ℕ := J.weights.length + 1 + past + 14 + 13
def atTop : Ex := t.number (J.weights.length + 1 + past) 14
def weighed : Ex := .upTo J.weights.length fun e => .num (J.weight e) * t.plane e
/-- marks counts 2^14 for a key at the level, and 1 for one within a step. -/
def topsZero (marks rowTop level : Ex) : List Ex := let n := J.weights.length; let beyond := t.number (n + 1) past
  [marks - (Ints.pow2 14 * atTop J past t + 1 + t.number (n + 1 + past + 14) 13), atTop J past t * (1 - t.plane 0), beyond * (1 - t.plane n), Every.Device.oneOf t n - 1,
    level - (rowTop - .num step * (.upTo (n + 1) (fun e => .num e * t.plane e) + beyond))]
end
def Fall.topFields (C : Fall) (past : ℕ) (T : ℤ) (S : ℕ → ℤ) (l : ℕ) : List (ℕ × ℤ) := let d := C.drop T S l; let n := C.join.weights.length
  Ints.singles (n + 1) (fun k => if k = min d n then 1 else 0) [(past, (d - n : ℕ)), (14, C.ties T S l), (13, C.close T S l - 1)]
variable {C : Fall} {least most : ℤ} {past : ℕ} {c : Cell} {marks rowTop level : Ex} {W : World} {e : Env}
theorem val_oneOf {n} (h : ∀ j, vals (Function.update e ⟨n, 93⟩ j) c.ixs = vals e c.ixs) : (Every.Device.oneOf c n).val W e = ∑ j ∈ range (n + 1), c.bits W e j := by simp [Every.Device.oneOf, Cell.bits, h]
/-- **The words are forced**, if the keys are counted under the stored level. -/
theorem tops_forced (ok : C.Ok least most) (hp : past ≤ 20) (hl : l ≤ 8191) (fresh : ∀ n j, vals (Function.update e ⟨n, 93⟩ j) c.ixs = vals e c.ixs) (b : Bits (c.bits W e) (topsWidth C.join past))
    (z : Ints.Zero (topsZero C.join C.step past c marks rowTop level) W e) (hT : rowTop.val W e = T ∧ |T| ≤ 2 ^ 61) (small : 2 * |level.val W e| < prime)
    (counted : ∀ x, level.val W e = x → |x| ≤ 2 ^ 64 → (∀ r ≤ l, 0 ≤ x - S r) ∧ marks.val W e = 2 ^ 14 * ∑ r ∈ range (l + 1), (if x - S r = 0 then 1 else 0) + ∑ r ∈ range (l + 1), if x - S r ≤ C.step then 1 else 0) :
    (level.val W e = C.level T S l ∧ |C.level T S l| ≤ 2 ^ 64) ∧ (∀ r ≤ l, S r ≤ T) ∧ (atTop C.join past c).val W e = ∑ r ∈ range (l + 1), (if T - S r = 0 then 1 else 0) ∧ (weighed C.join c).val W e = C.join.weight (C.drop T S l) := by
  have o := ok.join; have oc := ok.step
  have n1 : 0 < C.join.weights.length := Nat.pos_of_ne_zero fun v => (two_pow_pos C.join.live).ne (by rw [← o.2.2.1, Join.weight, List.getD_eq_default _ _ v.le])
  unfold topsWidth at b
  values [topsZero, atTop, val_oneOf (fresh _), hT.1] at z
  obtain ⟨z1, z2, z3, z4, z5⟩ := z
  obtain ⟨d, d1, d2, d3, d4⟩ := Every.words_level rfl b (by omega) (by omega) z3 z4
  have : (d : ℤ) ≤ 2 ^ 21 := by have := Nat.pow_le_pow_right two_pos hp; omega
  have dd := abs_le.1 (abs_mul_le (x := C.step) (y := d) (A := 2 ^ 41) (B := 2 ^ 21) (by rw [abs_le]; omega) (by rw [abs_le]; omega)); have := abs_le.1 hT.2
  rw [d2] at z5
  have lv : level.val W e = T - d * C.step := by rw [mul_comm]; exact eq_of_small z5 small (by rw [abs_le]; omega)
  have ls : |T - d * C.step| ≤ 2 ^ 64 := by rw [mul_comm, abs_le]; omega
  obtain ⟨p1, p2⟩ := counted _ lv ls
  have f1 := Every.sum_flags (fun r => T - d * C.step - S r = 0) (l + 1); have f2 := Every.sum_flags (fun r => T - d * C.step - S r ≤ C.step) (l + 1)
  rw [p2] at z1
  obtain ⟨c1, c2, c3⟩ := Every.words_count (κ := 14) b le_rfl (by omega) ⟨f1.1, by push_cast at f1; omega⟩ ⟨f2.1, by push_cast at f2; omega⟩ z1 z2
  have hit (r) (y : r ≤ l) (x : T - d * C.step - S r = 0) : d = 0 := d4 (c3 fun v => by
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> simp).1 v r (mem_range.2 (by omega)); simp [x] at this)
  obtain ⟨r, hr, near⟩ := exists_of_sum_ne c2
  have := mul_nonneg (Int.natCast_nonneg d) oc.1.le
  have dr := Fall.drop_eq oc.1 p1 ⟨r, by omega, by simpa using near⟩ hit
  rw [Fall.level, dr]
  refine ⟨⟨lv, ls⟩, fun r m => by have := p1 r m; omega, (Cell.val_number ..).trans (c1.trans (sum_congr rfl fun r y => if_congr ⟨fun x => ?_, fun x => ?_⟩ rfl rfl)), by rw [← d3]; values [weighed]⟩
  · rw [hit r (Nat.le_of_lt_succ (mem_range.1 y)) x] at x; simpa using x
  · have := p1 r (Nat.le_of_lt_succ (mem_range.1 y)); omega
/-- **The honest words keep the rules.** -/
theorem tops_fill (ok : C.Ok least most) (hl : l ≤ 8191) (fresh : ∀ n j, vals (Function.update e ⟨n, 93⟩ j) c.ixs = vals e c.ixs) (a : largest S l ≤ T) {b} (hb : T ≤ b) (hS : ∀ r ≤ l, |S r| ≤ b)
    (room : 2 * b / C.step < 2 ^ past) (laid : Nemotron.Spells (c.bits W e) 0 (C.topFields past T S l)) (hT : rowTop.val W e = T) (lv : level.val W e = C.level T S l) (mk : marks.val W e = 2 ^ 14 * C.ties T S l + C.close T S l) :
    Ints.Zero (topsZero C.join C.step past c marks rowTop level) W e ∧ (atTop C.join past c).val W e = ∑ r ∈ range (l + 1), (if T - S r = 0 then 1 else 0) ∧ (weighed C.join c).val W e = C.join.weight (C.drop T S l) := by
  obtain ⟨w1, w2, w3, w4, -⟩ := Fall.words_le ok.step.1 a hb hS
  obtain ⟨p, z1, z2, z3, -⟩ := Ints.spells_singles laid fun _ _ => by omega
  simp only [zero_add] at p z1 z2 z3
  replace z1 := z1 (by omega) (by omega); replace z2 := z2 (by omega) (by omega); replace z3 := z3 (by omega) (by omega)
  generalize hd : C.drop T S l = d at *; generalize hn : C.join.weights.length = n at *
  have k (g : ℕ → ℤ) : ∑ x ∈ range (n + 1), g x * c.bits W e x = _ :=
    (sum_congr rfl fun x y => by rw [p x (mem_range.1 y), mul_ite, mul_one, mul_zero]).trans ((sum_ite_eq' (range (n + 1)) _ g).trans (if_pos (mem_range.2 (by omega))))
  have k1 := k fun _ => 1; have k2 := k fun x => x
  simp only [one_mul] at k1
  refine ⟨?_, by rw [← w1.1, atTop, hn]; exact (Cell.val_number ..).trans z2, ?_⟩
  · values [topsZero, atTop, hn, val_oneOf (fresh _), hT, lv, mk, z1, z2, z3, k1, k2, p 0 (by omega), p n (by omega)]
    refine ⟨dvd_eq (by ring), dvd_or (w3.imp_right fun v => by simp [v]), dvd_or (by split_ifs <;> omega), dvd_eq rfl, dvd_eq ?_⟩
    rw [Fall.level, hd, mul_comm]; congr 2; omega
  rw [weighed, hn, Ex.val_upTo, sum_congr rfl (g := fun x => if x = min d n then C.join.weight x else 0) fun x y => by
    rw [Ex.val_mul, Ex.val_num, Cell.val_plane, p x (by have := mem_range.1 y; omega), mul_ite, mul_one, mul_zero], sum_ite_eq']
  by_cases v : d < n
  exacts [by rw [min_eq_left v.le, if_pos (mem_range.2 v)], by rw [min_eq_right (by omega), if_neg notMem_range_self, Join.weight, List.getD_eq_default _ _ (by omega)]]
end KL.Reach
