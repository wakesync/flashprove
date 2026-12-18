-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachOwn.lean: past the first chunk a row's own chunk lies in four segments too (deal.py, cut_own). After ReachMath and ReachSum. -/
import KL.ReachSum
namespace KL.Reach
open Finset Function Spec Nemotron Deal Ten
open Ints (largest first first_is largest_eq dvd_eq dvd_or Here)
/-- For row t: the segment of the key at y in its chunk, and the first and last key of segment j. -/
def segOf (t y : ℕ) : ℕ := if t < 8192 then 0 else y / 2048
def ownFirst (t j : ℕ) : ℕ := 8192 * (t / 8192) + 2048 * j
def ownLast (t j : ℕ) : ℕ := if t < 8192 then t else min 2047 (t % 8192 - 2048 * j)
abbrev Seen (t j : ℕ) : Prop := j ≤ segOf t (t % 8192)
def owned (t : ℕ) (f : ℕ → ℕ → ℤ) : ℤ := ∑ j ∈ range 4, if Seen t j then f (ownFirst t j) (ownLast t j) else 0
def cuts (far : Bool) (t : ℕ) (f : ℕ → ℕ → ℤ) : ℤ := owned t f + ∑ σ ∈ range (halves far t), f (2048 * σ) 2047
def Fall.merged (C : Fall) (far : Bool) (t : ℕ) (S V : ℕ → ℤ) : ℤ := cuts far t fun o l => C.share (top far t S) (S <| o + ·) (V <| o + ·) l
def Sees (far : Bool) (t o l : ℕ) : Prop := (∃ j, Seen t j ∧ o = ownFirst t j ∧ l = ownLast t j) ∨ ∃ σ < halves far t, o = 2048 * σ ∧ l = 2047
/-- The row has more than one segment. -/
abbrev several (far : Bool) (t : ℕ) : Prop := 8192 ≤ t ∧ (far ∨ 2048 ≤ t % 8192)
variable {far : Bool} {t o l r j : ℕ} {f g : ℕ → ℕ → ℤ} {S V : ℕ → ℤ} {T : ℤ}
theorem Seen.lt (h : Seen t j) : j < 4 := by unfold Seen segOf at h; split_ifs at h <;> omega
theorem sum_seg (F : ℕ → ℤ) : ∑ y ∈ range (t % 8192 + 1), (if segOf t y = j then F (y - 2048 * j) else 0) = if Seen t j then ∑ y ∈ range (ownLast t j + 1), F y else 0 := by
  rw [← sum_filter]; split_ifs with c
  · rw [show filter _ _ = Ico (2048 * j) (2048 * j + (ownLast t j + 1)) by ext y; simp only [mem_filter, mem_range, mem_Ico, Seen, segOf, ownLast] at c ⊢; split_ifs at c ⊢ <;> omega, sum_Ico_eq_sum_range]; simp
  exact sum_eq_zero fun y m => by simp only [mem_filter, mem_range, Seen, segOf] at c m; split_ifs at c m <;> omega
theorem Sees.within (h : Sees far t o l) : since far t ≤ o ∧ o + l ≤ t ∧ l ≤ 8191 := by
  rcases h with ⟨j, m, rfl, rfl⟩ | ⟨σ, m, rfl, rfl⟩ <;> simp only [since, Seen, segOf, ownFirst, ownLast, halves] at * <;> split_ifs at * <;> omega
theorem sees_key (h : since far t ≤ r) (h' : r ≤ t) : ∃ o l, Sees far t o l ∧ o ≤ r ∧ r ≤ o + l := by
  by_cases c : 8192 * (t / 8192) ≤ r
  · exact ⟨_, _, .inl ⟨segOf t (r % 8192), by unfold Seen segOf; split_ifs <;> omega, rfl, rfl⟩, by unfold ownFirst ownLast segOf; split_ifs <;> omega⟩
  exact ⟨_, _, .inr ⟨r / 2048, by unfold since halves at *; split_ifs at * <;> omega, rfl, rfl⟩, by omega, by omega⟩
theorem cuts_le (h : ∀ o l, Sees far t o l → f o l ≤ g o l) : cuts far t f ≤ cuts far t g :=
  add_le_add (sum_le_sum fun j _ => by split_ifs with c; exacts [h _ _ (.inl ⟨j, c, rfl, rfl⟩), le_rfl]) (sum_le_sum fun σ m => h _ _ (.inr ⟨σ, mem_range.1 m, rfl, rfl⟩))
theorem cuts_single (h : ∀ o l, Sees far t o l → 0 ≤ f o l) (k : Sees far t o l) : f o l ≤ cuts far t f := by
  have a (j) (_ : j ∈ range 4) : 0 ≤ if Seen t j then f (ownFirst t j) (ownLast t j) else 0 := by split_ifs with c; exacts [h _ _ (.inl ⟨j, c, rfl, rfl⟩), le_rfl]
  have b (σ) (m : σ ∈ range (halves far t)) := h _ _ (.inr ⟨σ, mem_range.1 m, rfl, rfl⟩)
  rcases k with ⟨j, c, rfl, rfl⟩ | ⟨σ, m, rfl, rfl⟩
  exacts [((if_pos c).symm.trans_le (single_le_sum a (mem_range.2 c.lt))).trans (le_add_of_nonneg_right (sum_nonneg b)), (single_le_sum b (mem_range.2 m)).trans (le_add_of_nonneg_left (sum_nonneg a))]
theorem cuts_abs (h : ∀ o l, Sees far t o l → |f o l| ≤ g o l) : |cuts far t f| ≤ cuts far t g :=
  abs_le.2 ⟨by have := cuts_le (f := fun o l => -g o l) (g := f) fun o l m => (abs_le.1 (h o l m)).1; simpa [cuts, owned, apply_ite Neg.neg, ← sum_neg_distrib, add_comm] using this, cuts_le fun o l m => (abs_le.1 (h o l m)).2⟩
theorem cuts_mul (x : ℤ) : cuts far t (fun o l => f o l * x) = cuts far t f * x := by simp only [cuts, owned, add_mul, sum_mul, ite_mul, zero_mul]
/-- The segments have each key once. -/
theorem cuts_keys (F : ℕ → ℤ) : cuts far t (fun o l => ∑ r ∈ range (l + 1), F (o + r)) = ∑ r ∈ range (t - since far t + 1), F (since far t + r) := by
  rw [← segs_keys, cuts, segs, owned, sum_congr rfl fun j _ => (sum_seg fun y => F (ownFirst t j + y)).symm, sum_comm]
  refine congrArg₂ _ (sum_congr rfl fun y m => ?_) rfl
  have := mem_range.1 m
  rw [sum_ite_eq, if_pos (mem_range.2 (by unfold segOf; split_ifs <;> omega))]; exact congrArg F (by unfold ownFirst segOf; split_ifs <;> omega)
theorem top_over (h : Sees far t o l) : largest (S <| o + ·) l ≤ top far t S := by
  have w := h.within; have f := (first_is (S <| o + ·) l).1
  have := (first_is (S <| since far t + ·) (t - since far t)).2.1 (o + first (S <| o + ·) l - since far t) (by omega)
  rwa [Nat.add_sub_cancel' (by omega)] at this
theorem top_is (ge : ∀ o l, Sees far t o l → ∀ r ≤ l, S (o + r) ≤ T) (hit : cuts far t (fun o l => ∑ r ∈ range (l + 1), if T - S (o + r) = 0 then 1 else 0) ≠ 0) : top far t S = T := by
  rw [cuts_keys fun r => if T - S r = 0 then 1 else 0] at hit
  obtain ⟨j, hj, y⟩ := exists_of_sum_ne hit
  have : since far t ≤ t := by unfold since; split_ifs <;> omega
  refine largest_eq (fun k m => ?_) ⟨j, by omega, by omega⟩
  obtain ⟨o, l, a, b, c⟩ := sees_key (far := far) (t := t) (r := since far t + k) (by omega) (by omega)
  simpa [b] using ge o l a (since far t + k - o) (by omega)
theorem ties_within : let x := cuts far t fun o l => ∑ r ∈ range (l + 1), if top far t S - S (o + r) = 0 then 1 else 0; 1 ≤ x ∧ x ≤ t + 1 := by
  intro x; simp only [x]; rw [cuts_keys fun r => if top far t S - S r = 0 then 1 else 0, ← segs_keys fun r => if top far t S - S r = 0 then 1 else 0]; exact ties_range
namespace Fall
variable {C : Fall} {least most peak : ℤ} (ok : C.Ok least most)
include ok
theorem merged_le : (2 ^ C.join.live * least ≤ C.merged far t S 1 ∧ C.merged far t S 1 ≤ (t - since far t + 1 : ℕ) * (2 ^ C.join.live * most)) ∧
    ((∀ r ≤ t, |V r| ≤ peak) → |C.merged far t S V| ≤ C.merged far t S 1 * peak) := by
  have p (o l) (m : Sees far t o l) := part_le ok (S := (S <| o + ·)) (V := (V <| o + ·)) (peak := peak) (top_over m)
  have g (d) := Every.weight_le ok.join.2.2.2.2 d
  have s : since far t ≤ t := by unfold since; split_ifs <;> omega
  refine ⟨⟨?_, (cuts_le (g := fun o l => ∑ r ∈ range (l + 1), (fun _ => 2 ^ C.join.live * most) (o + r)) fun o l m => ?_).trans ((cuts_keys fun _ => 2 ^ C.join.live * most).trans_le (by simp))⟩, fun h => ?_⟩
  · have f := first_is (S <| since far t + ·) (t - since far t)
    obtain ⟨o, l, a, b, c⟩ := sees_key (far := far) (t := t) (r := since far t + first (S <| since far t + ·) (t - since far t)) (by omega) (by omega)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le b
    have z : top far t S = S (o + r) := by rw [← hr]; rfl
    have k := level_is ok.step.1 (top_over (S := S) a); have u := k.1 r (by omega)
    have d : C.drop (top far t S) (S <| o + ·) l = 0 := by by_contra n; have := k.2.2.2 (by omega) r (by omega); omega
    refine le_trans ?_ (cuts_single (f := fun o l => C.share (top far t S) (S <| o + ·) 1 l) (fun o l m => mul_nonneg (g _).1 (p o l m).1.1) a)
    rw [share, d, ok.join.2.2.1]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (single_le_sum (fun r m => mul_nonneg (ok.range _ (sub_nonneg.2 (k.1 r (Nat.lt_succ_iff.1 (mem_range.1 m))))).1 zero_le_one) (mem_range.2 (show r < l + 1 by omega)))) (two_pow_pos _).le
    rw [show C.level (top far t S) (S <| o + ·) l - S (o + r) = 0 by omega, ok.zero, mul_one]
  · refine (mul_le_mul (g _).2 (p o l m).1.2 (p o l m).1.1 (two_pow_pos _).le).trans_eq (by simp; ring)
  · rw [merged, merged, ← cuts_mul]
    exact cuts_abs fun o l m => by rw [share, share, mul_assoc]; exact abs_mul_le (abs_of_nonneg (g _).1).le ((p o l m).2 fun r k => h _ (by have := m.within; omega))
theorem merged_alone (h : ¬several far t) : let o := 8192 * (t / 8192); let own := (S <| o + ·)
    C.merged far t S V = 2 ^ C.join.live * ∑ r ∈ range (t % 8192 + 1), C.weight (largest own (t % 8192) - own r) * V (o + r) := by
  have z : halves far t = 0 := by unfold halves; split_ifs with u; exacts [by have := mt (And.intro · (.inl u)) h; omega, rfl]
  have s (j) : Seen t j ↔ j = 0 := by have := mt (fun k : _ ∧ _ => And.intro k.1 (.inr k.2)) h; unfold Seen segOf; split_ifs <;> omega
  have l : ownLast t 0 = t % 8192 := by have := mt (fun k : _ ∧ _ => And.intro k.1 (.inr k.2)) h; unfold ownLast; split_ifs <;> omega
  refine Eq.trans ?_ (joined_alone ok z).2
  simp [merged, joined, cuts, segs, owned, s, l, ownFirst]
end Fall

/-! ## On the slots -/
variable [Deal] {W : World} {e : Env} {a s x : ℕ}
theorem sees_own (h : Seen t j) : Sees far t (ownFirst t j) (ownLast t j) := .inl ⟨j, h, rfl, rfl⟩
variable (ok : Deal.ok)
include ok
theorem sees_far (hr : r < 8192) (hl : l < pieces) (hx : x < 2) : Sees true (time a (asks l a) r) (farStart l a x) 2047 := by
  have := keys_lt (a := a) ok hl; exact .inr ⟨_, by unfold halves time; simp; omega, rfl, rfl⟩
theorem sees_cases (hs : s ≤ 1) (hr : r < 8192) {k} (h : Sees far (time a s r) o k) : let t := time a s r
    (∃ j, Seen t j ∧ o = ownFirst t j ∧ k = ownLast t j) ∨ far ∧ ∃ l < pieces, asks l a = s ∧ ∃ x < 2, o = farStart l a x ∧ k = 2047 :=
  h.imp_right fun h => (reads_cases ok hs hr (.inr h)).resolve_left fun z => by obtain ⟨σ, m, rfl, -⟩ := h; unfold halves time at *; split_ifs at m <;> omega
theorem val_cuts (hW : Based data W) (H : Here room a s r e) {up own : Ex} {f : ℕ → Ex} {F : ℕ → ℕ → ℤ} (sw : up.val W e = if far then 1 else 0)
    (h : ∀ j < 4, let t := time a s r; own.val W (update e seg j) = if Seen t j then F (ownFirst t j) (ownLast t j) else 0)
    (k : far → ∀ l < pieces, asks l a = s → ∀ x < 2, (f l).val W (update e room.slot x) = F (farStart l a x) 2047) : (gathered up (.sum seg own) f).val W e = cuts far (time a s r) F := by
  have z := val_gathered ok hW H (own := .num (F (time a s 0) r)) sw rfl k
  have p := place H.ok; rw [H.row] at p; have t := time_is (a := a) (s := s) p.2.2
  rw [gathered, Ex.val_add, segs, t.1, t.2] at z
  rw [gathered, Ex.val_add, cuts, Ex.val_sum]; exact congrArg₂ _ (sum_congr rfl fun j m => h j (mem_range.1 m)) (add_left_cancel z)
omit ok [Deal]
/-! ## The words of a segment that a row may not see -/
def topsSeen (J : Join) (step : ℤ) (past : ℕ) (t : Cell) (marks rowTop level seen : Ex) : List Ex := let n := J.weights.length; let beyond := t.number (n + 1) past
  [marks - (Ints.pow2 14 * atTop J past t + seen + t.number (n + 1 + past + 14) 13), atTop J past t * (1 - t.plane 0), beyond * (1 - t.plane n), Every.Device.oneOf t n - seen,
    level - (rowTop - .num step * (.upTo (n + 1) (fun e => .num e * t.plane e) + beyond))]
variable {J : Join} {step : ℤ} {past : ℕ} {c : Cell} {marks rowTop level seen : Ex}
theorem tops_seen (h : seen.val W e = 1) : Ints.Zero (topsSeen J step past c marks rowTop level seen) W e ↔ Ints.Zero (topsZero J step past c marks rowTop level) W e := by
  simp only [topsSeen, topsZero, Ints.zero_cons, Ex.val_sub, Ex.val_add, h, Ex.val_one]
theorem tops_unseen (h : seen.val W e = 0) (hn : 0 < J.weights.length ∧ J.weights.length ≤ 32) (fresh : ∀ n j, vals (Function.update e ⟨n, 93⟩ j) c.ixs = vals e c.ixs) (b : Bits (c.bits W e) (topsWidth J past))
    (z : Ints.Zero (topsSeen J step past c marks rowTop level seen) W e) : (atTop J past c).val W e = 0 ∧ (weighed J c).val W e = 0 := by
  unfold topsWidth at b
  have s := Bits.sum (b := c.bits W e) (n := J.weights.length + 1) fun k m => b k (by omega)
  simp only [topsSeen, Ints.zero_cons, Ex.val_sub, Ex.val_mul, Ex.val_one, Cell.val_plane, h, val_oneOf (fresh _), sub_zero] at z
  have y := (sum_eq_zero_iff_of_nonneg fun k m => (b.le (show k < _ by have := mem_range.1 m; omega)).1).1 (zero_of_le z.2.2.2.1 (by omega) (by omega))
  have t := b.spell (J.weights.length + 1 + past) 14
  refine ⟨?_, by rw [weighed, Ex.val_upTo]; exact sum_eq_zero fun k m => by rw [Ex.val_mul, Cell.val_plane, y k (by simp at m ⊢; omega), mul_zero]⟩
  have := z.2.1; rw [y 0 (by simp), sub_zero, mul_one, atTop, Cell.val_number] at this; rw [atTop, Cell.val_number]; exact zero_of_le this (by omega) (by omega)
theorem tops_blank (h : seen.val W e = 0) (fresh : ∀ n j, vals (Function.update e ⟨n, 93⟩ j) c.ixs = vals e c.ixs) (laid : Nemotron.Spells (c.bits W e) 0 []) (b : ∀ w, Bits (c.bits W e) w) (mk : marks.val W e = 0) (lv : level.val W e = rowTop.val W e) :
    Ints.Zero (topsSeen J step past c marks rowTop level seen) W e := by
  have y (k) : c.bits W e k = 0 := by
    have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (two_pow_pos j).le ((b (k + 1 + j)).le (show 0 + j < _ by omega)).1).1 (laid (k + 1)) k (by simp)
    simpa using this
  simp [topsSeen, Ints.zero_cons, atTop, h, mk, lv, val_oneOf (fresh _), y, spell, Ints.zero_nil]
end KL.Reach
