-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperAttend.lean: the joined attention's tables have one setting, and its rules force its update. After HybridAttend and ReachJoinOk. -/
import KL.ReachSuperRules
import KL.HybridAttend
import KL.HybridSizes
set_option linter.unusedSectionVars false
namespace KL.Super.Hybrid.Far
open Finset Function Spec Super.Axis Reach Deal
open Nemotron hiding Cut Row rectifier rectified Weight times Carries attentionWeights val_times In
open Nemotron.Axis (key keyspan c)
open Super.Attention (steps falling falling_range)
open Super.AttentionRules (gateRule fallen scores_lay steps_ok)
open Ints (Here Zero zero_append zero_cons largest first_is pow2 val_pow2)
variable {W W' : World} {i a s n r l x ρ : ℕ} {e : Env} {S V : ℕ → ℤ} {t : Cell} {y : Ex}
theorem fall_ok : fall.Ok (2 ^ 22) (2 ^ 22) := ⟨by decide, fun _ _ => ⟨falling_range.1, falling_range.2.1⟩, (falling_range (A := 0)).2.2, by decide, by decide⟩
theorem joined_range (hV : ∀ j, -2 ^ 14 ≤ V j ∧ V j < 2 ^ 14) (t) : let x : ℤ := if t < 8192 then 32 else 1; let N := fall.joined true t S 1; let M := fall.joined true t S V
    (2 ^ 44 ≤ N ∧ (t < 2 ^ 17 → x * N ≤ 2 ^ 62)) ∧ |M| ≤ N * 2 ^ 14 ∧ -2 ^ 82 ≤ x * (2 ^ 68 / (x * N)) * M ∧ x * (2 ^ 68 / (x * N)) * M ≤ 2 ^ 68 * 16383 := by
  intro x N M
  obtain ⟨⟨j1, j2⟩, j3⟩ := Fall.joined_le fall_ok (far := true) (t := t) (S := S) (V := V) (peak := 2 ^ 14)
  replace j3 : |M| ≤ N * 2 ^ 14 := j3 fun j _ => abs_le.2 ⟨(hV j).1, (hV j).2.le⟩
  have j4 := (Fall.joined_le fall_ok (far := true) (t := t) (S := S) (V := fun j => 2 * V j + 1) (peak := 2 ^ 15 - 1)).2 fun j _ => by have := hV j; rw [abs_le]; omega
  have e : fall.joined true t S (fun j => 2 * V j + 1) = 2 * M + N := by
    simp only [M, N, Fall.joined, segs, Fall.share, Fall.part, mul_add, sum_add_distrib, mul_sum, Pi.one_apply, mul_left_comm _ (2 : ℤ)]; ring
  change 2 ^ 22 * 2 ^ 22 ≤ N at j1; change N ≤ (t - 0 + 1 : ℕ) * (2 ^ 22 * 2 ^ 22) at j2; change _ ≤ N * _ at j4
  rw [e, abs_le] at j4
  have x0 : 0 < x ∧ (t < 2 ^ 17 → x * N ≤ 2 ^ 62) := by simp only [x]; split_ifs <;> omega
  have p := mul_pos x0.1 (show 0 < N by omega)
  have f := mul_nonneg x0.1.le (Int.ediv_nonneg (show (0 : ℤ) ≤ 2 ^ 68 by norm_num) p.le); have := Int.ediv_mul_le (2 ^ 68) p.ne'
  have := mul_le_mul_of_nonneg_left (abs_le.1 j3).1 f; have := mul_le_mul_of_nonneg_left (show M ≤ N * 16383 by omega) f
  exact ⟨⟨by omega, x0.2⟩, j3, by linarith, by linarith⟩
variable [Shape]
namespace Attention
variable {w : Layer} {X : ℕ → Row} {t g h k : ℕ}
theorem value_range (j) : -2 ^ 14 ≤ Hybrid.Attention.value w X j g k ∧ Hybrid.Attention.value w X j g k < 2 ^ 14 := clamp_range (by omega) _
theorem out_le : |out w X t g h k| ≤ 2 ^ 14 := by
  have := joined_range (S := Hybrid.Attention.score w X t g h) (value_range (w := w) (X := X) (g := g) (k := k)) t; simp only [out, joined, near, abs_le] at *; omega
theorem update_le (F : Kept attentionWeights w) (hk : k ≤ d.top) : |update w X t k| ≤ 1816300 * 2 ^ 18 := by
  have q := (F (two' "o" [d] [query, keyHead, c] (.length (2 ^ 18) 96 [query, keyHead])) (by listed)).2 [k] (.cons hk .nil)
  have p := sum_le_card_nsmul (range (query.top + 1)) _ _ fun h _ => sum_le_card_nsmul (range (keyHead.top + 1)) _ _ fun g _ => squares_le (n := 128) fun c _ => out_le (w := w) (X := X) (t := t) (g := g) (h := h) (k := c)
  simp only [update, line, along, List.foldr, ← sum_product', card_range, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, tops_cons, tops_nil, volume_cons, volume_nil, mul_one] at p q ⊢
  exact cauchy_scaled ⟨by omega, by positivity, by omega⟩ (by omega) q
end Attention
namespace AttentionRules
omit [Shape] in
theorem marks_val {A} (h : 0 ≤ A) (P : steps.Lay (t.bits W e) 0 A) (u : (atLevel t).val W e = if A = 0 then 1 else 0) : (marks t).val W e = 2 ^ 14 * (if A = 0 then 1 else 0) + if A ≤ fall.step then 1 else 0 := by
  have m : t.bits W e 31 = _ := P.marks 0 (by decide); have lo := P.low; have hi := P.high
  have k := (show ∀ k ≤ 16, (k = 0 → steps.start k + 2 ^ steps.width k = 1) ∧ (k = 1 → steps.start k = 1 ∧ steps.start k + 2 ^ steps.width k = 1 + 2 ^ 17) ∧ (2 ≤ k → 1 + 2 ^ 17 ≤ steps.start k) by decide +kernel) _ P.le
  simp only [marks, Ex.val_add, Ex.val_mul, val_pow2, u, Cell.val_plane, m, show fall.step = 2 ^ 17 from rfl]; omega
omit [Shape] in
/-- What an entry of scores gives. -/
theorem entry_is (h : (scoring t y).own.At W e) {g} (hg : y.val W e = g) (hb : |g| ≤ 2 ^ 100) : 0 ≤ g ∧ (fallen t).val W e = falling g ∧ (1 + 15 * 2 ^ 17 ≤ g → falling g = 0) ∧
    (marks t).val W e = 2 ^ 14 * (if g = 0 then 1 else 0) + if g ≤ fall.step then 1 else 0 := by
  obtain ⟨A, l0, l1, p, P, -, w, -, l3, u⟩ := scores_lay (laid_at h).1 (laid_at h).2
  obtain rfl : A = g := eq_of_near (hg ▸ p) (abs_le.2 (by omega)) (hb.trans (by norm_num))
  exact ⟨l0, w, l3, marks_val l0 P u⟩
omit [Shape] in
theorem scoring_one {D F} (h : Avoids [t.table] y) : (scoring t y).One D F := one_of fun W W' e H => by
  obtain ⟨A, p, q, u, v, g, -⟩ := scores_lay H.bits H.zero
  obtain ⟨A', p', q', u', v', g', -⟩ := scores_lay H.bits' H.zero'
  rw [H.outer _ h] at u'
  obtain rfl := same_mod u u' (abs_le.2 (by omega)) (abs_le.2 (by omega))
  refine (v.same v' H.bits H.bits' (by decide)).trans (g' := 47) (fun k h1 h2 => ?_) le_rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [g k (by omega), g' k (by omega)]
variable [Reach] [Fold] [Deal] {Y : Source} {X : ℕ → Row}
theorem one {D F} (hs : Y.named) : ∀ t ∈ tabs i Y, t.One D F := by
  simp only [tabs, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
  refine ⟨⟨Hybrid.AttentionRules.one (B := room) hs _ (.head _), Hybrid.AttentionRules.one (B := room) hs _ (.tail _ (.head _)), round_one ?_, scoring_one ?_, by simp⟩, fun l _ => scoring_one ?_⟩
  · change Avoids _ _; simp [scaled, factor, coarser, datum, words, mixed, entry, stored, cell]
  · simp [gap, top, triangle, inRow, datum, scores, stored, cell, show Avoids [⟨.cell, i, "attention/scores/table"⟩] (later room) by unfold later ahead; dsimp only; split_ifs <;> simp [foreign, triangle, datum, Batch.reads]]
  · simp [farGap, farCell, asked, asking, copy, stored, cell]
theorem fresh {k j} (n m) : vals (update e ⟨n, 93⟩ m) (entry room j k laced).ixs = vals e (entry room j k laced).ixs := by simp [entry, row]
/-- A segment's sums under the level x. -/
structure Counted (W : World) (e : Env) (marks total mix : Ex) (S V : ℕ → ℤ) (l : ℕ) (x : ℤ) : Prop where
  ge : ∀ r ≤ l, 0 ≤ x - S r
  marks : marks.val W e = 2 ^ 14 * ∑ r ∈ range (l + 1), (if x - S r = 0 then 1 else 0) + ∑ r ∈ range (l + 1), if x - S r ≤ fall.step then 1 else 0
  total : total.val W e = ∑ r ∈ range (l + 1), fall.weight (x - S r) * 1
  mix : mix.val W e = ∑ r ∈ range (l + 1), fall.weight (x - S r) * V r
/-- The world holds what the row (a, s, r) of a head reads, up to that row. -/
def Rows (i : ℕ) (W : World) (a s r g h k : ℕ) (S V : ℕ → ℤ) : Prop := Each (Deal.request a) (time a s r + 1) fun b x j t =>
  (∑ k ∈ range 128, W (cell i "attention/project/q") [a, s, r, h, g, k] * W (cell i "attention/project/k") [b, x, j, g, k] = S t ∧ |S t| ≤ 2 ^ 30) ∧ W (cell i "attention/project/v") [b, x, j, g, k] = V t
omit [Shape] [Reach] [Fold] [Deal] in
theorem flat_lays (small : ∀ n l, 2 * |W n l| < prime) : Lays room (fun _ _ _ => false) W := ⟨⟨small, nofun⟩, fun _ _ _ _ k => absurd k (by decide)⟩
omit [Shape] [Reach] [Fold] [Deal] in
theorem both_small {x y : ℤ} (h : prime ∣ x - y) (hx : 2 * |x| < prime) (hy : 2 * |y| < prime) : x = y := sub_eq_zero.1 (zero_of_small h (by have := abs_sub x y; omega))
omit [Reach] [Fold] [Deal] in
/-- A segment's words and stores. -/
theorem segment_forced {mk top level total mix total' mix' : Ex} {more} (h : (segment t mk top level more).At W e) (fr : ∀ n j, vals (update e ⟨n, 93⟩ j) t.ixs = vals e t.ixs) (hl : l ≤ 8191) {T} (hT : top.val W e = T ∧ |T| ≤ 2 ^ 61)
    (small : ∀ x ∈ [level, total', mix'], 2 * |x.val W e| < prime) (m : total' - total ∈ more ∧ mix' - mix ∈ more) (hV : ∀ r ≤ l, |V r| ≤ 2 ^ 14) (C : ∀ x, level.val W e = x → |x| ≤ 2 ^ 64 → Counted W e mk total mix S V l x) :
    (∀ r ≤ l, S r ≤ T) ∧ (atTop dropping 14 t).val W e = ∑ r ∈ range (l + 1), (if T - S r = 0 then 1 else 0) ∧
      (weighed dropping t * total').val W e = fall.share T S 1 l ∧ (weighed dropping t * mix').val W e = fall.share T S V l := by
  obtain ⟨z, y⟩ := zero_append.1 h.zero
  obtain ⟨⟨u, v⟩, w1, w2, w3⟩ := tops_forced fall_ok (past := 14) (by omega) hl fr (h.bitsOf (.head _)) z hT (small _ (.head _)) fun x a b => ⟨(C x a b).ge, (C x a b).marks⟩
  replace C := C _ u v
  have q := Fall.part_le fall_ok (V := V) (peak := 2 ^ 14) (show largest S l ≤ T from w1 _ (first_is ..).1)
  have y1 := y _ m.1; have y2 := y _ m.2
  rw [Ex.val_sub, C.total] at y1; rw [Ex.val_sub, C.mix] at y2
  exact ⟨w1, w2, congrArg₂ _ w3 (eq_of_small y1 (small _ (by simp)) ((abs_of_nonneg q.1.1).trans_le (q.1.2.trans (by omega)))), congrArg₂ _ w3 (eq_of_small y2 (small _ (by simp)) ((q.2 hV).trans (by omega)))⟩
omit [Shape] [Reach] [Fold] in
theorem val_factor (hW : Based Deal.data W) (H : Here room a s r e) : factor.val W e = if time a s r < 8192 then 32 else 1 := by
  have p := (place H.ok).2.2; rw [H.row] at p
  simp only [factor, val_coarser hW H.ok, H.card, H.slot, time]; split_ifs <;> omega
variable (ok : Deal.ok)
include ok in
theorem far_counted (hW : Based Deal.data W) (hl : l < pieces) (H : Here room a x r e) (R : Rows i W a (asks l a) r (e keyHead) (e query) (e c) S V) {u} (hx : (stored room (farLayer i l) "attention/far/top" laced).val W e = u)
    (en : ∀ e g, Ok e → (farGap i l).val W e = g → |g| ≤ 2 ^ 100 → 0 ≤ g ∧ (farWeight i l).val W e = falling g ∧ (marks (farCell i l)).val W e = 2 ^ 14 * (if g = 0 then 1 else 0) + if g ≤ fall.step then 1 else 0)
    (cp : ∀ e, Ok e → ∀ k ∈ ["k", "v"], (copy i l k).val W e = (fetched l (cell i ("attention/project/" ++ k)) [keyHead, c]).val W e) (hb : |u| ≤ 2 ^ 64) :
    Counted W e (.sums [fold, key] (marks (farCell i l))) (.sums [fold, key] (farWeight i l)) (.sums [fold, key] (farWeight i l * copy i l "v")) (S <| farStart l a x + ·) (V <| farStart l a x + ·) 2047 u := by
  have p := place H.ok; rw [H.card, H.slot, H.row] at p; have w := (reads_far (a := a) ok p.2.2 hl (show x < 2 by omega)).within; have := abs_le.1 hb
  replace R (k) (m : k < 2048) := have z := far_key ok p.1 hl x k; z.2 ▸ R _ z.1.1 _ z.1.2.1 _ (by omega) z.1.2.2 (by omega)
  have en (k) (hk : k < 64) (j) (hj : j < 32) : let e' := update (update e fold k) key j; let o := farStart l a x + (32 * k + j); let g := u - S o
      ((farWeight i l).val W e' = fall.weight g * 1 ∧ (farWeight i l * copy i l "v").val W e' = fall.weight g * V o) ∧ (marks (farCell i l)).val W e' = 2 ^ 14 * (if g = 0 then 1 else 0) + (if g ≤ fall.step then 1 else 0) ∧ 0 ≤ g := by
    intro e' o g
    have H' : Here room a x r e' := (H.update fold (Nat.le_of_lt_succ hk)).update key (Nat.le_of_lt_succ hj)
    have at' {e} (H : Here room a x r e) (k m) := (cp e H.ok k m).trans (val_fetched ok hW H.ok hl _ (fs := [keyHead, c]) (by simp))
    have := abs_le.1 (R (32 * k + j) (by omega)).1.2
    obtain ⟨g0, g1, g2⟩ := en e' g H'.ok (by
      rw [farGap, Ex.val_sub, show (stored room (farLayer i l) "attention/far/top" laced).val W e' = u by rw [← hx]; simp [e'], show g = u - _ from congrArg (u - ·) (R (32 * k + j) (by omega)).1.1.symm]
      refine congrArg (u - ·) (H'.sum c rfl fun p hp H' => ?_)
      rw [Ex.val_mul, at' H' _ (.head _), val_asked ok hW H'.ok hl, H'.card, H'.slot, stored, Ex.val_leaf, (H'.aside (x := asks l a) (Nat.lt_succ_of_le (keys_lt ok hl).1)).tok]
      simp [e', Hybrid.AttentionRules.heads]) (by simp only [g, o, abs_le]; omega)
    refine ⟨⟨g1.trans (mul_one _).symm, ?_⟩, g2, g0⟩
    rw [Ex.val_mul, g1, at' H' _ (.tail _ (.head _)), ← (R _ (by omega)).2, H'.card, H'.slot]; simp [e', g, fall]
  have sm {a : Ex} {F : ℕ → ℤ} (k : ∀ k < 64, ∀ j < 32, a.val W (update (update e fold k) key j) = F (32 * k + j)) : (a.sums [fold, key]).val W e = ∑ r ∈ range (2047 + 1), F r :=
    (sum_congr rfl fun u m => sum_congr rfl fun j m' => k u (mem_range.1 m) j (mem_range.1 m')).trans (sum_range_mul F 64 32).symm
  refine ⟨fun k m => ?_, (sm (F := fun k => 2 ^ 14 * (if u - S (farStart l a x + k) = 0 then 1 else 0) + if u - S (farStart l a x + k) ≤ fall.step then 1 else 0) fun k m j m' => (en k m j m').2.1).trans (by rw [sum_add_distrib, mul_sum]),
    sm (F := fun k => fall.weight (u - S (farStart l a x + k)) * 1) fun k m j m' => (en k m j m').1.1, sm (F := fun k => fall.weight (u - S (farStart l a x + k)) * V (farStart l a x + k)) fun k m j m' => (en k m j m').1.2⟩
  have := (en (k / 32) (by omega) (k % 32) (by omega)).2.2
  rwa [Nat.div_add_mod] at this
variable [Folds room] (hB : Seated room)
include hB in
/-- The gap of a tile's entry. -/
theorem gap_at (hW : Based (tileData room) W) (H : Here room a s r e) {k} (ht : e (tile room) = tileAt (e room.span) k) (hk : k ≤ Fold.most (e room.span)) :
    (gap i).val W e = (if 32 * k + e key ≤ r then W (cell i "attention/near/top") [a, s, r, e query, e keyHead] else 2 ^ 31 + 15 * 2 ^ 17 + 1 - 2 ^ 30) -
      ∑ j ∈ range 128, W (cell i "attention/project/q") [a, s, r, e query, e keyHead, j] * W (cell i "attention/project/k") [a, s, 32 * k + e key, e keyHead, j] := by
  have T := at_tile hB hW H.ok (flat_lays hW.small) ht hk
  simp only [gap, top, Ex.val_sub, Ex.val_add, Ex.val_mul _ (Ex.sum ..), Ex.val_mul (.num _), (T _ _).1, (T _ 0).2.1, (T 0 0).2.2, Ex.val_num]
  simp [heads, Hybrid.AttentionRules.heads, H.card, H.slot, H.row, Batch.start, Batch.first]; split_ifs <;> ring
include hB in
theorem near_counted (hW : Based (tileData room) W) (H : Here room a s r e) (R : Rows i W a s r (e keyHead) (e query) (e c) S V) {u} (hx : (stored room i "attention/near/top" laced).val W e = u)
    (en : ∀ e g, Ok e → (gap i).val W e = g → |g| ≤ 2 ^ 100 → 0 ≤ g ∧ (weight room i).val W e = falling g ∧ (1 + 15 * 2 ^ 17 ≤ g → falling g = 0) ∧ (marks (scores room i)).val W e = 2 ^ 14 * (if g = 0 then 1 else 0) + if g ≤ fall.step then 1 else 0)
    (sizes : ∀ k < 8192, ∀ j < 128, |W (cell i "attention/project/q") [a, s, r, e query, e keyHead, j]| ≤ 2 ^ 11 ∧ |W (cell i "attention/project/k") [a, s, k, e keyHead, j]| ≤ 2 ^ 12) (hb : |u| ≤ 2 ^ 64) : let seen := [tile room, keyspan room, key]
    Counted W e (.sums [tile room, key] (inRow room * marks (scores room i))) (.sums seen (triangle room * weight room i))
      (.sums seen (triangle room * weight room i * .leaf (cell i "attention/project/v") (earlier room [keyHead, c]))) (S <| time a s 0 + ·) (V <| time a s 0 + ·) r u := by
  intro seen
  have p := place H.ok; rw [H.card, H.slot, H.row] at p; have sp := span_lt hB H.ok; have hp : e pos < 32 := Nat.lt_succ_of_le (H.ok pos); have hr : 32 * e room.span + e pos = r := H.row; have := abs_le.1 hb
  replace R (k) (m : k ≤ r) := R a p.1 s p.2.1 k (by omega) rfl (by unfold time; omega)
  replace R (k) (m : k ≤ r) := (show time a s k = time a s 0 + k from rfl) ▸ R k m
  replace hx : W (cell i "attention/near/top") [a, s, r, e query, e keyHead] = u := by simpa [H.card, H.slot, H.row] using hx
  have P (k) (hk : k ≤ Fold.most (e room.span)) (j) (hj : j < 32) (e') (H' : Here room a s r e') (same : e' (tile room) = tileAt (e room.span) k ∧ e' key = j ∧ e' room.span = e room.span ∧ e' query = e query ∧ e' keyHead = e keyHead) :
      let g := u - S (time a s 0 + (32 * k + j - 0)); let q := 0 ≤ 32 * k + j ∧ 32 * k + j ≤ r
      (weight room i).val W e' = (if q then fall.weight g * 1 else 0) ∧ (marks (scores room i)).val W e' = (if q then 2 ^ 14 * (if g = 0 then 1 else 0) + (if g ≤ fall.step then 1 else 0) else 0) ∧ (q → 0 ≤ g) := by
    intro g q
    have z := gap_at (i := i) hB hW H' (same.2.2.1 ▸ same.1) (same.2.2.1 ▸ hk); have := most_lt sp.1 hk
    rw [same.2.1, same.2.2.2.1, same.2.2.2.2, hx] at z
    have b := abs_le.1 (abs_sum_le (n := 128) fun d m => abs_mul_le (sizes (32 * k + j) (by simp at this; omega) d m).1 (sizes (32 * k + j) (by simp at this; omega) d m).2)
    obtain ⟨g0, g1, g2, g3⟩ := en e' _ H'.ok z (by rw [abs_le]; omega)
    by_cases m : 32 * k + j ≤ r <;> simp only [q, m, if_true, if_false, Nat.zero_le, and_true, and_false] at g0 g1 g2 g3 ⊢
    · rw [(R _ m).1.1] at g0 g1 g3; exact ⟨g1.trans (mul_one _).symm, g3, fun _ => g0⟩
    · exact ⟨g1.trans (g2 (by omega)), by rw [g3, if_neg (by omega), if_neg (by simp only [fall]; omega)]; rfl, nofun⟩
  have tl (k) (hk : k ≤ Fold.most (e room.span)) := (tile_to hB sp.1 hk).2.2
  have P1 (k hk j hj) := P k hk j hj _ ((H.update _ (tl k hk)).update key (Nat.le_of_lt_succ hj)) (by simp)
  have P2 (k hk j hj) := (P k hk j hj _ (((H.update _ (tl k hk)).update (keyspan room) (i := k) (by have := most_lt sp.1 hk; simp at *; omega)).update key (Nat.le_of_lt_succ hj)) (by simp)).1
  refine ⟨fun k m => ?_, ((in_row hB hW H.ok _).trans (keys_from hp hr (zero_add r).symm _ (fun k => 2 ^ 14 * (if u - S (time a s 0 + k) = 0 then 1 else 0) + if u - S (time a s 0 + k) ≤ fall.step then 1 else 0) fun k m j m' => (P1 k m j m').2.1)).trans (by rw [sum_add_distrib, mul_sum]),
    (in_triangle hB hW H.ok _ fun _ => rfl).trans (keys_from hp hr (zero_add r).symm _ (fun k => fall.weight (u - S (time a s 0 + k)) * 1) P2),
    (in_triangle hB hW H.ok _ fun _ => mul_assoc ..).trans (keys_from hp hr (zero_add r).symm _ (fun k => fall.weight (u - S (time a s 0 + k)) * V (time a s 0 + k)) fun k m j m' => ?_)⟩
  · have := (P1 (k / 32) (by have := Fold.le_most (e room.span); omega) (k % 32) (by omega)).2.2
    rw [Nat.div_add_mod] at this; exact this ⟨by omega, m⟩
  · rw [P2 k m j m']
    split_ifs with q
    exacts [by rw [← (R _ (by omega)).2, mul_one]; simp [H.card, H.slot], zero_mul _]
section
variable (small : ∀ n l, 2 * |W n l| < prime) (hold : (rules i Y).Hold W)
include hold in
theorem parts (he : Ok e) : ((rowRules i).At W e ∧ (nearRules i).At W e ∧ ∀ l < pieces, (farRules i l).At W e) ∧ ∀ t ∈ tabs i Y, t.own.At W e :=
  have o := (hold e he).of_all (.head _)
  ⟨⟨o.of_all (.head _), o.of_all (.tail _ (.head _)), fun _ m => o.of_all (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 m))))⟩, fun t ht => (hold e he).of_all (.tail _ (List.mem_map_of_mem ht))⟩
include small hold
theorem bounded (he : Ok e) : |(stored room i "attention/project/q" heads).val W e| ≤ 2 ^ 11 ∧ |(stored room i "attention/project/k" [keyHead, c]).val W e| ≤ 2 ^ 12 := by
  obtain ⟨⟨o, -⟩, t⟩ := parts hold he
  have z := (laid_at o).2
  simp only [tabs, List.forall_mem_cons, List.forall_mem_append] at t z
  obtain ⟨A, -, -, -, p⟩ := clamp_lay (laid_at t.1.1).1 (laid_at t.1.1).2 (by omega) (by omega)
  obtain ⟨A', -, -, -, q⟩ := clamp_lay (laid_at t.1.2.1).1 (fun r m => (laid_at t.1.2.1).2 r (List.mem_append_left _ m)) (by omega) (by omega)
  have u := z.1.1; have v := z.1.2.1
  rw [Ex.val_sub] at u v; rw [p.1] at u; rw [q.1] at v
  exact ⟨eq_of_small u (small ..) (p.2.trans (by norm_num)) ▸ p.2, eq_of_small v (small ..) (q.2.trans (by norm_num)) ▸ q.2⟩
theorem projected (has : Has room a s n) (format : Kept attentionWeights (W.weights i)) (hx : Carries Y room W a s n X) :
    (∀ t < n, ∀ g ≤ keyHead.top, ∀ h ≤ query.top, ∀ j ≤ c.top, W (cell i "attention/project/q") [a, s, t, h, g, j] = Attention.query (W.weights i) X t g h j) ∧
    ∀ t < n, ∀ g ≤ keyHead.top, ∀ j ≤ c.top, W (cell i "attention/project/k") [a, s, t, g, j] = Attention.key (W.weights i) X t g j ∧ W (cell i "attention/project/v") [a, s, t, g, j] = Attention.value (W.weights i) X t g j := by
  refine ⟨has.index3 _ _ _ fun e he => ?_, has.index2 _ _ fun e he => ?_⟩
  all_goals
    obtain ⟨⟨o, -⟩, t⟩ := parts hold he.ok
    have z := (laid_at o).2
    simp only [tabs, List.forall_mem_cons, List.forall_mem_append] at t z
  · have v := hx.coded (i := i) he "q" (each heads) (by simp [Hybrid.AttentionRules.heads])
    have p := clamp_forces (laid_at t.1.1).1 (laid_at t.1.1).2 (v ▸ (onStream_le fun c hc j hj => sized format _ _ _ (by simp only [Hybrid.AttentionRules.heads, vals_each]; shape) ⟨_, (.head _), rfl, rfl, by simp⟩).trans (by norm_num))
    have q := z.1.1
    rw [Ex.val_sub, p.1, v] at q; rw [v] at p
    simpa [Hybrid.AttentionRules.heads, he.card, he.slot, Attention.query] using eq_of_small q (small ..) (p.2.trans (by norm_num))
  · obtain ⟨b, y⟩ := laid_at t.1.2.1
    have v (k) := hx.line (i := i) he k (each [keyHead, c])
    have u (k) (h) := (row_le (u := W.weights i k) (l := vals e (each [keyHead, c])) (hx.x_le he.row) h).trans (show _ ≤ (2 : ℤ) ^ 120 by norm_num)
    have p := clamp_forces b (fun r m => y r (List.mem_append_left _ m)) (v _ ▸ u _ fun j hj => sized format _ _ _ (by simp only [vals_each]; shape) ⟨_, (.tail _ (.head _)), rfl, rfl, by simp⟩)
    have p' := clamp_forces b (fun r m => y r (List.mem_append_right _ m)) (v _ ▸ u _ fun j hj => sized format _ _ _ (by simp only [vals_each]; shape) ⟨_, (.tail _ (.tail _ (.head _))), rfl, rfl, by simp⟩)
    have q := z.1.2.1; have q' := z.1.2.2.1
    rw [Ex.val_sub, p.1, v] at q; rw [Ex.val_sub, p'.1, v] at q'; rw [v] at p p'
    simpa [he.card, he.slot, Attention.key, Attention.value] using And.intro (eq_of_small q (small ..) (p.2.trans (by norm_num))) (eq_of_small q' (small ..) (p'.2.trans (by norm_num)))
end
omit [Reach] [Fold] [Folds room] in
theorem rows_of {w g h k} (P : Each (Deal.request a) (time a s r + 1) fun b x j t => ∀ k ≤ 127, (time a s r = t → W (cell i "attention/project/q") [a, s, r, h, g, k] = Attention.query w X t g h k) ∧
      W (cell i "attention/project/k") [b, x, j, g, k] = Attention.key w X t g k ∧ W (cell i "attention/project/v") [b, x, j, g, k] = Attention.value w X t g k) (p : a ≤ 7 ∧ s ≤ 1 ∧ r < 8192) (hk : k ≤ 127) :
    Rows i W a s r g h k (Attention.score w X (time a s r) g h) (Attention.value w X · g k) := fun b hb x hx j hj u v =>
  ⟨⟨sum_congr rfl fun d m => have := Nat.le_of_lt_succ (mem_range.1 m); congrArg₂ _ ((P a p.1 s p.2.1 r p.2.2 rfl (Nat.lt_succ_self _) d this).1 rfl) (P b hb x hx j hj u v d this).2.1,
    abs_le.2 ⟨le_trans (by norm_num) Attention.score_range.1, Attention.score_range.2⟩⟩, (P b hb x hx j hj u v k hk).2.2⟩
include ok in
theorem ties_le : ties ≤ 17 ∧ 8192 * Deal.n ≤ 2 ^ ties := ⟨Nat.size_le.2 (by have := (chunk_lt (a := 0) (s := 0) ok).2; omega), by have := Nat.lt_size_self (8192 * Deal.n - 1); unfold ties; omega⟩
include ok hB
/-- **The rules force the joined output.** -/
theorem out_is (hW : Based (tileData room ++ Deal.data) W) (hold : (rules i Y).Hold W) (H : Here room a s r e) (R : Rows i W a s r (e keyHead) (e query) (e c) S V) (hV : ∀ j, -2 ^ 14 ≤ V j ∧ V j < 2 ^ 14) :
    W (cell i "attention/average/o") [a, s, r, e query, e keyHead, e c] = joined S V (time a s r) := by
  have hD := hW.mono (List.subset_append_right ..); have hT := hW.mono (List.subset_append_left ..)
  have p := place H.ok; rw [H.card, H.slot, H.row] at p
  obtain ⟨⟨h0, nr, -⟩, tb⟩ := parts hold H.ok
  obtain ⟨w, y⟩ := laid_at h0
  have tie := (ties_le ok).1; have tp := w.spell 0 31; have hV' (j) : |V j| ≤ 2 ^ 14 := abs_le.2 ⟨(hV j).1, (hV j).2.le⟩
  simp only [List.forall_mem_append, List.forall_mem_cons] at y
  obtain ⟨⟨-, -, -, y0, y1, y2, y3, -⟩, y4⟩ := y
  obtain ⟨T, hT', bd⟩ : ∃ T, (rowTop i).val W e = T ∧ |T| ≤ 2 ^ 61 := by
    rw [Ex.val_sub, Ex.val_sub, Cell.val_number, Ex.val_num] at y0
    exact ⟨_, eq_of_small y0 (hW.small ..) (by rw [abs_le]; omega), by rw [abs_le]; omega⟩
  have own := segment_forced (S := (S <| time a s 0 + ·)) (V := (V <| time a s 0 + ·)) nr fresh (show r ≤ 8191 by omega) ⟨hT', bd⟩ (by simp [hW.small])
    ⟨.tail _ (.head _), .tail _ (.tail _ (.head _))⟩ (fun _ _ => hV' _) fun x u v => near_counted hB hT H R u (fun e g he a b => have q := parts hold he; have z := entry_is (q.2 _ (List.mem_append_left _ (by listed))) a b
      ⟨z.1, eq_of_small (z.2.1 ▸ Ex.val_sub .. ▸ (zero_append.1 q.1.2.1.zero).2 _ (.head _)) (hW.small ..) (by have := falling_range (A := g); rw [abs_le]; omega), z.2.2⟩)
      (fun k hk j hj => by
        obtain ⟨e', H'⟩ : ∃ e', Here room a s k e' ∧ e' keyHead = e keyHead := ⟨update (update e room.span (k / 32)) pos (k % 32), ⟨(H.ok.update (by simp; omega)).update (by simp; omega), by simp [H.card], by simp [H.slot], by simp [row]; omega⟩, by simp⟩
        exact ⟨by simpa [Hybrid.AttentionRules.heads, H.card, H.slot, H.row] using (bounded hW.small hold (H.update c (Nat.le_of_lt_succ hj)).ok).1,
          by simpa [H'.1.card, H'.1.slot, H'.1.row, H'.2] using (bounded hW.small hold (H'.1.update c (Nat.le_of_lt_succ hj)).ok).2⟩) v
  have far' (l) (hl : l < pieces) (q : asks l a = s) (x) (hx : x < 2) := have H' := H.aside hx; have g {e} he := (parts (e := e) hold he).1.2.2 l hl
    segment_forced (S := (S <| farStart l a x + ·)) (V := (V <| farStart l a x + ·)) (g H'.ok) fresh (show 2047 ≤ 8191 by omega) (T := T)
      ⟨by rw [val_asked ok hD H'.ok hl, H'.card, q, ← hT']; simp [rowTop, H.slot, row], bd⟩ (by simp [hW.small])
      ⟨List.mem_append_left _ (.tail _ (.head _)), List.mem_append_left _ (.tail _ (.tail _ (.head _)))⟩ (fun _ _ => hV' _) fun y v v' => far_counted ok hD hl H' (by simpa [q] using R) v
        (fun e u he a b => have z := entry_is ((parts hold he).2 _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hl)))) a b
          ⟨z.1, eq_of_small (z.2.1 ▸ Ex.val_sub .. ▸ (zero_append.1 (g he).zero).2 _ (List.mem_append_left _ (.head _))) (hW.small ..) (by have := falling_range (A := u); rw [abs_le]; omega), z.2.2.2⟩)
        (fun e he k m => both_small (Ex.val_sub .. ▸ (zero_append.1 (g he).zero).2 _ (List.mem_append_right _ (List.mem_map_of_mem m))) (hW.small ..) (by rw [val_fetched ok hD he hl _ (by simp)]; exact hW.small ..)) v'
  have s1 := val_gathered ok hD H (far := true) (up := 1) rfl (F := fun o l => ∑ r ∈ range (l + 1), if T - S (o + r) = 0 then 1 else 0) own.2.1 fun _ l a b x d => (far' l a b x d).2.1
  have s2 := val_gathered ok hD H (far := true) (up := 1) rfl (F := fun o l => fall.share T (S <| o + ·) 1 l) own.2.2.1 fun _ l a b x d => (far' l a b x d).2.2.1
  have s3 := val_gathered ok hD H (far := true) (up := 1) rfl (F := fun o l => fall.share T (S <| o + ·) (V <| o + ·) l) own.2.2.2 fun _ l a b x d => (far' l a b x d).2.2.2
  have fc := val_factor hD H
  have tm : time a s r < 2 ^ 17 := by have := chunk_lt (a := a) (s := s) ok; unfold time; omega
  have fl := segs_keys (far := true) (t := time a s r) fun k => if T - S k = 0 then 1 else 0; have fl' := Every.sum_flags (fun k => T - S (since true (time a s r) + k) = 0) (time a s r - since true (time a s r) + 1)
  have := spell_le w 31 ties 17
  rw [Ex.val_sub, Ex.val_sub, s1, Cell.val_number, Ex.val_one] at y1
  have tt : Reach.top true (time a s r) S = T := top_eq (fun o l m => (reads_cases ok p.2.1 p.2.2 m).elim (fun v => v.1 ▸ v.2 ▸ own.1) fun ⟨_, l, a, b, x, d, v⟩ => v.1 ▸ v.2 ▸ (far' l a b x d).1)
    (by have := zero_of_le y1 (by omega) (by omega); omega)
  obtain ⟨⟨j1, j2⟩, j3, j4⟩ := joined_range (S := S) hV (time a s r)
  replace j2 := j2 tm
  rw [← tt] at s2 s3
  replace s2 : (factor * joinedOf i "total" laced).val W e = _ * fall.joined true (time a s r) S 1 := congrArg₂ _ fc s2
  replace s3 : (joinedOf i "mix" heads).val W e = fall.joined true (time a s r) S V := s3
  have f := divide_forces w y4 (by simp) (by rw [s2, abs_le]; split_ifs at * <;> omega)
  rw [Ex.val_sub, s3] at y2
  have sc : (scaled i).val W e = _ := congrArg₂ (· * ·) (congrArg₂ (· * ·) fc ((Cell.val_number ..).trans (f.trans (congrArg₂ _ rfl s2)))) (eq_of_small y2 (hW.small ..) (j3.trans (by split_ifs at j2 <;> omega)))
  have := (Nemotron.AttentionRules.stored_round (tb _ (List.mem_append_left _ (by listed))) y3 (hW.small ..) (by rw [sc, Ex.val_num, abs_le]; omega)).1
  rw [sc] at this
  simpa [Hybrid.AttentionRules.heads, H.card, H.slot, H.row, joined] using this
theorem forces (hW : Based (tileData room ++ Deal.data) W) (format : Kept attentionWeights (W.weights i)) (hold : (rules i Y).Hold W) (hx : Carried Y W ρ n X) (he : At ρ n e) :
    (Hybrid.AttentionRules.update room i).val W e = Attention.update (W.weights i) X (clock e) (e d) := by
  have p := place he.ok
  refine sum_congr rfl fun h hh => sum_congr rfl fun g hg => ?_
  replace hh := Nat.le_of_lt_succ (mem_range.1 hh); replace hg := Nat.le_of_lt_succ (mem_range.1 hg)
  rw [List.foldr_nil, val_times (X := Attention.out (W.weights i) X (clock e) g h) fun j hj => ?_]; · simp
  have H : Here room _ _ _ _ := (((⟨he.ok, rfl, rfl, rfl⟩ : Here room _ _ _ e).update query hh).update keyHead hg).update c hj
  have := out_is ok hB hW hold H (by
    simpa using rows_of (w := W.weights i) (X := X) (g := g) (h := h) (fun b hb x hx' k hk u v m hm => have lt := v.trans_le (Nat.succ_le_of_lt he.row)
      have q := (projected hW.small hold (has_seats hb hx') format (hx b hb x hx' (u.trans he.request))).2 k (seats_lt.2 ⟨hk, lt⟩) g hg m hm
      ⟨fun z => z ▸ (projected hW.small hold (has_seats p.1 p.2.1) format (hx.at he)).1 _ he.inside.row g hg h hh m hm, q⟩) p hj) (Attention.value_range (w := W.weights i) (X := X) (g := g) (k := j))
  simpa [Hybrid.AttentionRules.heads, Attention.out, clock] using this
end AttentionRules
end KL.Super.Hybrid.Far
