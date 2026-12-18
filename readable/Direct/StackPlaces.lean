-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the move over columns leaves of the claims on a kept oracle. -/
import Direct.StackMath
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
open Sumcheck
theorem sum_related {α β} {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) {f : α → F} {g : β → F} (e : ∀ a b, R a b → g b = f a) :
    (m.map g).sum = (l.map f).sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [e _ _ a, ih]
theorem sum_listed {α ι} (S : Finset ι) (l : List α) (f : α → ι → F) : ∑ i ∈ S, (l.map (f · i)).sum = (l.map fun a => ∑ i ∈ S, f a i).sum := by
  induction l <;> simp [sum_add_distrib, *]
theorem parts_eq (l : List (ℕ × ℕ)) : (l.zip (l.scanl (· + ·.1) 0)).zipIdx =
    (List.range l.length).map fun p => ((l[p]!, ((l.take p).map (·.1)).sum), p) := List.ext_getElem (by simp) fun p a _ => by
  have : p < l.length := by simpa using a
  simp [this, List.sum_eq_foldl, List.foldl_map, -List.map_take]
theorem eq_split {r y high W} (pow : W = 2 ^ log2 W) (a : OnAxis r y 1 0 (high * W)) {h e} (u : h < high) (v : e < W) :
    Reduced.eq.V y 1 (W * h + e) = eqAtV (coinsAt r 0 W) e * if high = 1 then 1 else eqAtV (y.points[1]!.drop (log2 W)) h := by
  have le : log2 W ≤ log2 (high * W) := Nat.clog_mono_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have cut : coinsAt r 0 W = (coinsAt r 0 (high * W)).take (log2 W) := by simp [coinsAt, List.take_take, le]
  have len : (coinsAt r 0 W).length = log2 W := by rw [cut, List.length_take, a.length, min_eq_left le]
  have := eqAtV_append (r := coinsAt r 0 W) (r' := (coinsAt r 0 (high * W)).drop (log2 W)) (low := e) h (by rwa [len, ← pow])
  rw [len, ← pow, cut, List.take_append_drop] at this
  rw [a.eq _ (below u v), a.points, this, ← cut]; split; swap; rfl
  subst high; rw [List.drop_of_length_le (by rw [a.length, one_mul])]; rfl
theorem wp_placeWeights [Judge] {k : Kept.V} {left : List (RowClaim.V × Reduced.V)} {places width : ℕ} {r : List CoinV}
    (pow : width = 2 ^ log2 width) (h : ∀ q ∈ left, q.1.place = Kept.place.V k ∧ OnAxis r q.2 1 0 (Arr.size.V q.1.b)) :
    wp (Kept.placeWeights.V k left places width) s fun w s' => s' = s ∧ w.shape = [c, c * k.rows, places] ∧
      ∀ [Decoding] (z : Stack.V) (onLimb onWord : ℕ → F) first, z.width = width → (∀ e < width, onWord e = eqAtV (coinsAt r 0 width) e) →
        (∀ q ∈ left, ∀ l < z.limbs, Reduced.eq.V q.2 2 l = onLimb l) →
        (left.map fun q => q.2.owed (columnsAt q.1.b z.limbs q.1.onLimb first) fun _ => claimColumns z q.1).sum =
          (Summand.dense.V w.toArrV 1).value fun _ => keptPlaces z onLimb onWord k.first k.rows := by
  let term (q : RowClaim.V × Reduced.V) (card i : ℕ) : F := let high := Arr.size.V q.1.b / width
    ∑ line ∈ range q.1.a.shape[1]!, ∑ h ∈ range high, (if i = q.1.tensor.first / width + high * line + h then (1 : F) else 0) *
      Reduced.coef.V q.2 0 * Reduced.eq.V q.2 0 card * q.1.a [card, line] * if high = 1 then 1 else eqAtV (q.2.points[1]!.drop (log2 width)) h
  let part (x : ((ℕ × ℕ) × ℕ) × ℕ) (card row place : ℕ) : F := ∑ r ∈ range x.1.1.1, ∑ j ∈ range (x.1.1.2 / width),
    ((if row = x.1.2 + r then 1 else 0) * if place = j then 1 else 0) *
      ((left.filter (·.1.tensor.part = x.2)).map (term · card (x.1.1.2 / width * r + j))).sum
  refine wp_bind (wp_pure (wp_bind (wp_require fun ok => wp_then (wp_mapM_each (· = s)
    (fun x g => ∀ card < c, g card = part x card) rfl fun x _ _ e => wp_then (wp_mapM_each (· = s) (fun q g => g = term q) e fun q _ _ e =>
      wp_bind (wp_eqArray_if fun W _ hW => wp_pure ⟨?_, e⟩)) fun terms _ ⟨rel, e⟩ => wp_bind (wp_define fun w _ hw => wp_pure ⟨?_, e⟩))
    fun parts _ ⟨rel, e⟩ => wp_define fun w shape hw => ⟨e, shape, fun z onLimb onWord first wide word limb => ?_⟩)))
  · exact funext₂ fun card i => sum_congr rfl fun _ _ => sum_congr rfl fun h m => by rw [hW h (mem_range.1 m)]
  · refine fun card u => funext₂ fun row place => sum_congr rfl fun r a => sum_congr rfl fun j b => congrArg _ ?_
    exact (hw _ (.cons u (.cons (below (mem_range.1 a) (mem_range.1 b)) .nil))).trans (sum_related rel fun _ _ e => e ▸ rfl)
  obtain ⟨fits, each⟩ := of_decide_eq_true ok
  obtain ⟨room, runs, -⟩ := of_decide_eq_true fits
  have each q m := of_decide_eq_true (List.all_eq_true.1 each q m)
  have lt q (m : q ∈ left) : q.1.tensor.part < k.parts.length := by
    by_contra a; simpa [List.getElem?_eq_none (not_lt.1 a)] using (each q m).2.2
  have pos : 0 < width := pow ▸ Nat.two_pow_pos _
  rw [value_dense shape, ← sum_byPart left _ lt, sum_congr rfl fun card a => sum_congr rfl fun row b => sum_congr rfl fun place d => by
    rw [(hw _ (.cons (mem_range.1 a) (.cons (mem_range.1 b) (.cons (mem_range.1 d) .nil)))).trans (sum_related rel
      (f := (part · card row place)) (g := (· card row place)) fun _ _ e => by rw [e _ (mem_range.1 a)]), parts_eq, List.map_map, ← List.sum_map_mul_right]]
  simp only [sum_listed]
  refine sum_congr rfl fun p u => ?_
  have u := mem_range.1 u
  obtain ⟨run, n, columns⟩ := runs k.parts[p]! (by simp [u])
  have en : k.parts[p]!.2 / width = n := by rw [columns, Nat.mul_div_cancel_left _ pos]
  simp only [Function.comp, part, en]
  rw [sum_congr rfl fun card _ => sum_part ((take_room _ u).trans room) (Nat.le_of_mul_le_mul_left (by rwa [← columns, mul_comm]) pos)
    (fun i => ((left.filter (·.1.tensor.part = p)).map (term · card i)).sum) fun row place => keptPlaces z onLimb onWord k.first k.rows [card, row, place]]
  simp only [← List.sum_map_mul_right, sum_listed]
  refine congrArg _ (List.map_congr_left fun q m' => ?_)
  obtain ⟨m, e⟩ := List.mem_filter.1 m'
  obtain rfl := of_decide_eq_true e
  obtain ⟨⟨high, size⟩, ⟨a, start⟩, fit⟩ := each q m
  obtain ⟨place, axis⟩ := h q m
  subst wide; rw [mul_comm] at size; rw [size] at axis
  rw [owed_claim (n := n) size start (by rw [place]; exact columns) (limb q m) fun h u e v => by rw [eq_split pow axis u v, ← word e v], place]
  refine sum_congr rfl fun card _ => ?_
  simp only [term, size, start, Nat.mul_div_cancel _ pos, Nat.mul_div_cancel_left _ pos, sum_mul]
  refine .symm (sum_comm.trans (sum_congr rfl fun line v => sum_comm.trans (sum_congr rfl fun h w => ?_)))
  have : a + high * line + h < k.parts[q.1.tensor.part]!.1 * n := by
    have := below (mem_range.1 v) (mem_range.1 w)
    rw [List.getElem?_eq_getElem u, ← getElem!_pos, Option.any_some, decide_eq_true_eq, columns, size, start] at fit
    exact Nat.lt_of_mul_lt_mul_left (a := z.width) (by nlinarith)
  simp only [mul_assoc]; exact sum_tied this _
end Readable.Direct
