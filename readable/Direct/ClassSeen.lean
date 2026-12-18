-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the layout's tensors read, in the text's words. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Direct.ClassSurvey
import Direct.Sane
import Direct.Match
noncomputable section
namespace Readable.Menu.Wording
open Direct List
open Finset (sum_congr prod_congr)
open scoped Classical
open KL.Lots (Sight spelt)
local notation "Num" => KL.Lots.Num
variable [Setting] {w : Wording} {u : Direct.Values} {name : String} {n i : ℕ} {is : List ℕ}
/-- The words lie in the rows u. -/
structure Seated (w : Wording) (u : Direct.Values) : Prop where
  (cards : Setting.parameters.cards = 8) (share : Setting.parameters.share = w.share) (first : w.first = firstOf)
  words : ∀ j < w.share, ∀ card < 8, wordsV [j, card] = u [2 ^ 25 * card + j, w.row]
theorem spell_val (l : List (Num × ℕ)) : (spell l).val is = digits.V (l.map (.map (·.val is) id)) := by
  rw [digits.V, foldl_map]; exact (foldl_hom (KL.Lots.Num.val is) fun _ _ => rfl).symm
omit [Setting] in
theorem spelt_single {shape} (h : InBox is shape) : spelt (shape.map ([·])) is = is := by induction h <;> simp [spelt, *]
omit [Setting] in
theorem swapped_map {α β} (f : α → β) (b l) : (swapped b l).map f = swapped b (l.map f) := by
  rcases l with _ | ⟨_, _ | _⟩ <;> cases b <;> rfl
omit [Setting] in
theorem swapped_perm {α} (b) (l : List α) : swapped b l ~ l := by
  rcases l with _ | ⟨_, _ | _⟩ <;> cases b <;> first | rfl | exact .swap ..
theorem swapped_lt {shape} (h : InBox is shape) (b) : digits.V (swapped b (is.zip shape)) < shape.prod := by
  cases b; · exact digitsV_lt h
  rcases h with _ | ⟨x, _ | ⟨y, h⟩⟩; exacts [one_pos, digitsV_lt (.cons x .nil), (digitsV_lt (.cons y (.cons x h))).trans_eq (mul_left_comm ..)]
omit [Setting] in
theorem two {a b n m : ℕ} (h : a < n) (k : b < m) : m * a + b < m * n := by nlinarith
variable (s : w.Seated u)
include s
theorem Seated.word (r : w.room name n) (lt : i < n) : wordOf name i = u [w.at name + i, w.row] := by
  obtain ⟨a, b⟩ := of_decide_eq_true r; rw [wordOf, wordNo, ← s.first, s.share, Wording.at]; generalize w.first name = x at *
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (a := _ + i) (by omega), Nat.add_div_eq_of_add_mod_lt (by rw [Nat.mod_eq_of_lt (a := i)] <;> omega),
    Nat.div_eq_of_lt (a := i) (by omega), add_zero, s.words _ (by omega) _ a, add_assoc]
theorem Seated.mask {x} (r : stays w.share x n) (le : i ≤ n) : maskValue x i = u [column x + x.step * i, w.row] := by
  obtain ⟨a, b⟩ := of_decide_eq_true r
  rw [maskValue, s.words _ ((Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _).trans_lt b) _ a, column, add_assoc]
theorem Seated.reads {k r} {W : Direct.Values} (room : ∀ q ∈ (w.reads k r).2, w.room q.1 q.2) (h : (w.reads k r).1.Holds w.row u W) :
    r.Holds wordOf fun l => (W l).valMinAbs := by
  have one {n i : ℕ} (lt : i < n) : Forall₂ (· < ·) [i] [[n]].flatten := .cons lt .nil
  cases r <;> intro l lt <;> rw [ZMod.coe_valMinAbs]
  case flat name shape b =>
    have := h l (by rwa [Wording.reads, ← flatMap_def, flatMap_singleton'])
    rw [s.word (room _ (.head _)) (swapped_lt lt b)]
    simp only [Wording.reads, spelt_single lt] at this
    simp [this, Wording.word, KL.Lots.Where.val, KL.Lots.Num.val, spell_val, swapped_map]
    congr 5; exact ext_getElem (by simp [lt.length_eq]) fun j a b => by simp at a b; simp [KL.Lots.Num.val, b]
  case single names =>
    have := h _ (one lt); simp only [Wording.reads, forall_mem_map] at this room
    simp [spelt, Wording.word, KL.Lots.Where.val, KL.Lots.Num.val, Function.comp_def] at this; rw [this]; clear this h
    split; swap; · simp
    suffices ∀ k, ((names.zipIdx k).map fun q => 2 ^ (48 * q.2) * u [w.at q.1, w.row]).sum = 2 ^ (48 * k) * _ from (this 0).trans (one_mul _)
    induction names with
    | nil => simp
    | cons a l ih => intro k; rw [foldr_cons, zipIdx_cons, map_cons, sum_cons, ih fun x m => room x (.tail _ m), s.word (room a (.head _)) one_pos]; ring_nf
  all_goals have := h _ (one lt); rw [s.word (room _ (.head _))]; · simpa [Wording.reads, spelt, Wording.word, KL.Lots.Where.val, KL.Lots.Num.val] using this
  · exact Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt lt)))
  · exact two (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt))) (Nat.div_lt_of_lt_mul (lt.trans_eq (mul_comm ..)))
  · dsimp only; omega
omit s [Setting] in
theorem address_val {η} : ∀ A, (address A η).val is = bitIndex A fun v => (η v).val is
  | [] => rfl | _ :: A => congrArg (_ + ·) (address_val A)
omit s [Setting] in
theorem card_val {η y} : (card η y).val is = y.card fun v => (η v).val is := by unfold card Tiled.card; split; rfl; cases y.shared <;> rfl
omit s [Setting] in
theorem wide_val {η y} : (fun v => (wide η y v).val is) = y.wide fun v => (η v).val is := funext fun v => by
  unfold wide Tiled.wide; split_ifs; rfl; rfl; cases y.shared; rfl; dsimp only [Option.elim]; split <;> rfl
variable {T : Tree} {x : Area}
omit s [Setting] in
theorem tiles_eq (f : w.areaFits T x) : (w.bare T x).high = x.places / 2 ^ x.tile ∧ (w.bare T x).tiles = x.tiles := by
  obtain ⟨a, b, -⟩ := of_decide_eq_true f
  exact ⟨a ▸ rfl, by rw [Area.tiles, a, Nat.mul_div_assoc _ (pow_dvd_pow 2 b)]; rfl⟩
theorem Seated.labels (f : w.areaFits T x) (pos : x.tile ≠ 0) {t} (lt : t < x.tiles) :
    (∀ n < x.tensors.length, (w.bare T x).hotAt w.row u n t = x.hot n t) ∧ ∀ b < x.bits - x.tile, ∀ e < 2, (w.bare T x).digit w.row u b e t = x.digit b e t := by
  obtain ⟨-, -, -, -, a⟩ := of_decide_eq_true f; rw [if_neg pos] at a
  simp only [KL.Lots.Yard.hotAt, KL.Lots.Yard.digit, (tiles_eq f).2]
  exact ⟨fun _ n => (s.word a.1.1 (two n lt)).symm,
    fun _ b _ e => (s.word a.1.2 (two (two b e) lt)).symm⟩
theorem Seated.holds (f : w.areaFits T x) (pos : x.tile ≠ 0) {t} (lt : t < x.tiles) {bits y} (m : n ∈ x.tensors.map (·.2)) (le : bits ≤ x.bits) :
    (w.bare T x).holds w.row u ((x.tensors.map (·.2)).idxOf n) (bits - x.tile) y t = x.holds bits n y t :=
  congrArg₂ _ ((s.labels f pos lt).1 _ ((idxOf_lt_length_of_mem m).trans_eq (length_map _)))
    (prod_congr rfl fun _ b => (s.labels f pos lt).2 _ ((Finset.mem_range.1 b).trans_le (by omega)) _ (Nat.mod_lt _ two_pos))
omit s [Setting] in
theorem bits_le {bits} (m : (bits, n) ∈ x.tensors) : bits ≤ x.bits := by
  rw [Area.bits, foldl_max]; exact le_max_of_le_right (le_max?_getD_of_mem (mem_map_of_mem (f := (·.1)) m))
theorem Seated.lies (f : w.areaFits T x) {η y bits} (m : (bits, n) ∈ x.tensors) : let ξ v := (η v).val is
    (w.lies η y T x bits n).val w.row u is = x.entry (T.tiles.cell u (y.card ξ) · · (y.word ξ)) bits n (y.place ξ) := by
  intro ξ
  unfold Wording.lies Area.entry; split_ifs with z <;>
    simp only [KL.Lots.Where.val, KL.Lots.Num.val, KL.Lots.Yard.cell, card_val, address_val, wide_val, Tiles.cell, s.cards, tiles_eq f]
  · rfl
  exact sum_congr rfl fun t lt => by rw [s.holds f z (Finset.mem_range.1 lt) (mem_map_of_mem m) (bits_le m)]; rfl
section
omit s
variable {η : Axis → ℕ}
omit [Setting] in
theorem fold_index (a : ℕ) (l) : ∀ A : Axes, ((A.map η ++ l).zip (sizes A)).foldl (fun high d => d.2 * high + d.1) a = Readable.volume A * a + index A η
  | [] => by simp [sizes]
  | x :: A => (fold_index _ l A).trans (by simp [index]; ring)
omit [Setting] in
theorem spelt_groups : ∀ g : List Axes, spelt (g.map sizes) ((Readable.bare g.flatten).map η) = g.map fun A => index (Readable.bare A) η
  | [] => rfl
  | A :: g => by
    rw [map_cons, flatten_cons, bare_append, map_append, spelt, drop_left' (by simp [sizes]), spelt_groups g, ← sizes_bare, fold_index]; simp
omit [Setting] in
theorem unflat_index (r : InRange η) : ∀ {A : Axes}, 0 < Readable.volume A → speltBy A (index A η) = fun v => if v ∈ A then η v else 0
  | [], _ => rfl
  | a :: A, h => by
    have p : 0 < Readable.volume A := Nat.pos_of_mul_pos_left h
    have := index_lt r p
    rw [speltBy, index, Nat.mul_add_mod, Nat.mul_add_div p, Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this, unflat_index r p]
    funext v; by_cases e : v = a <;> simp [e]
omit [Setting] in
theorem digit_val (A : Axes) (v) : (KL.Lots.Num.digit (A.idxOf v)).val (A.map η) = if v ∈ A then η v else 0 := by
  rw [KL.Lots.Num.val, getD_eq_getElem?_getD, getElem?_map]
  split; · rw [getElem?_idxOf ‹_›]; rfl
  rw [idxOf_eq_length ‹_›]; simp
end
/-- **A weight** is its masks times the tensor in tiles. -/
theorem Seated.sight (f : ∀ x ∈ T.areas, w.areaFits T x) {j k axes} {cut : List ℕ × Bool} {W : Direct.Values} (c : w.shapeFits T j axes cut.1)
    (h : (w.sight T j k (groupsOf cut axes)).Holds w.row u W) {η} (r : InRange η) :
    W ((groupsOf cut axes).map fun A => index (Readable.bare A) η) = ind (Alive axes η) * T.tensor u [j, index (Readable.bare axes) η] := by
  obtain ⟨len, head, each⟩ := of_decide_eq_true c
  have perm : (groupsOf cut axes).flatten ~ axes := by
    rw [groupsOf, flatten_splitLengths _ _ (by rw [(swapped_perm ..).length_eq, len])]; exact swapped_perm ..
  generalize groupsOf cut axes = g at *
  have val v : (KL.Lots.Num.digit ((Readable.bare g.flatten).idxOf v)).val ((Readable.bare g.flatten).map η) = if v ∈ Readable.bare axes then η v else 0 :=
    (digit_val ..).trans (if_congr (perm.map _).mem_iff rfl rfl)
  have lt a (m : a ∈ axes) : η a.bare < a.size := r a.bare (each a m).1
  have := h ((Readable.bare g.flatten).map η) (by
    rw [show (w.sight T j k g).groups.flatten = g.flatten.map Axis.size from map_flatten.symm, Readable.bare, map_map, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]; exact fun a m => lt a (perm.subset m))
  rw [Wording.sight, spelt_groups] at this; rw [this, ind, ite_mul, one_mul, zero_mul]
  refine if_congr ?_ ?_ rfl
  · simp only [forall_mem_flatMap, forall_mem_map, perm.mem_iff, Alive, Mask.On]
    refine forall₄_congr fun a m x k => ?_
    rw [s.mask ((each a m).2 x k) (Nat.le_pred_of_lt (lt a m)), KL.Lots.Num.val, KL.Lots.Num.val, KL.Lots.Num.val, val, if_pos (mem_bare m)]
  rw [Tree.tensor, getElem!_cons_zero, getElem!_cons_succ, getElem!_cons_zero, head,
    unflat_index r (by rw [volume_bare]; exact prod_pos (forall_mem_map.2 fun a m => (each a m).1)), ← funext val]
  simp only [flatMap, map_flatten, sum_flatten, map_map, Function.comp_def, Tree.entry, Tiles.tile, Tiles.read, ← List.sum_map_mul_left]
  refine congrArg _ (map_congr_left fun q _ => congrArg _ (map_congr_left fun x m => congrArg _ (map_congr_left fun y k => ?_)))
  obtain ⟨k, e⟩ := List.mem_filter.1 k
  rw [if_pos nofun, s.lies (f x m) (of_decide_eq_true e ▸ k)]
end Readable.Menu.Wording
