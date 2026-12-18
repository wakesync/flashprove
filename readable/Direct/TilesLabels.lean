-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Words and the labels of tiles, as arrays. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Direct.TilesMeaning
import Direct.Gives
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset Sumcheck
variable {α β : Type} {m : V α} {p q : α → Prop}
theorem digit_pair {a b n m : ℕ} (h : a < n) (k : b < m) : m * a + b < n * m ∧ (m * a + b) / m = a ∧ (m * a + b) % m = b := by
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k]; exact ⟨by nlinarith, rfl, rfl⟩
/-- It fails or returns at once. -/
def AtOnce (m : V α) (p : α → Prop) : Prop := m = V.fail ∨ ∃ a, m = pure a ∧ p a
namespace AtOnce
theorem pure {a} (h : p a) : AtOnce (pure a) p := .inr ⟨a, rfl, h⟩
theorem bind {f : α → V β} {r} (h : AtOnce m p) (g : ∀ a, p a → AtOnce (f a) r) : AtOnce (m >>= f) r := by
  obtain rfl | ⟨a, rfl, u⟩ := h; exacts [.inl rfl, g a u]
theorem mono (h : AtOnce m p) (g : ∀ a, p a → q a) : AtOnce m q := h.imp_right (.imp fun a => .imp_right (g a))
theorem require {b : Prop} : AtOnce (V.require b) fun _ => b := by
  by_cases h : b; exacts [.inr ⟨(), funext₂ fun _ _ => if_pos h, h⟩, .inl (funext₂ fun _ _ => if_neg h)]
theorem mapM {l : List α} {f : α → V β} {r : α → β → Prop} (h : ∀ a ∈ l, AtOnce (f a) (r a)) : AtOnce (l.mapM f) (List.Forall₂ r l) := by
  induction l with
  | nil => exact pure .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind fun _ x => (ih fun a m => h a (.tail _ m)).bind fun _ y => pure (.cons x y)
theorem mapM_eq {l : List α} {f : α → V β} {g : α → β} (h : ∀ a ∈ l, AtOnce (f a) (· = g a)) : AtOnce (l.mapM f) (· = l.map g) :=
  (mapM h).mono fun _ e => by clear h; induction e <;> simp_all
theorem flatMapM {l : List α} {f : α → V (List β)} {g : α → List β} (h : ∀ a ∈ l, AtOnce (f a) (· = g a)) : AtOnce (l.flatMapM f) (· = l.flatMap g) := by
  induction l with
  | nil => exact pure rfl
  | cons a l ih => rw [List.flatMapM_cons]; exact (h a (.head _)).bind fun _ x => (ih fun a m => h a (.tail _ m)).bind fun _ y => pure (x ▸ y ▸ rfl)
theorem makes (h : AtOnce m p) : Makes m p := by obtain rfl | ⟨a, rfl, u⟩ := h; exacts [.fail, .pure u]
variable [Setting]
theorem gives [Judge] (h : AtOnce m p) : Sumcheck.Gives m p := by obtain rfl | ⟨a, rfl, u⟩ := h; exacts [fun _ => wp_fail, gives_pure u]
theorem classOnly (h : AtOnce m p) : AtOnce m.classOnly p := by unfold V.classOnly; split; exacts [h, .inl rfl]
theorem vector {n} {f : ℕ → F} : AtOnce (V.define ⟨[n], onFirst fun i => onNone (f i)⟩) fun w => w.shape = [n] ∧ ∀ i < n, w [i] = f i :=
  pure ⟨rfl, fun _ h => if_pos (.cons (Nat.le_pred_of_lt h) .nil)⟩
theorem eqArray {r n} (one : n = 1 → r = []) : AtOnce (eqArray.V r n) fun w => w.shape = [n] ∧ ∀ i < n, w [i] = eqAtV r i := by
  unfold eqArray.V; split
  · obtain rfl := one ‹_›; subst n; exact pure ⟨rfl, fun _ _ => rfl⟩
  · exact vector.bind fun _ h => pure h
end AtOnce
variable [Setting] {name : String} {n : ℕ} {x : Area}
theorem once_firstWord : let p := Setting.parameters
    AtOnce (firstWord.V name n) fun first => p.words.lookup name = some (first, n) ∧ first + n ≤ p.share * p.cards := by
  refine AtOnce.bind (.pure (p := (· = _)) rfl) ?_; rintro _ rfl
  cases Setting.parameters.words.lookup name; · exact .inl rfl
  exact AtOnce.require.bind fun _ h => have := of_decide_eq_true h; .pure ⟨this.1 ▸ rfl, this.2⟩
theorem once_word : AtOnce (word.V name n) fun w => w.shape = [n] ∧ ∀ j < n, w [j] = wordOf name j := by
  refine once_firstWord.bind fun first ⟨e, le⟩ => (AtOnce.pure (p := (· = _)) rfl).classOnly.bind ?_; rintro _ rfl
  refine AtOnce.vector.mono fun w => .imp_right fun h j lt => (h j lt).trans ?_
  simp only [wordOf, wordNo, firstOf, e, wordsLeaf, Option.getD_some, List.getElem!_cons_zero, List.getElem!_cons_succ]
  generalize Setting.parameters.share = s at *
  split; swap; · exact sum_split (by rw [mul_comm]; omega) fun card i => wordsV [i, card]
  have a : (first + j) / s = first / s := le_antisymm (‹_ = _› ▸ Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))
  have := Nat.div_add_mod (first + j) s; have := Nat.div_add_mod first s
  rw [a] at *; rw [show (first + j) % s = first % s + j by omega]
theorem once_labels : AtOnce (Area.labels.V x) fun y => y.1.shape = [x.tensors.length, x.tiles] ∧ y.2.shape = [x.bits - x.tile, 2, x.tiles] ∧
    ∀ t < x.tiles, (∀ s < x.tensors.length, y.1 [s, t] = x.hot s t) ∧ ∀ b < x.bits - x.tile, ∀ e < 2, y.2 [b, e, t] = x.digit b e t :=
  once_word.bind fun _ h => once_word.bind fun _ g => .pure ⟨rfl, rfl, fun _ t => ⟨fun _ s => h.2 _ (digit_pair s t).1,
    fun _ b _ e => g.2 _ (digit_pair (digit_pair b e).1 t).1⟩⟩
/-- A label's bits from the first on, under eq at r. -/
def labelAt (D : ℕ → ℕ → F) (r : List CoinV) (first := 0) : F := ((r.zipIdx first).map fun q => ∑ e ∈ range 2, eqAtV [q.1] e * D q.2 e).prod
theorem labelAt_eq (D r first) : labelAt D r first = ∑ y ∈ range (2 ^ r.length), eqAtV r y * ∏ b ∈ range r.length, D (first + b) (y / 2 ^ b % 2) := by
  induction r generalizing first with
  | nil => simp [labelAt]
  | cons k r ih =>
    rw [labelAt, List.zipIdx_cons, List.map_cons, List.prod_cons, ← labelAt, ih, List.length_cons, pow_succ, sum_range_mul, mul_comm, sum_mul_sum]
    refine sum_congr rfl fun y u => sum_congr rfl fun e m => ?_
    have := (digit_pair (mem_range.1 u) (mem_range.1 m)).2
    simp only [prod_range_succ', eqAtV_cons, pow_succ', ← Nat.div_div_eq_div_mul, this, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (mem_range.1 m),
      eqAtV_nil, add_assoc, add_comm 1, add_zero]
    ring
theorem labelAt_append (D r r' first) : labelAt D (r ++ r') first = labelAt D r first * labelAt D r' (first + r.length) := by
  simp only [labelAt, List.zipIdx_append, List.map_append, List.prod_append]
theorem labelAt_ones {D r first} {a : F} (h : ∀ b < first + List.length r, first ≤ b → ∀ e < 2, a * D b e = a) : a * labelAt D r first = a := by
  induction r generalizing first with
  | nil => simp [labelAt]
  | cons k r ih =>
    have := h first (by simp) le_rfl
    rw [labelAt, List.zipIdx_cons, List.map_cons, List.prod_cons, ← labelAt, mul_left_comm, ih fun b u v => h b (by simp; omega) (by omega)]
    simp only [sum_range_succ, sum_range_zero, eqAtV_cons, eqAtV_nil]; norm_num
    linear_combination (1 - k.val 0) * this 0 two_pos + k.val 0 * this 1 one_lt_two
theorem once_onTiles {coefs r} (mem : ∀ q ∈ coefs, q.1 ∈ x.tensors.map (·.2)) : AtOnce (Area.onTiles.V x coefs r) fun on => on.shape = [x.tiles] ∧ ∀ t < x.tiles,
    on [t] = (coefs.map fun q => q.2 * (x.hot ((x.tensors.map (·.2)).idxOf q.1) t * labelAt (x.digit · · t) (r.take (x.bits - x.tile)))).sum := by
  refine once_labels.bind fun y ⟨_, _, h⟩ => (AtOnce.mapM fun _ _ => .vector).bind fun fs a => AtOnce.vector.bind fun C b =>
    AtOnce.vector.mono fun w => .imp_right fun g t lt => (g t lt).trans ?_
  have : (fs.map (· [t])).prod = labelAt (x.digit · · t) (r.take (x.bits - x.tile)) := congrArg _ <| List.forall₂_eq_eq_eq ▸
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.Forall₂.flip (List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 a).imp_right fun u q f m =>
      ((u m).2 t lt).trans (sum_congr rfl fun e v => congrArg _ ((h t lt).2 _ (by
        have := List.mem_zipIdx (List.of_mem_zip m).1; simp at this; omega) e (mem_range.1 v)))))))
  rw [this, sum_congr rfl fun s m => by rw [b.2 s (mem_range.1 m), (h t lt).1 s (mem_range.1 m)]]
  clear b; induction coefs with
  | nil => simp
  | cons q l ih =>
    have : _ < x.tensors.length := (List.idxOf_lt_length_of_mem (mem q (.head _))).trans_eq (List.length_map _)
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih fun q m => mem q (.tail _ m)]
    simp [this, mul_assoc]
/-- On tiles of a tensor, the label's further bits don't count. -/
theorem hot_label {bits t r} (pad : x.Padded) (pos : 0 < x.tile) (one : (x.tensors.map (·.2)).Nodup) (mem : (bits, n) ∈ x.tensors) (lt : t < x.tiles)
    (long : x.bits - x.tile ≤ List.length r) : x.hot ((x.tensors.map (·.2)).idxOf n) t * labelAt (x.digit · · t) (r.take (x.bits - x.tile)) =
    ∑ y ∈ range (2 ^ (bits - x.tile)), eqAtV (r.take (bits - x.tile)) y * x.holds bits n y t := by
  have le : bits ≤ x.bits := by rw [Area.bits, List.foldl_max]; exact le_max_of_le_right (List.le_max?_getD_of_mem (List.mem_map_of_mem (f := (·.1)) mem))
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem mem
  have idx : (x.tensors.map (·.2)).idxOf n = i := by have := one.idxOf_getElem i (by simpa); rwa [List.getElem_map, e] at this
  have len : (r.take (bits - x.tile)).length = bits - x.tile := List.length_take_of_le (by omega)
  rw [← List.take_append_drop (bits - x.tile) (r.take _), List.take_take, min_eq_left (by omega), labelAt_append,
    mul_left_comm, labelAt_ones, labelAt_eq, len, sum_mul]
  · exact sum_congr rfl fun y _ => by simp only [Area.holds, zero_add]; ring
  · exact fun b u v => idx ▸ pad pos ((bits, n), i) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi, e])) t lt b (by simp at u; omega) (by dsimp only; omega)
end Readable.Direct
