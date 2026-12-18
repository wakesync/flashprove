-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LlamaForced.lean: the rules of llama-5120 force its function. -/
import KL.LlamaBounds
import KL.LlamaCells
namespace KL.Llama
open Finset Function Spec Ints
open Nemotron hiding Row Layer cell line
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {D : Data} {X : ℕ → Row}
theorem code_bits {b w f k} (h : Bits b w) (hk : k < 11) (hw : f + 14 ≤ w := by omega) : b (f + 3 + k) = bit (spell b f 14 / 8) k := by
  rw [add_assoc, h.bit_spell (n := 14) (by omega), ← bit_div]; rfl

section
variable [Reach]
/-- The row p holds the position t of its request. -/
structure Packed (B : Batch) (L : Starts) (W : World) (a s p t : ℕ) : Prop where
  ok : B.tiled
  laid : Lays B L W
  is : p - B.start L a s p = t
theorem Packed.vals {L p} (P : Packed B L W a s p t) (H : Here B a s p e) : (atStart B).val W e = (if t = 0 then 1 else 0) ∧ (pastStart B).val W e = 1 - (if t = 0 then 1 else 0) ∧
    ∀ i key (us : List Var), (∀ v ∈ us, 3 < v.name ∧ v.name ≠ 36) → (angle B i key us).val W e = W.weights i key (t :: us.map e) := by
  have v {u f g} (hu h) := val_byPosition P.ok P.laid H.ok (u := u) hu (f := f) (g := g) h
  rw [H.card, H.slot, H.row, P.is] at v
  have r {u v} (hu : u = B.own ∨ u = B.listed) (h : v = B.span ∨ v = u) (k) : Aff.val (update e v k) (radix [v, pos]) = 32 * k + e pos := by rcases hu with rfl | rfl <;> rcases h with rfl | rfl <;> simp [mul_comm]
  exact ⟨v (g := fun t => if t = 0 then 1 else 0) (.inr rfl) fun v h k => by rw [Ex.val_tie, r (.inr rfl) h, val_num],
    v (g := fun t => 1 - if t = 0 then 1 else 0) (.inr rfl) fun v h k => by rw [Ex.val_sub, Ex.val_tie, r (.inr rfl) h, val_num]; rfl,
    fun i key us m => v (g := fun t => W.weights i key (t :: us.map e)) (.inl rfl) fun v h k => by
      rw [val_weight, vals_cons, vals_each, Ix.val_on, r (.inl rfl) h, map_update fun u x => by have := m u x; rcases h with rfl | rfl <;> simp <;> omega]⟩

/-- At a tile, the triangle picks the spans of query and key. -/
theorem sum_tile [Fold] [Folds B] (hB : B.tiled) (hW : Based (tileData B) W) (H : Here B a s t e) {k j} (hk : Near (e B.span) k) (hj : j < 32) {x : Ex} :
    ((triangle B * x).sums [B.span, Axis.keyspan B]).val W (atKey B e k j) = x.val W (update (atKey B e k j) (Axis.keyspan B) k) := by
  have H' := H.atKey hB hk hj
  have := H.span hB
  have tl := tile_to hB this.1 hk.2 hk.1; have := most_lt this.1 hk.2
  have v (l) (m : l ∈ range (B.span.top + 1)) (l') (m' : l' ∈ range ((Axis.keyspan B).top + 1)) : (triangle B).val W (update (update (atKey B e k j) B.span l) (Axis.keyspan B) l') = if l = e B.span ∧ l' = k then 1 else 0 := by
    rw [val_triangle hW ((H'.ok.update (Nat.lt_succ_iff.1 (mem_range.1 m))).update (Nat.lt_succ_iff.1 (mem_range.1 m')))]; simp [atKey, tl.1, tl.2.1]
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul]
  rw [sum_congr rfl fun l m => sum_congr rfl fun l' m' => by rw [v l m l' m'], sum_eq_single (e B.span) (by simp +contextual) (by simp; omega),
    sum_eq_single k (by simp +contextual) (by simp; omega), show e B.span = atKey B e k j B.span by simp [atKey], update_eq_self]
  simp
variable [Dial] [Dial.Sound]

theorem placed_names (i key us) : (∀ n ∈ (atStart B).names, n.kind ≠ .cell) ∧ (∀ n ∈ (pastStart B).names, n.kind ≠ .cell) ∧ ∀ n ∈ (angle B i key us).names, n.kind ≠ .cell := by
  refine ⟨fun n m => ?_, fun n m => ?_, fun n m => ?_⟩ <;> rcases position_names m with h | ⟨v, h⟩ <;> simp_all
@[simp] theorem not_atStart {j k} : ⟨.cell, j, k⟩ ∉ (atStart B).names := fun m => (placed_names 0 "" []).1 _ m rfl
@[simp] theorem not_pastStart {j k} : ⟨.cell, j, k⟩ ∉ (pastStart B).names := fun m => (placed_names 0 "" []).2.1 _ m rfl
@[simp] theorem not_angle {j k key us} : ⟨.cell, j, k⟩ ∉ (angle B i key us).names := fun m => (placed_names ..).2.2 _ m rfl
/-- No name that is read is one of two. -/
theorem apart {l : List Nm} {x y} (h : x ∉ l ∧ y ∉ l) : ∀ n ∈ l, n ∉ [x, y] := fun n m q => by simp at q; rcases q with rfl | rfl <;> tauto
end
end KL.Llama
