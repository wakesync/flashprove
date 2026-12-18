-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The declared weights of a batch with all kinds are those of its world. After Dyadic/Weighed and Lodged. -/
import Dyadic.Lodged
import Mixed.Renders
import Mixed.Weights
import Mixed.Names
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec Readable.Model Model List Readable.Bfloat Bfloat
variable [M : Readable.Mixed]
theorem Grounded.booked {X D W name} {k : Nm} {gs : List Axes} {η} (h : Grounded X M.sizes D W) (e : X.Z = M.frame)
    (v : X.ends.lines = Readable.volume embeddingLines) (m : (name, k, gs.map Readable.volume ++ [4]) ∈
      Bfloat.weightNames Readable.Mixed.kinds Readable.Mixed.more) (read : k.key ≠ "all/tenants")
    (p : ∀ A ∈ gs, 0 < Readable.volume A) (r : InRange η) :
    W { k with kind := .long } (gs.map (index · η)) / 2 ^ 133 = Bf16.numbers W.weights k.layer k.key (gs.map (index · η)) := by
  have ⟨a, b⟩ := h.limbs.imp (Q := fun i k x => ∀ l, Forall₂ (· ≤ ·) l (x.map (·.top)) →
    (W ⟨.long, i, k⟩ l / 2 ^ 133 : ℚ) = Bf16.numbers W.weights i k l) fun _ _ _ u l c => by rw [u l c]; rfl
  have c : Forall₂ (· ≤ ·) (gs.map (index · η)) ((gs.map Readable.volume).map (· - 1)) := by
    simpa [forall₂_same] using fun A u => Nat.le_sub_one_of_lt (index_lt r (p A u))
  generalize gs.map Readable.volume = s, gs.map (index · η) = l at *
  rcases mem_append.1 m with m | m
  · obtain ⟨q, y, u⟩ := mem_map.1 m
    simp only [Prod.mk.injEq, append_cancel_right_eq] at u; obtain ⟨-, rfl, rfl⟩ := u
    simp only [Bf16.lastShapes, Bf16.Whole.endShapes, cons_append, nil_append, forall_mem_cons, top_each] at b
    clear * - y c b e v read; revert q; simp only [← e, ← v, cons_append, nil_append, forall_mem_cons]
    exact ⟨fun _ => b.2.2.1 l, fun _ => b.2.2.2.1 l, fun _ => b.2.2.2.2.1 l, fun _ => b.1 l, fun _ => b.2.1 l, (absurd rfl ·), nofun⟩
  · obtain ⟨i, lt, m⟩ := mem_flatMap.1 m; obtain ⟨q, y, u⟩ := mem_map.1 m
    simp only [Prod.mk.injEq, append_cancel_right_eq] at u; obtain ⟨-, rfl, rfl⟩ := u
    exact a i (e ▸ mem_range.1 lt) q (e ▸ y) l (by simpa [Function.comp_def] using c)
variable [Setting] {r₀ r : Relation.V} {n : ℕ} {filed : List ((List Shape × Kept) × ℕ)} {θ : Tabs F} {w g : Direct.Values}
/-- The function doesn't read the bits of the houses. -/
@[reducible] def used : Booked := ⟨fun a b c => (a, b, c) ∈ guardBooking,
  fun a b c => ∃ k, ((a, k, c) ∈ Readable.Mixed.booking ∧ k.key ≠ "all/tenants") ∧ b = { k with kind := .long }⟩
attribute [local instance] used
theorem booked_keys : ∀ q ∈ Readable.Mixed.booking, q.2.1.key ≠ "all/tenants" → q.2.1.key ∈ weightKeys :=
  forall_mem_append.2 ⟨fun q m _ => mem_append_left _ (Dy.booked_keys q m), forall_mem_cons.2 ⟨(absurd rfl ·),
    forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 fun q m _ => mem_append_right _ (by
      revert q; simp [Readable.Mixed.furtherGroups, Readable.Mixed.scanGroups, Readable.Mixed.stepGroups, Readable.Mixed.manyGroups])⟩⟩
theorem used_free (a k g) : Booked.has a k g ∨ Booked.float a k g → ¬Free k
  | .inl h => by simp [show k.kind = _ from guard_kind _ h]
  | .inr ⟨_, h, e⟩ => by simp [e, booked_keys _ h.1 h.2]
theorem float_end {q} (m : q ∈ Bfloat.endGroups) : Booked.float q.1 ⟨.long, 0, q.1⟩ q.2 :=
  ⟨_, ⟨mem_append_left _ (booked_end m), by revert q; simp [Bfloat.endGroups]⟩, rfl⟩
theorem weighed_used [Short] {i} (h : i < layers) : Weighed i := fun q m => ⟨_, ⟨Readable.Mixed.booked_layer h m, by
  revert q; unfold Readable.Mixed.layerGroups Bfloat.layerGroups wordGroups; cases M.frame.bound <;> simp [matrixGroups,
    Readable.Mixed.furtherGroups, Readable.Mixed.scanGroups, Readable.Mixed.stepGroups, Readable.Mixed.manyGroups]⟩, rfl⟩
theorem ended_used [Suits] : Ended := ⟨float_end (.tail _ (.head _)), float_end (.tail _ (.tail _ (.head _)))⟩
theorem guarded_used : Guarded := ⟨.head _, .tail _ (.head _)⟩
variable [S : Blends]
namespace Filed
variable (h : Filed filed r₀ r n)
include h
theorem blank {X D} : HasWeights r 0 (floatWorld X M.sizes D 0 0) := fun a m => by
  obtain ⟨q, -, j, y, -, s⟩ := h.each a m; obtain ⟨line, kind⟩ := s.kind
  have v η : (a : Tensor.V).val 0 η = 0 := by rw [val_atom, atom_val_eq, kind]; rfl
  refine ⟨fun k _ b η _ => (v η).trans ?_, fun _ _ ⟨_, b, e⟩ η _ => ?_⟩
  · simp [floatWorld, baseWorld, show k.kind = _ from guard_kind _ b]
  · simp [e, Tensor.V.rat, v, blank_limbs (booked_keys _ b.1 b.2)]
variable (fit : Readable.Mixed.Fit ∧ guardFits) (even : Readable.Mixed.Even)
include fit even
theorem shapes : Shaped r := fun a m => (h.shaped fit (Readable.Mixed.booked_named even) a m).imp_right
  fun k n g b => k n g (b.imp_right fun ⟨k, b, e⟩ => ⟨k, b.1, e⟩)
theorem lodged (z : Stocks filed θ w g) (f : mix.Format (Readable.Mixed.weightsIn w)) :
    Lodged r (Readable.Mixed.weightsIn w) (guardIn g) θ := by
  have lines : whole.ends.lines = Readable.volume embeddingLines := by
    have c := Fit.byCard (E := ends); rw [← c.axes, show whole.ends.lines = _ from (Fit.cuts (E := ends)).1.2.2.2.2.1.symm]
    simp [digitDict, Dict.axes, c.part, c.block, c.entry, c.lane, Model.lane, axis, mul_assoc, -extract_eq_take_drop]
  have named := Readable.Mixed.booked_named even
  refine ⟨fun _ _ _ => valMinAbs_small _, fun _ _ _ => valMinAbs_small _, f, fun D W G u v a m => ⟨fun k gs b η i => ?_, ?_⟩⟩
  · obtain ⟨c, d⟩ := (h.holding fit named z m i).2 b
    rw [d, ← v]; obtain ⟨_, _, _⟩ := k; cases c; rfl
  · rintro _ gs ⟨k, b, rfl⟩ η i
    have ⟨c, d⟩ := h.shapes fit even a m
    exact (((h.holding fit named z m i).1 b.1).trans (u ▸ (G.booked rfl lines (named _ b.1) b.2 (fun A x => volume_pos fun y p =>
      c.axes.2.2 y ((d _ _ (.inr ⟨k, b, rfl⟩)).symm ▸ mem_flatten.2 ⟨A, x, p⟩ :)) i).symm) :)
end Filed
end Readable.Direct.Dy.Mixed
