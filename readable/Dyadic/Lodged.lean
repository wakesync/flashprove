-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The declared weights of a batch in bf16 are those of its world. -/
import Dyadic.Renders
import Dyadic.Weights
import Dyadic.Weighed
import Dyadic.Layer
import Dyadic.Ends
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Model Model List Readable.Bfloat Bfloat
variable [Setting] [M : Bfloat] {r₀ r : Relation.V} {n : ℕ} {filed : List
    ((List Shape × Kept) × ℕ)} {θ : Tabs F} {w g : Direct.Values}
attribute [local instance] books
theorem booked_keys : ∀ q ∈ Bfloat.booking, q.2.1.key ∈ weightKeys :=
  forall_mem_append.2 ⟨forall_mem_map.2 (by simp [endGroups, weightKeys]), forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 (by
    unfold Bfloat.layerGroups wordGroups; cases M.frame.bound <;> simp [matrixGroups, weightKeys])⟩
theorem guard_kind : ∀ q ∈ guardBooking, q.2.1.kind = .guard := by simp [guardBooking]
theorem books_free (a k g) : Booked.has a k g ∨ Booked.float a k g → ¬Free k
  | .inl h => by simp [show k.kind = _ from guard_kind _ h]
  | .inr ⟨_, h, e⟩ => by simp [e, booked_keys _ h]
theorem float_end {q} (m : q ∈ endGroups) : Booked.float q.1 ⟨.long, 0, q.1⟩ q.2 := ⟨_, booked_end m, rfl⟩
theorem weighed_books [Short] {i} (h : i < layers) : Weighed i := fun _ m => ⟨_, Bfloat.booked_layer h m, rfl⟩
theorem ended_books [Suits] : Ended := ⟨float_end (.tail _ (.head _)), float_end (.tail _ (.tail _ (.head _)))⟩
theorem guarded_books : Guarded := ⟨.head _, .tail _ (.head _)⟩
theorem trunk_books : Booked.float "embedding/lines" ⟨.long, 0, "embedding/lines"⟩ [ownedLines, channels] ∧
    Booked.float "last/numbers" ⟨.long, 0, "last/numbers"⟩ [[quantity], [Bfloat.piece]] ∧
    Booked.float "last/gain" ⟨.long, 0, "last/gain"⟩ [channels] ∧
    ∀ i < layers, Booked.float s!"layer{i}/{"numbers1"}" ⟨.long, i, "numbers1"⟩ [[quantity], [Bfloat.piece]] ∧
      Booked.float s!"layer{i}/{"gain1"}" ⟨.long, i, "gain1"⟩ [channels] :=
  ⟨float_end (.head _), float_end (q := (_, _)) (by simp [endGroups]), float_end (q := (_, _)) (by simp [endGroups]), fun _ h =>
    ⟨⟨_, Bfloat.booked_layer (q := (_, _)) h (by simp [Bfloat.layerGroups, wordGroups]), rfl⟩, ⟨_,
      Bfloat.booked_layer h (.head _), rfl⟩⟩⟩
namespace Filed
variable (h : Filed filed r₀ r n)
include h
theorem blank {X D} : HasWeights r 0 (floatWorld X D 0 0) := fun a m => by
  obtain ⟨q, -, j, y, -, s⟩ := h.each a m; obtain ⟨line, kind⟩ := s.kind
  have v η : (a : Tensor.V).val 0 η = 0 := by rw [val_atom, atom_val_eq, kind]; rfl
  refine ⟨fun k _ b η _ => (v η).trans ?_, fun _ _ ⟨_, b, e⟩ η _ => ?_⟩
  · simp [floatWorld, baseWorld, show k.kind = _ from guard_kind _ b]
  · simp [e, Tensor.V.rat, v, blank_limbs (booked_keys _ b)]
theorem lodged [S : Suits] (fit : Bfloat.Fit ∧ guardFits) (z : Stocks filed θ w g) (f : whole.Format (Bfloat.weightsIn w)) :
    Lodged whole r (Bfloat.weightsIn w) (guardIn g) θ := by
  have lines : whole.ends.lines = Readable.volume embeddingLines := by
    have c := Fit.byCard (E := ends); rw [← c.axes, show whole.ends.lines = _ from (Fit.cuts (E := ends)).1.2.2.2.2.1.symm]
    simp [digitDict, Dict.axes, c.part, c.block, c.entry, c.lane, Model.lane, axis, mul_assoc, -extract_eq_take_drop]
  have named := booked_named S.supported (by have := S.frame; simp only [Bf16.Frame.ok] at this; simp; omega)
  refine ⟨fun _ _ _ => valMinAbs_small _, fun _ _ _ => valMinAbs_small _, f, fun D W G u v a m => ⟨fun k gs b η i => ?_, ?_⟩⟩
  · obtain ⟨c, d⟩ := (h.holding fit named z m i).2 b
    rw [d, ← v]; obtain ⟨_, _, _⟩ := k; cases c; rfl
  · rintro _ gs ⟨k, b, rfl⟩ η i
    have ⟨c, d⟩ := h.shaped fit named a m
    exact (((h.holding fit named z m i).1 b).trans (u ▸ (G.booked rfl lines (named _ b) (fun A x => volume_pos fun y p =>
      c.axes.2.2 y ((d _ _ (.inr ⟨k, b, rfl⟩)).symm ▸ mem_flatten.2 ⟨A, x, p⟩ :)) i).symm) :)
end Filed
end Readable.Direct.Dy
