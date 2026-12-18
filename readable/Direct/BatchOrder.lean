-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a stage shows stays true while later stages hash further tables. -/
import Direct.Reference
noncomputable section
namespace Readable.Direct
open Model List
variable [Setting] [Outline] {first : ℕ} {hashed : List ℕ} {x : Planned.V} {later : List Planned.V} {staying ys : List Ruled.V}
  {θ θ' θ'' : Tabs F} {honest : Bool}
abbrev closings (plans : List Planned.V) : List Ruled.V := plans.flatMap (·.closing)
def _root_.Readable.Model.Planned.V.roots (x : Planned.V) : List ℕ := (x.lasting ++ x.hashed).map (·.id)
def _root_.Readable.Model.Planned.V.Met (x : Planned.V) (θ : Tabs F) (honest : Bool) : Prop :=
  ∀ η, InRange η → (∀ y ∈ x.closing, y.Lit θ honest η) ∧ ∀ a ∈ x.due, a.val θ η = 0
variable (o : Ordered first hashed x later staying)
include o
theorem Ordered.within : (x.closing ++ staying).Sublist (closings (x :: later)) := o.sub.append_left _
variable (T : Tables first ys) (s : closings (x :: later) ⊆ ys) (b : ∀ i, i < first ∨ i ∈ x.roots ++ hashed → θ i = θ' i)
include T s b
theorem Ordered.fixed (i) (h : i < first ∨ i ∈ ids (x.closing ++ staying)) : reference ys θ i = reference ys θ' i := by
  obtain h | h := h
  · rw [T.low h, T.low h, b i (.inl h)]
  obtain ⟨y, m, rfl⟩ := mem_map.1 h
  exact T.fixed (Subset.trans o.within.subset s) o.closed m (fun i h => b i (.inl h)) fun u k c =>
    b _ (.inr (o.rooted.symm.subset (mem_map_of_mem (mem_filter.2 ⟨k, c⟩))))
theorem Ordered.met (G : ∀ a ∈ x.due, a.Fair) (h : x.Met (reference ys θ) honest) : x.Met (reference ys θ') honest := fun η r => by
  refine ⟨fun y m => ((h η r).1 y m).congr (T.each y (s (mem_append_left _ m))).1 (o.closing y m).2.1.2 (fun i k => o.fixed T s b i ?_) fun _ _ => rfl,
    fun a m => ((G a m).val_reads fun i k => o.fixed T s b i (o.reads a (mem_append_left _ m) i k)).symm.trans ((h η r).2 a m)⟩
  have own : y.id ∈ ids (x.closing ++ staying) := mem_map_of_mem (mem_append_left _ m)
  obtain rfl | k := mem_cons.1 k; · exact .inr own
  obtain k | rfl | k := (o.closing y m).2.2 i k
  exacts [.inl k, .inr own, .inr (((sublist_append_right ..).map _).subset k)]
end Readable.Direct
