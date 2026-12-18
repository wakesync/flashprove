-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The witness can pick any value that serves. -/
import Prover.Offer
namespace Readable.Direct.Offer
open KL
theorem picked_any (f) : ∃ x, clip array.2 x = x ∧ picked x = f := by
  classical
  refine ⟨clip array.2 fun l => if h : l[0]! < _ ∧ l[1]! < _ then f ((Finite.equivFin _).symm ⟨_, h.1⟩) ((Finite.equivFin _).symm ⟨_, h.2⟩) else 0,
    clip_clip .., funext₂ fun all l => (clip_in _ (.cons (Fin.is_le') (.cons (Fin.is_le') .nil))).trans (by simp)⟩
variable {α : Type} [Nonempty α] {σ : Leaves F} {view : α → Values} {P : α → Prop}
theorem pick_both (h : ∃ a, P a) : let all := (entries <| view ·) '' {a | P a}; let x := picked (σ array.1) all
    P (pick σ view P) ∧ (x ∈ all → entries (view (pick σ view P)) = x) := by
  intro all x
  refine Classical.epsilon_spec (p := fun a => P a ∧ (x ∈ all → entries (view a) = x)) ((em (x ∈ all)).elim (fun ⟨a, u, v⟩ => ⟨a, u, fun _ => v⟩) fun n => h.imp fun _ u => ⟨u, (absurd · n)⟩)
/-- **Any function that takes one of the values is a witness's.** -/
theorem pick_any (f : Set (Indices → F) → Indices → F) (among : ∀ all, all.Nonempty → f all ∈ all) : ∃ x, ∀ σ : Leaves F, σ array.1 = clip array.2 x →
    ∀ {α : Type} [Nonempty α] (view : α → Values) (P : α → Prop), (∃ a, P a) → entries (view (pick σ view P)) = f ((entries <| view ·) '' {a | P a}) :=
  let ⟨x, a, b⟩ := picked_any f; ⟨x, fun σ e _ _ view _ h => by have := (pick_both (σ := σ) (view := view) h).2; rw [e, a, b] at this; exact this (among _ (.image _ h))⟩
theorem pick_spec (h : ∃ a, P a) : P (pick σ view P) := (pick_both h).1
end Readable.Direct.Offer
