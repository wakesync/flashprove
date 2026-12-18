-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.MasterSound.Frames
import Proofs.MasterSound.Matrices
import Proofs.Picked.Frames
import Proofs.Texts.Claims

/-! Secrets that agree with one master matrix have the same tensors, and so the same outputs and verdicts. -/

noncomputable section
open scoped Classical
namespace Proofs.MasterSound
open Statements KL.Bridge
variable {a b : ParsedVerifierDescription}

theorem tensorsOf_filter (laid : List Entry) : tensorsOf (laid.filter (·.n.kind = .weight)) = tensorsOf laid :=
  funext fun _ => (Check.tensors_eq _ _).trans ((tensors_filter .weight _ _).trans (Check.tensors_eq _ _).symm)

theorem tensors_of_agrees {E : MasterComparison a} (full : E.Full) {s matrix} (agrees : E.Agrees s matrix) :
    tensorsOf ((a.contents 0).layout.laid.headD []) s = tensorsOf E.master.layout (arrayOf matrix) := by
  obtain _ | E := E
  · rw [← tensorsOf_filter, agrees_none.1 agrees]; rfl
  · rw [MasterComparison.Agrees, if_neg (by simp)] at agrees
    exact funext₂ fun _ _ => agrees _ _ (.inl full)

theorem tensors_eq {E : MasterComparison a} {E' : MasterComparison b} (full : E.Full) (same : E.description = E'.description)
    {s t matrix matrix'} (one : arrayOf matrix = arrayOf matrix') (agrees : E.Agrees s matrix) (agrees' : E'.Agrees t matrix') :
    tensorsOf ((a.contents 0).layout.laid.headD []) s = tensorsOf ((b.contents 0).layout.laid.headD []) t := by
  obtain ⟨format, both, -⟩ := (Proved.labelFixesMaster _ _).2.2 same
  rw [tensors_of_agrees full agrees, tensors_of_agrees (both.1 full) agrees', one]
  exact (congrArg (fun M : ReferenceFormat => tensorsOf M.layout (arrayOf matrix')) format :)

end Proofs.MasterSound

open Statements Proofs.MasterSound in
theorem Proofs.MasterSound.all_listed {L L' : List KL.Bridge.Entry} {a b} {full : Prop} (lists : full ∨ ∀ t ∈ L, t.n.kind = .weight → t.n ∈ L'.map (·.n))
    (t : ∀ layer name, (full ∨ ∃ t ∈ L', t.n.layer = layer ∧ t.n.key = name) → tensorsOf L a layer name = tensorsOf L' b layer name) : tensorsOf L a = tensorsOf L' b := by
  funext layer name
  by_cases k : full ∨ ∃ t ∈ L', t.n.layer = layer ∧ t.n.key = name
  · exact t layer name k
  have no : ∀ t ∈ L', ¬ t.n = ⟨.weight, layer, name⟩ := fun t m e => k (.inr ⟨t, m, by rw [e], by rw [e]⟩)
  have zero {L : List KL.Bridge.Entry} {a} (no : ∀ t ∈ L, ¬ t.n = ⟨.weight, layer, name⟩) : tensorsOf L a layer name = 0 := funext fun index => by
    delta tensorsOf
    rw [List.find?_eq_none.2 fun t m e => no t m (of_decide_eq_true e), Option.elim_none, Pi.zero_apply]
  refine (zero fun t m e => ?_).trans (zero no).symm
  obtain ⟨t', m', e'⟩ := List.mem_map.1 (lists.resolve_left (fun u => k (.inl u)) t m (by rw [e]))
  exact no t' m' (e'.trans e)

