-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rooms of a set whose keys are built lie in its closed description. -/
import Direct.Family
import Emit.Holds
import Emit.TwinRoom
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
namespace Roster
variable {S : Roster} {R files proofs} (b : S.Built files) (h : S.HasRoot R proofs)
def Built.closedTwin : Proofs.ClosedTwin b.closed.V := (h.beside b).choose_spec.closed .empty
theorem Built.holds (i) : (S.room i).In files b.closed i := have v := (b.valid i).1
  ⟨rfl, b.key i, _, _, b.expands i, rfl, rfl, (congrArg (·.ahead ()) (b.suite.variant_eq i)).trans (v.passes.ahead v.agrees)⟩
theorem Built.twins {r : Room} (same : r.twinning files = (S.room 0).twinning files) : r.Twins files (b.closedTwin h) :=
  (h.beside b).choose_spec.twins .empty same
end Roster
attribute [local irreducible] Readable.key in
/-- A set on the same weights has the same twin. -/
theorem Roster.HasRoot.shared {S : Roster} {F : Family} [F.Expands] {R} (h : S.HasRoot R) : let r := F.room 0; let r' := S.room 0; (r.root = some R ∧ r.parts R) → r.Shares r' →
    (∀ a ∈ ["ranges", "link", "twin", "root", "root-link"], r.inputs.choices a = r'.inputs.choices a) ∧ r.inputs.modelFile = r'.inputs.modelFile → F.HasRoot R := fun named s ⟨c, f⟩ => ⟨named, fun passes => by
  obtain ⟨K', J, k', e, n⟩ := h.expands passes; obtain ⟨K, k, -⟩ := F.expands 0 passes
  obtain ⟨M, m, -⟩ := (Option.any_eq_true ..).1 s.fits.1; obtain ⟨M', m', -⟩ := (Option.any_eq_true ..).1 s.fits.2
  have y := Inputs.weights_eq m m' k k' (by have := s.model; rw [m, m'] at this; exact Option.some.inj this) (fun a u => c a (List.mem_append_left ["twin", "root", "root-link"] u)) f
  have u := s.same.1; obtain ⟨_, t⟩ := Inputs.texts_model m; obtain ⟨_, t'⟩ := Inputs.texts_model m'; rw [t, t'] at u; simp only [List.forall_mem_cons] at c
  refine ⟨K, J, k, .trans ?_ e, n⟩
  simp only [twinKey, t, t', c, y, bind, Except.bind, show @modelFrame M = _ from Except.ok.inj u]⟩
end Readable
