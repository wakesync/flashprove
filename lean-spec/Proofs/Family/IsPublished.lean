-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.CompareBoxes
import Statements.Code.RustBox
import Proofs.Family.Spoken
/-! What the build asks of a set before emit takes its rooms. -/
open Statements
/-- **These rooms, in some order, give the protocol, provers, verifiers, files, programs and twin of this name**, and are the keys of a closed description with its claim and IOP. The name is restricted, or in a group on one commitment. -/
def Readable.IsPublished (n : Published) (rooms : List (String × Room)) : Prop :=
  (n ∉ Published.restricted → ∃ group ∈ Published.together, n ∈ group.1 ∧ 0 < group.2 ∧ ∀ m ∈ group.1, m.claim.commitments.weights = n.claim.commitments.weights) ∧
  ∃ last, ∃ room : Fin (last + 1) → Room, (List.ofFn room).Perm (rooms.map (·.2)) ∧
  ∀ files : AuxiliaryFiles, let F := files.circuits; let P := (publishedProtocols files).protocol n
    ((Spoken n ⟨last, room⟩ files ∧ SpokenTogether files) ∧ explicitSlotVerifier files n = verifierOf room F ∧
      explicitVerifier files n = (fun log i layout key C π requests => (verifierOf room F log i layout key C π requests []).1) ∧ ∀ i : Fin (last + 1),
        Statements.bytecode files n i = (room i).bytecode files false ∧
        firstFile files n i = ((room i).written files FV.Note.mark FV.Note.twinMark).toOption.map (·.1)) ∧
    (∃ c : Proofs.Closed, ((n ∉ Published.restricted → c.Whole) ∧ (n ∈ Published.restricted → c.Partly)) ∧ n.claim = c.claim n.claim.commitments ∧ P.iop = c.separated.iop ∧
      ∀ i, ∃ j, (room i).In F c j ∧ (c.V.contents j).layout = (room i).setup) ∧
    ∃ t : PublishedSameWeights, t.claim.served = n ∧ (∃ x : ExpandedTwin (room 0) F, sameWeightsProtocols files t = x.protocol n.claim) ∧
      sameWeightsBytecode files t = (room 0).bytecode files true ∧ ∀ i, (room i).root.isSome ∧ sameWeightsVerifier files t = twinVerifierOf (room i) F
theorem Statements.Published.grouped (n : Published) : n ∉ restricted → ∃ group ∈ together, n ∈ group.1 ∧ 0 < group.2 ∧ ∀ m ∈ group.1, m.claim.commitments.weights = n.claim.commitments.weights := by
  have : ∀ n : Published, (n ∈ restricted ∨ ∃ g ∈ together, n ∈ g.1) ∧ ∀ g ∈ together, 0 < g.2 ∧ ∀ n ∈ g.1, ∀ m ∈ g.1, m.number false = n.number false :=
    fun n => ⟨by cases n <;> simp [together, restricted], by decide +kernel⟩
  exact fun no => let ⟨g, a, b⟩ := (this n).1.resolve_left no; ⟨g, a, b, ((this n).2 g a).imp_right (· n b)⟩
theorem Statements.Published.isPublished (n : Published) [x : n.Expands] {rooms} (are : (List.ofFn n.rooms.2).Perm (rooms.map (·.2))) : Readable.IsPublished n rooms :=
  ⟨n.grouped, _, _, are, fun files =>
    ⟨⟨⟨n.spoken files, Readable.spokenTogether files⟩, rfl, rfl, fun i => by unfold bytecode firstFile; simp only [List.getElem?_ofFn, dif_pos i.2, Option.bind_some, and_self]⟩,
    letI : Aux := ⟨files⟩; ⟨_, ⟨Proofs.realized.whole n, Proofs.realized.restricted n⟩, (Proofs.realized.claim n).1, n.iop_eq files, by rw [n.rooms_eq]; exact fun i => ⟨i, (n.built files).holds i, rfl⟩⟩,
    n, rfl, ⟨_, dif_pos x⟩, rfl, by
      show ∀ i, _ ∧ Readable.twinVerifierOf (n.rooms.2 0) _ = _
      rw [n.rooms_eq]; intro i; unfold Readable.twinVerifierOf; dsimp only
      exact ⟨by rw [n.family.rooted]; rfl, by rw [n.twinning i]⟩⟩⟩
