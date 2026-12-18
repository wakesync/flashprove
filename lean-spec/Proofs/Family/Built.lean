-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Earlier.PublishedRooms
import Direct.JointProvers
import Direct.Realizes
import Direct.Restricted
import Top.Rejecting
import Proofs.Family.Bf16
import Proofs.Family.Bf16Alone
import Proofs.Family.Bf16Long
import Proofs.Family.Fastest
import Proofs.Family.Hidden
import Proofs.Family.Hidden128K
import Proofs.Family.Hidden8K
import Proofs.Family.HiddenBf16

/-! The keys and provers of the published protocols. -/
noncomputable section
open scoped Classical
namespace Statements.Published
open Readable Sets
def family : Published → Entrant
  | fastest => Fastest.entrant 0
  | fastestPacked => Fastest.entrant 1
  | fastestQuiet => Fastest.entrant 2
  | fastestClassifier => Fastest.entrant 3
  | fastest8K => Fastest.entrant 4
  | fastest8KPacked => Fastest.entrant 5
  | fastest8KClassifier => Fastest.entrant 6
  | fastest256K => Fastest.entrant 7
  | bf16 => Bf16.sails.entrant
  | bf16Packed => Bf16Packed.sails.entrant
  | bf16Classifier => Bf16Classifier.sails.entrant
  | bf168K => Bf168K.sails.entrant
  | bf168KPacked => Bf168KPacked.sails.entrant
  | bf164KClassifier => Bf164KClassifier.sails.entrant
  | bf1616K128KTotals => Bf1616K128KTotals.sails.entrant
  | bf1616K128K => Bf1616K128K.sails.entrant
  | bf16Alone => Bf16Alone.sails.entrant
  | bf168KAlone => Bf168KAlone.sails.entrant
  | hiddenBf16 => HiddenBf16.entrant false
  | hiddenBf168K => HiddenBf16.entrant true
  | hidden => Hidden.entrant
  | hidden8K => Hidden8K.entrant
  | hidden128K => Hidden128K.entrant
variable (files : AuxiliaryFiles) (n : Published)
theorem rooms_eq : n.rooms = ⟨_, n.family.room⟩ := by cases n <;> rfl
theorem kind : (n ∉ restricted → n.family.restricted = fun _ => false) ∧ (n ∈ restricted → n.family.Backed) := by
  cases n <;> first | exact ⟨fun _ => rfl, by simp [restricted]⟩ | exact ⟨by simp [restricted], fun _ => Bf1616K128K.backed⟩
theorem unrestricted : ∀ g ∈ together, ∀ n ∈ g.1, n ∉ restricted := by simp [together, restricted]
/-- The text gives keys and twin, whichever circuits pass, and they meet their tests. -/
class Expands : Prop where
  (keys : n.family.Runs) (root : n.family.HasRoot n.family.root n.family.proofs)
abbrev Live := {n : Published // n.Expands}
instance (n : Live) : n.1.Expands := n.2
section
variable [x : n.Expands]
def built := n.family.built x.keys files.circuits
def expanded : Expanded n.rooms.2 files.circuits := n.rooms_eq ▸ (n.built files).expanded (n ∉ restricted)
theorem protocol_eq (claim) : (n.expanded files).protocol claim = ((n.built files).expanded (n ∉ restricted)).protocol claim := by
  have k {a b : Σ last, Fin (last + 1) → Room} (e : a = b) (x : Expanded b.2 files.circuits) :
    (e ▸ x : Expanded a.2 _).protocol claim = x.protocol claim := by cases e; rfl
  exact k n.rooms_eq _
end
abbrev iop := (if _ : n.Expands then (n.expanded files).protocol n.claim else .rejecting _).iop
theorem iop_eq [x : n.Expands] : n.iop files = (n.built files).closed.separated.iop := by
  rw [iop, dif_pos x, protocol_eq]; exact (congrArg (·.iop) ((n.built files).papered.protocol_eq n.claim) :)
def jointProvers {last} (name : Fin (last + 1) → Published) : Set (∀ i, ((name i).iop files).Secrets) → Set (JointProvers fun i => (name i).iop files) :=
  if _ : ∀ i, (name i).Expands then jointOf (fun i => ((name i).built files).closed) (fun i => (name i).iop_eq files) id else fun _ => ∅
end Statements.Published
