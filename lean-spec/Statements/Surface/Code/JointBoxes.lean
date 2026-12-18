-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Code.TwinsBoxes
import Statements.Surface.Linked
import Statements.Code.LinkedBoxes
import Statements.Code.RestrictedBoxes
set_option autoImplicit false
noncomputable section
namespace Statements

@[reducible] def JointProvers.slim {n} {P : Fin n → HolographicProtocol} (J : JointProvers P) : Surface.JointProvers fun i => (P i).slim :=
  { J with provers i := (J.provers i).trim }
/-- A memory that holds secrets and a tape alone. -/
def HonestProvers.bareMemory {P} (H : HonestProvers P) (x : P.Secrets) (ρ : H.Tape) : H.Memory :=
  let none' : CommitOutput := ⟨0, [], [], [], [], (fun _ => [], ⟨[], fun _ => []⟩), {}⟩
  (x, (ρ, fun _ => []), none, (none', none'), publishedStrings none (none', none'))
@[reducible] def LinkedProvers.slim {n} {P T : Fin (n + 1) → HolographicProtocol} (H : LinkedProvers P T) :
    Surface.LinkedProvers (fun i => (P i).slim) fun i => (T i).slim :=
  { H with toJointProvers := H.toJointProvers.slim, committer m := Prod.map (·.as _) id <$> H.committer m, onlineProver i x ρ := H.onlineProver i ((H.provers i).bareMemory x ρ) }
namespace Surface

/-- The black box of the joint provers. -/
def jointProvers (files : AuxiliaryFiles) {last : ℕ} (name : Fin (last + 1) → ProtocolName) :
    let P i := (publishedProtocols files (name i)).iop
    ProversBySecrets (∀ i, (P i).Secrets) (JointProvers P) :=
  ⟨fun secrets => {J | ∃ x ∈ (Statements.publishedProtocols files).jointProvers (fun i => (name i).old) secrets, J = x.slim}⟩

/-- The black box of the linked provers. -/
def linkedProvers (files : AuxiliaryFiles) {last : ℕ} (name : Fin (last + 1) → ProtocolName) (number : Fin (last + 1) → ForBoth ℕ) :
    let P i := (publishedProtocols files (name i)).iop
    let T i := (sameWeightsProtocols files (name i)).iop
    ProversBySecrets ((∀ i, (P i).Secrets) × (T 0).Safeguard) (LinkedProvers P T) :=
  ⟨fun secrets => {H | ∃ x ∈ (Statements.linkedProvers files (fun i => (name i).old) number).on secrets, H = x.slim}⟩

/-- The black box of the restricted provers. -/
def restrictedProvers (files : AuxiliaryFiles) (name : ProtocolName) : SpecifiedRestrictedProvers (publishedProtocols files name).iop :=
  ⟨{H | ∃ x ∈ (Statements.restrictedProvers files name.old).pairs, H = ⟨x.1.trim, x.2⟩}, (Statements.restrictedProvers files name.old).Narrow⟩

end Surface
end Statements
