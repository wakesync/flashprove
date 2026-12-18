-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Compiled
import Statements.Framings
import Statements.SpecOnTensors
set_option autoImplicit false
namespace Statements
variable {D : Type}

/-! **Joint provers.** _Joint provers_ for several IOPs consist of honest provers for each IOP, a way to draw _shared randomness_, and for each IOP a way to put it into the random tape and the salts of the commitments. -/
structure JointProvers {n : ℕ} (P : Fin n → HolographicProtocol) where
  provers : ∀ i, HonestProvers (P i)
  Shared : Type
  draw : RandomizedAlgorithm Shared
  use : Shared → ∀ i, (provers i).Tape × Salts → (provers i).Tape × Salts

/-! **IOPs under domain separators.** An IOP _under domain separators_ (`DomainSeparators`) has these in place of its own (`HolographicProtocol.withSeparators`). The class label of a length variant matters only to the check of domain separators. -/
abbrev HolographicProtocol.under (P : HolographicProtocol)
    (x : DomainSeparators) :
    HolographicProtocol :=
  P.withSeparators x.label x.label' x.proofLabel x.proofLabel'
    (x.batchLabel <| P.indexOf ·) x.indexLabel x.commitIndexLabels

/-! **Honest provers under domain separators.** Honest provers stay unchanged under any domain separators. -/
def HonestProvers.under {P : HolographicProtocol} (H : HonestProvers P)
    (x : DomainSeparators) : HonestProvers (P.under x) :=
  { H with
    modelCommitter w ρ ρ' := { H.modelCommitter w ρ ρ' with }
    safeguardCommitter secrets ρ ρ' :=
      { H.safeguardCommitter secrets ρ ρ' with } }

/-! **Keyed IOPs under domain separators.** Domain separators change the IOP and the provers (`HolographicProtocol.under`, `HonestProvers.under`), and nothing else. -/
def KeyedIOP.under (I : KeyedIOP D) (x : DomainSeparators) :
    KeyedIOP D :=
  { I with
    iop := I.iop.under x
    provers data secrets := {y | ∃ H ∈ I.provers data secrets,
      y = ⟨H.provers.under x, H.join⟩} }

end Statements
