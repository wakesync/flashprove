-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopCompileComplete.lean: completeness of the honest provers of a family of interactive oracle proofs, and what the compiler needs of the layout for it.
-/
import Face.IopCompile
import Face.CompileComplete

set_option autoImplicit false

namespace FlashProve.Iop
open VerifiableInference Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  (provers : Provers family Secrets Tape) (layout : FamilyLayout T.Mode family.Name T.Proof) (claims : ServiceClaims T)
  (provider : T.Provider) (weights : T.Weights)

/-- **Completeness at all coins.** On every admitted batch, with its requests as claimed, at all random choices: all proofs are accepted, the outcome
has the property, each request has a slot, and a request in the relation sits in it and passes its client's test. -/
def Provers.Complete (property : ∀ mode, (ℕ → Sealed) → (family.at mode).Outcome → Prop) : Prop :=
  ∀ mode sent, claims.limits.admits mode sent → ∀ drawn tape,
    let requests := sent.map (claims.claimed (claims.claimChoice provider) weights mode)
    let held := provers.committers (provers.secrets provider weights) drawn
    let prover := provers.prover mode (provers.secrets provider weights) drawn tape (requests.map fun request => (request.prompt, request.output))
    (family.at mode).AcceptsBatch ⟨held.model, held.safeguard⟩ prover (property mode prover.entry) ∧
    ∀ i request, requests[i]? = some request → let slot := provers.slot tape i
      slot < (family.at mode).slots ∧ (claims.relation mode weights request.prompt request.output →
        (prover.entry slot).prompt = request.prompt ∧ (prover.entry slot).output = request.output ∧
          (family.at mode).Accepts ⟨held.model, held.safeguard⟩ prover slot)

/-- A verdict is read off every slot, whose masks have their length; at a request in the relation it is the right one. -/
def Reads (IsRight : T.Mode → T.Weights → List Token → List Token → Verdict → Prop) (mode : T.Mode) (entry : ℕ → Sealed)
    (outcome : (family.at mode).Outcome) : Prop :=
  ∀ slot < (family.at mode).slots, (entry slot).verdictMasks.length = (family.at mode).verdictMaskLength ∧
    ∃ verdict ∈ (family.at mode).verdict outcome slot (entry slot).verdictMasks,
      claims.relation mode weights (entry slot).prompt (entry slot).output → IsRight mode weights (entry slot).prompt (entry slot).output verdict

end FlashProve.Iop
