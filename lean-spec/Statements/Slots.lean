-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Shared
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {D : Type}

/-! **Checks of requests and of requests by slot, with BLAKE2b.** Take the inputs of the full request check with BLAKE2b (`KeyedIOP.answer`) and a list of requests by slot (`SlotRequest`). The result is two lists: the verifier decisions on the requests, and for each request by slot whether the check without prompt and output passes (`KeyedIOP.passes`). -/
def KeyedIOP.answerWithSlots (I : KeyedIOP D) (i : ℕ)
    (batchLayout : Option Bytes) (C : Commitment) (proof : ProofStrings)
    (requests : List (ProofRequest × Bytes × Bytes))
    (bySlot : List SlotRequest) : List Bool × List Bool :=
  (I.answer i batchLayout C proof requests,
    bySlot.map fun x => I.passes i batchLayout { proof with slotString := [] }
      (I.iop.checkWithoutMessages C proof.safeguardCommitment x))

/-! **Disclosure of further requests.** A batch step is extended by putting further requests with their slots in front of those that it discloses. A renewal step is unchanged. -/
def DisclosedStep.disclosing {P} (step : DisclosedStep P)
    (more : List (ℕ × ProofRequest)) : DisclosedStep P :=
  step.map fun (p, disclosed) => (p, more ++ disclosed)

/-! **Provers with opened slots.** Take a prover with a state $Z$ whose proofs are step responses (`StepAnswer`), a map from its witnesses to lists of requests, and a map that extends a proving step by further requests with their slots. The following prover, with the secrets, witnesses and start of $Z$, is $Z$ _with opened slots_. An instance is a proving step with a list of _opened slots_, each with safeguard bits. The _extended proving step_ adds to the proving step the requests of the witness at these slots.
$Z$ responds to the extended proving step. Of the first pairs of a client string and an opening, one for each opened slot, only the openings are handed out. The rest of the step response is unchanged.
An instance is admitted if $Z$ admits the extended proving step after the earlier proving steps without their opened slots, and the witness has at each opened slot a request with the stated safeguard bits. -/
def StatefulProver.openingSlots {Keys Published ProvingStep : Type}
    (Z : StatefulProver Keys Published ProvingStep StepAnswer)
    (requests : Z.Witness → List ProofRequest)
    (disclosing : ProvingStep → List (ℕ × ProofRequest) → ProvingStep) :
    StatefulProver Keys Published (ProvingStep × List (ℕ × ℕ))
      (StepAnswer × List Bytes) :=
  let wider step (opened : List (ℕ × ℕ)) u := disclosing step
    (opened.filterMap fun (i, _) => (requests u)[i]?.map (i, ·))
  { Z with
    prove := fun keys state (step, opened) u => do
      let ((strings, own), state) ←
        Z.prove keys state (wider step opened u) u
      pure (((strings, own.drop opened.length),
        (own.take opened.length).map fun (_, opening) => opening), state)
    Admits := fun secrets earlier (step, opened) u =>
      Z.Admits secrets (earlier.map fun (done, _) => done)
        (wider step opened u) u ∧
      ∀ i bits, (i, bits) ∈ opened →
        ∃ r ∈ (requests u)[i]?, r.bits = bits }

/-! **Passing proving steps with opened slots.** Take secrets, a hash function, keys and the published value of a batch prover. The proving steps of a list, with opened slots (`StatefulProver.openingSlots`) and step responses, _pass_ if both of the following hold.

- Without the opened slots and their openings, the disclosed proofs pass (`HolographicProtocol.DisclosedPass`).
- Each opened slot of a batch step has an opening, with which its safeguard bits pass the check without prompt and output (`HolographicProtocol.checkWithoutMessages`). -/
def HolographicProtocol.OpenedPass (P : HolographicProtocol)
    (secrets : P.Secrets) (hash : Hash) (keys : P.Keys)
    (published : Publication)
    (steps : List ((DisclosedStep P × List (ℕ × ℕ)) × StepAnswer × List
        Bytes)) :
    Prop :=
  let key p := keys.indexKey p
  P.DisclosedPass secrets hash keys.commitKeys key
    { key := published
      proofs := steps.map fun ((step, _), answer, _) => (step, answer) } ∧
  ∀ p disclosed opened strings own openings,
    ((some (p, disclosed), opened), (strings, own), openings) ∈ steps →
    List.Forall₂ (fun (slot, bits) opening =>
      (decides (P.checkWithoutMessages published.commitment
        published.strings.safeguardCommitment ⟨slot, bits, opening⟩
        (p, key p, strings))).evaluate hash) opened openings

end Statements
