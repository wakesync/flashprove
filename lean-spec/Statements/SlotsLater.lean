-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Operating
import Statements.ShowingLater
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The slot-opening prover.** Let $Z$ be a bound-enforcing batch prover (`KeyedIOP.boundEnforcingProver`). The following prover, with the secrets and start of $Z$, is the _slot-opening prover_ of $Z$, which opens slots later. An instance is an instruction (`BatchInstruction`) or an _opened slot_, which here consists of the position of a proving step, a batch layout, a slot and safeguard bits.
$Z$ answers instructions. An opened slot gets the response that a disclosure instruction for a request at this proving step and slot would get, without the client string.
An instruction is admitted if $Z$ admits it after the earlier instructions. An opened slot is admitted if the following conditions hold.

- Its proving step is an earlier batch step at the stated batch layout, which $Z$ admits as a first instruction.
- Its slot is one of the batch layout's.
- Its safeguard bits are those that the IOP has at this slot (`HolographicProtocol`), for the secrets and the requests of the batch number. -/
def KeyedIOP.slotOpeningProver {D : Type} (I : KeyedIOP D)
    (IsValid : Tensors → Tensors → ProofRequest → Prop)
    (H : HonestProvers I.iop) (bound : ChosenProofBound)
    (secrets : Set I.iop.Secrets) (t : ℕ) :
    StatefulProver I.iop.Keys Publication
      (BatchInstruction I.iop ⊕ ℕ × I.iop.BatchLayout × ℕ × ℕ)
      (Option (StepAnswer × Bytes)) :=
  let Z := I.boundEnforcingProver IsValid H bound secrets t
  { Z with
    prove := fun keys state y u =>
      match y with
      | .inl instruction => Z.prove keys state instruction u
      | .inr (n, p, slot, bits) => do
        let (answer, state) ←
          Z.prove keys state (.inr (n, p, slot, ⟨[], [], 0, bits⟩)) u
        pure (answer.map fun ((strings, own), rest) =>
          ((strings, own.map fun (_, opening) => ([], opening)), rest), state)
    Admits := fun (x, named) earlier y u =>
      let instructions := earlier.filterMap Sum.getLeft?
      match y with
      | .inl instruction => Z.Admits (x, named) instructions instruction u
      | .inr (n, p, slot, bits) => ∃ name,
        (instructions.filterMap Sum.getLeft?)[n]? = some (some (p, name)) ∧
        Z.Admits (x, named) [] (.inl (some (p, name))) u ∧
        slot < I.iop.maxBatchSize p ∧
        bits = I.iop.bitsAt p x.val.weights x.val.safeguard
          ((named name).map fun r => (r.score :: r.prompt, r.output)) slot }

/-! **Delayed disclosure of safeguard bits.** Take a prover with delayed disclosure (`StatefulProver.disclosingLater`), where a disclosable item is a request with its slot, and an item component is a client string with an opening. It _also discloses safeguard bits_ if disclosable items and item components are doubled as follows. Each disclosable item is followed by a second one, which consists of the slot and the safeguard bits of the request. Each item component, whether or not it belongs to a disclosable item, is followed by its opening alone. -/
def StatefulProver.disclosingBitsLater {Keys Published X Proof : Type}
    {Common Common' : Type} (Z : StatefulProver Keys Published X Proof)
    (read : X → Divided Common (ℕ × ProofRequest))
    (split : Proof → Divided Common' (Bytes × Bytes)) :=
  Z.disclosingLater (Item := ℕ × (ProofRequest ⊕ ℕ))
    (fun x => ((read x).common, (read x).items.flatMap fun (slot, r) =>
      [(slot, .inl r), (slot, .inr r.bits)]))
    fun proof => ((split proof).common, (split proof).items.flatMap
      fun (slotString, opening) => [(slotString, opening), ([], opening)])

end Statements
