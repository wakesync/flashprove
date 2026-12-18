-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Running
import Statements.SlotsLater
import Proofs.Extra.SlotsLater
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Bound-enforcing batch provers may open slots at any later time.** Keys are made by the indexer of the IOP (`HolographicProtocol.generateKeys`). Take the bound-enforcing batch provers (`KeyedIOP.boundEnforcingProver`) of specified provers, for correctly scored requests (`SpecOnTensors.IsCorrectlyScored`) and any number of proving steps. What follows is about their slot-opening provers (`KeyedIOP.slotOpeningProver`).
For all secrets and batches, the number that encodes the IOP's safeguard bits at a slot (`HolographicProtocol`) has at most one binary digit more than the model class has revealed names, those of decoding rules included (`SpecOnTensors.bits`).
Each slot-opening prover has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`). Take one of its possible executions (`StatefulProver.possibleRuns`), at any hash function and under the indexer's keys. Without the opened slots, it is a possible execution of the bound-enforcing batch prover.
Take an opened slot in this possible execution. Its proving step is a batch step at the stated batch layout. The proving step gets a response other than nothing if and only if the opened slot does. If so, the following holds.

- The response to the opened slot has the same proof-string tuple (`ProofStrings`) as the response to the proving step, and one opening. This opening passes the check without prompt and output (`HolographicProtocol.checkWithoutMessages`) at this slot with some safeguard bits $b$.
- If the batch has a request at this slot that is well formed for the IOP, then $b$, the safeguard bits stated in the opened slot and those of the request are equal.
- If a request of this proving step at this slot is disclosed and answered, it gets the same opening, and a client string that names this slot (`slotNumber`).
There is a simulator for each value of the parameters, whose algorithm for a batch step doesn't depend on the batch number (`BatchInstruction`), such that the following holds. Any family of these slot-opening provers has zero knowledge (`StatefulProver.ZeroKnowledge`) for any number of instances and up to $2^{64}$ hash queries. The numbers of proving steps and the errors are those of `boundEnforcingProversHide`. -/
theorem boundEnforcingProversOpenSlots :
    let K := validityChecker.core
    let T := translator.core
    let index (pp : BatchProverParameters K T) := pp.iop.generateKeys
    let Specified (pp : BatchProverParameters K T) H secrets := ∃ join,
      ⟨H, join⟩ ∈ pp.translated.provers pp.proverDescription secrets
    let Z (pp : BatchProverParameters K T) H secrets t :=
      pp.translated.slotOpeningProver pp.onTensors.IsCorrectlyScored H pp.chosen
          secrets t
    (∀ (pp : BatchProverParameters K T) p w g messages slot,
      pp.iop.bitsAt p w g messages slot < 2 ^ pp.onTensors.bitCount) ∧
    (∀ pp H secrets t, Specified pp H secrets →
      (Z pp H secrets t).QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ (index pp).evaluate hash,
      ∀ held named C first proofs, ((C, first), proofs) ∈
          (Z pp H secrets t).possibleRuns hash keys (held, named) →
        let instructions := proofs.filterMap fun (y, answer) =>
          y.getLeft?.map (·, answer)
        ((C, first), instructions) ∈ (pp.translated.boundEnforcingProver
          pp.onTensors.IsCorrectlyScored H pp.chosen secrets t).possibleRuns
              hash
              keys
            (held, named) ∧
        let steps := instructions.filterMap fun (instruction, answer) =>
          instruction.getLeft?.map (·, answer.map fun (a, _) => a.strings)
        ∀ i p slot bits answer,
          (.inr (i, p, slot, bits), answer) ∈ proofs → ∃ name,
          steps[i]? =
            some (some (p, name), answer.map fun (a, _) => a.strings) ∧
          ∀ a ∈ answer, let ((strings, pairs), _) := a
            ∃ opening read, pairs = [([], opening)] ∧
            (decides (pp.iop.checkWithoutMessages C
              first.safeguardCommitment ⟨slot, read, opening⟩
              (p, keys.indexKey p, strings))).evaluate hash ∧
            (∀ r ∈ (named name)[slot]?,
              pp.iop.WellFormed (0 :: r.prompt) r.output →
                read = bits ∧ bits = r.bits) ∧
            ∀ r disclosed, (.inr (i, p, slot, r), some disclosed) ∈
                instructions → let ((_, pairs), _) := disclosed
              ∃ slotString, pairs = [(slotString, opening)] ∧
                slotNumber slotString = slot) ∧
    ∃ simulator : ∀ pp : BatchProverParameters K T, StatefulSimulator
        pp.iop.Keys Publication
        (BatchInstruction pp.iop ⊕ ℕ × pp.iop.BatchLayout × ℕ × ℕ)
        (Option (StepAnswer × Bytes)),
      (∀ pp state p name name',
        let S name := (simulator pp).simulateProof state
          (.inl (.inl (some (p, name))))
        S name = S name') ∧
      ∀ (ι : Type) (pp : ι → BatchProverParameters K T) (H secrets : ∀ _, _),
      (∀ i, Specified (pp i) (H i) (secrets i)) →
      let Hides (t : ℕ) (ε : ℝ≥0∞) := ∀ instructions,
          StatefulProver.ZeroKnowledge
        (index <| pp ·) (fun i => Z (pp i) (H i) (secrets i) t)
        (simulator <| pp ·) instructions fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Proved.boundEnforcingProversOpenSlots _

end Statements
