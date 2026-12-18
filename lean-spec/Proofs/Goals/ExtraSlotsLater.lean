-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Running
import Statements.SlotsLater
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.boundEnforcingProversOpenSlots [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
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
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146))

end Statements
