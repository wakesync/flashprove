-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProvePartialInterpreter
import Statements.Running
import Statements.ShowingLater
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.batchProversDiscloseLater [KL.Final.Intake] : Prop :=
    (∀ {Keys Published X Proof Common Item Common' Own : Type}
      (Z : StatefulProver Keys Published X Proof)
      (read : X → Divided Common Item) (split : Proof → Divided Common' Own)
      t, let Z' := Z.disclosingLater read split t
      (∀ a b, Z.QueryBound a b → Z'.QueryBound a b) ∧
      ∀ hash keys n k (session : Z'.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
      ∃ early : Z.Session n t, 
        (let (secrets, _) := session.secrets; early.secrets = secrets) ∧
      ∃ all ∈ ((early.real keys).run hash).support, view.key = all.key ∧
        (view.proofs.filterMap fun (instruction, answer) =>
          instruction.getLeft?.map fun (common, _) => (common, answer)) =
        (all.proofs.map fun (x, proof) =>
          ((read x).common, some (split proof).common,
            (split proof).items.drop (read x).items.length)) ∧
        ∀ i item answer, (.inr (i, item), answer) ∈ view.proofs →
          ∃ x proof, all.proofs[i]? = some (x, proof) ∧
            item ∈ (read x).items ∧ let (_, own) := answer; own =
              (((read x).items.zip (split proof).items).lookup item).toList) ∧
    (let Parameters := ExtendedParameters (K := flashProveChecker)
      flashProveTranslator flashProveExtendedProverCheck
    ∃ simulator : ∀ pp : Parameters, StatefulSimulator
        pp.iop.Keys Publication
        (DisclosedStep pp.iop × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ pp state step name name', let S := (simulator pp).simulateProof state
        S (.inl (step, name)) = S (.inl (step, name'))) ∧
      ∀ (ι : Type) (pp : ι → Parameters) (H secrets Provable : ∀ _, _),
      (∀ i, H i ∈ (pp i).provers flashProveExtendedTranslator
        (secrets i) (Provable i)) →
      let Hides (t : ℕ) (ε : ℝ≥0∞) := ∀ instructions,
          StatefulProver.ZeroKnowledge
        (pp · |>.iop.generateKeys)
        (fun i => ((pp i).batchProver (H i) (secrets i)
            (Provable i)).disclosingLater
          DisclosedStep.read id t)
        (simulator <| pp ·) instructions fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146))) ∧
    let Parameters := SharedParameters flashProveChecker flashProveTranslator
    let ProvingStep (z : Parameters) := Σ i, DisclosedStep (z.member i).iop
    ∃ simulator : ∀ z : Parameters, StatefulSimulator
        (∀ i, (z.member i).iop.Keys)
        (Fin (z.last + 1) → Commitment × ProofStrings)
        (ProvingStep z × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ z state step name name', let S := (simulator z).simulateProof state
        S (.inl (step, name)) = S (.inl (step, name'))) ∧
      ∀ (ι : Type) (z : ι → Parameters) (J secrets : ∀ _, _) (N : ℕ),
      (∀ a, J a ∈ (z a).provers (secrets a) ∧
        ∑ i, (((z a).member i).chosen.links + 1) ≤ N) →
      ∀ (t : StepCount) instructions, StatefulProver.ZeroKnowledge
        (z · |>.index)
        (fun a => ((z a).batchProver (J a) (secrets a)).disclosingLater
          (fun ⟨i, step⟩ =>
            ((⟨i, step.read.common⟩ : ProvingStep _), step.read.items)) id t)
        (simulator <| z ·) instructions fun n _ =>
          if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1

end Statements
