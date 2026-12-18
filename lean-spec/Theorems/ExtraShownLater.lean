-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Running
import Statements.ShowingLater
import Proofs.Extra.ShowServices
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Batch provers for extended parameters and joint batch provers may delay disclosure.** Let $Z$ be a prover with a state. Take any way to divide each instance into a common component and disclosable items, and each proof into a common component and item components (`Divided`). Let $Z'$ be $Z$ with delayed disclosure for $t$ proving steps (`StatefulProver.disclosingLater`). Query bounds of $Z$ are query bounds of $Z'$ (`StatefulProver.QueryBound`). At a hash function and keys, let $v'$ be a view in the real execution of a session with $Z'$ within $n$ queries (`StatefulProver.Session.real`). Then there are a session with $Z$ within $n$ queries and $t$ proofs, at the same secrets of $Z$, and a view $v$ in its real execution, with the following properties.

- Both views have the same published value.
- The proving steps in $v'$ correspond in order to the instances in $v$. Each has the common component of its instance, and is answered with the proof without the item components of the disclosable items.
- The item of a disclosure instruction in $v'$ for proving step $i$ is a disclosable item of instance $i$ in $v$. The instruction is answered with one item component, the first that belongs to this item in proof $i$, or with none if there is none.
From here on, parameters are for FlashProve's validity checker, extended prover check and translators, and keys are made by the indexer of the IOP (`HolographicProtocol.generateKeys`). Divide the proving steps of a batch prover as in `DisclosedStep.read`. In a step response (`StepAnswer`), the proof-string tuple is the common component, and each client string with its opening is an item component. There is a simulator for each value of the extended parameters (`ExtendedParameters`), whose algorithm for a proving step doesn't depend on the batch number, such that the following holds. Take any family of batch provers of specified provers (`ExtendedParameters.batchProver`, `ExtendedParameters.provers`). With delayed disclosure for $t$ proving steps, they have zero knowledge (`StatefulProver.ZeroKnowledge`) for any number of instructions and up to $2^{64}$ hash queries, with the following errors.

- For every bound $t$ on the proving steps (`StepCount`), the error is the error with renewals (`renewalError`) plus $5 t^2 / 2^{183}$.
- For $t = 2^{15}$, if no chosen proof bound has a link proof, the error is $2^{-146}$.
The same holds, with one error in place of both, for the joint batch provers of specified joint provers (`SharedParameters.batchProver`, `SharedParameters.provers`) and their indexer (`SharedParameters.index`). The common component of a proving step also names the co-committed batch prover that makes it. Let each joint batch prover have at most $N$ working copies, counting one for each co-committed batch prover and one for each link proof in its chosen proof bound. For every bound $t$ on the proving steps, the error is $9 (N + 1) t / 2^{160}$. -/
theorem batchProversDiscloseLater :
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
    (let Parameters := ExtendedParameters (K := validityChecker.core)
      translator.core validityChecker.extendedCheck
    ∃ simulator : ∀ pp : Parameters, StatefulSimulator
        pp.iop.Keys Publication
        (DisclosedStep pp.iop × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ pp state step name name', let S := (simulator pp).simulateProof state
        S (.inl (step, name)) = S (.inl (step, name'))) ∧
      ∀ (ι : Type) (pp : ι → Parameters) (H secrets Provable : ∀ _, _),
      (∀ i, H i ∈ (pp i).provers translator.extended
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
    let Parameters := SharedParameters validityChecker.core translator.core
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
          if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1 := by
  with_reducible_and_instances exact @Proved.batchProversDiscloseLater _

end Statements
