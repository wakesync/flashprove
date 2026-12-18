-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.LabelsApart
import Statements.Running
import Mathlib.Data.Set.Insert
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Nat
import Proofs.Extra.LongFit
import Proofs.Extra.LongServes
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Completeness on provable batches and zero knowledge for extended parameters.** Keys are made by the indexer of the IOP (`HolographicProtocol.generateKeys`).

Take extended parameters (`ExtendedParameters`) for FlashProve's extended prover check (`flashProveExtendedProverCheck`). Take provers that FlashProve's extended translator (`flashProveExtendedTranslator`) specifies for a set of secrets and a provability condition (`ExtendedParameters.provers`), and their batch prover (`ExtendedParameters.batchProver`).

- The provers have query-free sampling (`HonestProvers.DrawWithoutQueries`).
- The batch prover has the query bounds $2^{66}$ and $2^{55}$ (`StatefulProver.QueryBound`).
- At every hash function, with the indexer's keys, and in every real execution of a session with the batch prover (`StatefulProver.Session.real`), the disclosed proofs pass (`HolographicProtocol.DisclosedPass`).
There is a simulator for each value of the parameters, such that any family of such batch provers has zero knowledge (`StatefulProver.ZeroKnowledge`) for up to $2^{64}$ hash queries, with the following errors.

- Within $t$ proving steps (`StepCount`), it is the error with renewals (`renewalError`) plus $5 t^2 / 2^{183}$.
- If no chosen proof bound has a link proof, it is $2^{-146}$ within $2^{15}$ proving steps. -/
theorem extendedBatchProversAreCompleteAndHide :
    let Parameters := ExtendedParameters (K := validityChecker.core)
      translator.core validityChecker.extendedCheck
    let X := translator.extended
    (∀ (pp : Parameters) secrets Provable, ∀ H ∈ pp.provers X secrets Provable,
      let Z := pp.batchProver H secrets Provable
      H.DrawWithoutQueries ∧ Z.QueryBound (2 ^ 66) (2 ^ 55) ∧
      ∀ hash, ∀ keys ∈ pp.iop.generateKeys.evaluate hash,
      ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
        pp.iop.DisclosedPass session.secrets.val hash keys.commitKeys
          keys.indexKey view) ∧
    ∃ simulator : ∀ pp : Parameters, StatefulSimulator pp.iop.Keys
        Publication (DisclosedStep pp.iop) StepAnswer,
      ∀ (ι : Type) (pp : ι → Parameters) (H secrets Provable : ∀ _, _),
      (∀ i, H i ∈ (pp i).provers X (secrets i) (Provable i)) →
      let Hides (steps : ℕ) (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge
        (pp · |>.iop.generateKeys)
        (fun i => (pp i).batchProver (H i) (secrets i) (Provable i))
        (simulator <| pp ·) (fun _ => steps)
        fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Proved.extendedBatchProversAreCompleteAndHide _

/-! **Extended parameters have specified provers for some provability condition.** Take extended parameters (`ExtendedParameters`) for FlashProve's extended prover check (`flashProveExtendedProverCheck`). The proof bound that the check returns has at least $2^{13}$ batches and at least one link proof.
If a length variant is marked as restricted, then some unrestricted length variant has the same length bound (`BatchShapes.longest`).
The IOP has a safeguard. There is a provability condition with both of the following properties.

- FlashProve's extended translator (`flashProveExtendedTranslator`) specifies provers for the set of all secrets (`ExtendedParameters.provers`).
- For some weights, all lists of requests are provable, with every safeguard and at every batch layout.

The parameters are non-vacuous (`SeparatedParameters.HasSecrets`). -/
theorem extendedProversExist
    (pp : ExtendedParameters (K := validityChecker.core)
      translator.core validityChecker.extendedCheck) :
    let par := pp.shapes
    (2 ^ 13 ≤ pp.bound.batches ∧ 1 ≤ pp.bound.links) ∧
    (∀ i < par.variants, pp.isRestricted i →
      ∃ j < par.variants, ¬ pp.isRestricted j ∧ par.longest j = par.longest i) ∧
    (Nonempty pp.iop.Safeguard ∧ ∃ Provable,
      (pp.provers translator.extended .univ Provable).Nonempty ∧
      ∃ w, ∀ g p requests, Provable (w, g) p requests) ∧
    pp.toSeparatedParameters.HasSecrets := by
  with_reducible_and_instances exact @Proved.extendedProversExist _ pp

end Statements
