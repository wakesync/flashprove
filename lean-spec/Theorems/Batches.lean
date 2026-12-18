-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Core.Follow
import Proofs.Core.Without
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Batches conform to the batch shapes in the verifier description.** The batches of all separated parameters conform to the batch shapes (`SeparatedParameters.FormsBatches`). -/
theorem batchesFollowShapes
    (pp : SeparatedParameters validityChecker.core translator.core) :
    pp.FormsBatches := by
  with_reducible_and_instances exact @Proved.batchesFollowShapes _ pp

/-! **Batch provers are complete, also with renewed working copies.** Take the parameters of a batch prover (`BatchProverParameters`).

The proof bound has at least one link proof, and all honest provers that the prover description specifies have query-free sampling (`HonestProvers.DrawWithoutQueries`).
Take any hash function, the indexer's keys (`HolographicProtocol.generateKeys`) and a session with any specified batch prover (`BatchProverParameters.batchProvers`). In the view of every real execution of the session (`StatefulProver.Session.real`), the disclosed proofs pass (`HolographicProtocol.DisclosedPass`) for these keys and the secrets of the session. -/
theorem batchProversAreComplete
    (pp : BatchProverParameters validityChecker.core translator.core) :
    (1 ≤ pp.bound.links ∧
      ∀ secrets, ∀ x ∈ pp.translated.provers pp.proverDescription secrets,
        x.provers.DrawWithoutQueries) ∧
    ∀ secrets, ∀ x ∈ pp.translated.provers pp.proverDescription secrets,
      let Z := pp.translated.batchProver pp.onTensors.IsValid x.provers
        pp.chosen secrets
      ∀ hash, ∀ keys ∈ pp.iop.generateKeys.evaluate hash,
      ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run hash).support,
        pp.iop.DisclosedPass session.secrets.val hash keys.commitKeys
          keys.indexKey view := by
  with_reducible_and_instances exact @Proved.batchProversAreComplete _ pp

/-! **Batch provers hide other clients' requests, apart from proving steps, batch layouts and slots.** There is a simulator for each choice of the parameters of a batch prover (`BatchProverParameters`) with the following property. Any family of specified batch provers (`BatchProverParameters.batchProvers`) has zero knowledge (`StatefulProver.ZeroKnowledge`) under the indexer's keys (`HolographicProtocol.generateKeys`), for up to $2^{64}$ hash queries, with the following errors.
Within $t$ proving steps (`StepCount`), the error is the error with renewals (`renewalError`) plus $5 t^2 / 2^{183}$.
If no chosen proof bound has a link proof, the error is $2^{-146}$ within $2^{15}$ proving steps. -/
theorem batchProversHideOthers :
    let K := validityChecker.core
    let T := translator.core
    ∃ simulator : ∀ pp : BatchProverParameters K T, StatefulSimulator
        pp.iop.Keys Publication (DisclosedStep pp.iop)
        StepAnswer,
      ∀ (ι : Type) (pp : ι → BatchProverParameters K T) (Z : ∀ _, _),
      (∀ i, ∃ secrets, Z i ∈ (pp i).batchProvers secrets) →
      let Hides (steps : ℕ) (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge
        (pp · |>.iop.generateKeys) Z (simulator <| pp ·) (fun _ => steps)
        fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  with_reducible_and_instances exact @Proved.batchProversHideOthers _

end Statements
