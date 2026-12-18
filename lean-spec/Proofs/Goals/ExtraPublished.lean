-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveDeploymentInterpreter
import Statements.Code.FlashProveJudgeBesideTies
import Statements.Running
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
import Proofs.Earlier.PickedMasters
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.publishedReferencesKeepRunsAndHide : Prop :=
    let prover (z : KeyedSystem) (H : z.Provers) secrets Provable
        (coins : Fin z.references → PublishedRandomness) :=
      z.prover H secrets Provable fun j => (coins j).run
    (∀ (z : KeyedSystem) H secrets Provable coins,
      let Z := z.prover H secrets Provable
      let Z' := prover z H secrets Provable coins
      (∀ hash keys x, Z'.possibleRuns hash keys x ⊆ Z.possibleRuns hash keys
          x) ∧
      ∀ a b, Z.QueryBound a b → Z'.QueryBound a (b + 2 ^ 45)) ∧
    let Systems := MultiProtocolSystem
        (@SystemTools.mk flashProveChecker judgeModelChecker
      flashProveTranslator flashProveExtendedProverCheck judgeModelTranslator
      flashProveSameWeightsChecker flashProveSameWeightsTranslator)
      flashProveCompatibilityCheck
    let provers := flashProveSystemTranslator.provers
    (∀ (z : Systems) secrets Provable secrets' Provable',
      (provers z secrets Provable).Nonempty →
          ∀ H' ∈ provers z secrets' Provable',
      ∃ H ∈ provers z secrets Provable,
        H.Tape = H'.Tape ∧ H.committer ≍ H'.committer) ∧
    let P (z : Systems) j := z.translated.comparison (z.committing j)
    ∃ simulator : ∀ z : Systems, (∀ j, (P z j).Safeguard) →
        (Fin z.references → PublishedRandomness) → ∀ Tape : Type,
        (∀ j, (P z j).Safeguard →
          RandomizedAlgorithm (Committer (P z j).safeguard × Tape)) →
        StatefulSimulator (∀ i, (z.translated.iop i).Keys) Unit
            z.translated.Step
          (Commitment × StepAnswer),
      ∀ (ι : Type) (z : ι → Systems) (H secrets Provable : ∀ _, _)
        (reference coins : ∀ _, _) (N : ℕ) (t : StepCount), N ≤ 2 ^ 16 →
      (∀ a, (z a).batchProvers + (z a).judges ≤ 16 ∧
        (∀ j, let pp := (z a).judge j
          checkJudgeBesideSameWeights pp.description pp.proverDescription
            pp.chosen.links (List.ofFn ((z a).comparison · |>.verifier))) ∧
        (∀ e j, let l := ((z a).judge j).separators.batchLabel 0
          ¬ ((z a).separators e).batchLabel <+: l ∧
          ¬ l <+: ((z a).separators e).batchLabel) ∧
        H a ∈ provers (z a) (secrets a) (Provable a) ∧
        (∀ x ∈ secrets a, x.reference = reference a) ∧
        ∑ i, (((z a).translated.component i).bound.links + 1) ≤ N) →
      StatefulProver.ZeroKnowledge (fun a => (z a).translated.index)
        (fun a => prover (z a).translated (H a) (secrets a) (Provable a)
            (coins a))
        (fun a => simulator (z a) (reference a) (coins a) (H a).Tape
          (H a).committer)
        (fun _ => t)
        fun n _ => if n ≤ 2 ^ 64 then (N + 1) * t / 2 ^ 156 else 1

end Statements
