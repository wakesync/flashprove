-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveDeploymentInterpreter
import Statements.ShowingLater
import Proofs.Earlier.Core
import Proofs.Earlier.Judges
import Proofs.Earlier.PickedMasters
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.systemsDiscloseLater : Prop :=
    let X := @SystemTools.mk flashProveChecker judgeModelChecker
      flashProveTranslator flashProveExtendedProverCheck judgeModelTranslator
      flashProveSameWeightsChecker flashProveSameWeightsTranslator
    let Systems := MultiProtocolSystem X flashProveCompatibilityCheck
    ∃ simulator : ∀ z : Systems, StatefulSimulator
        (∀ i, (z.translated.iop i).Keys) Unit
        (z.translated.Step × ℕ ⊕ ℕ × ℕ × ProofRequest) _,
      (∀ z state step name name', let S := (simulator z).simulateProof state
        S (.inl (step, name)) = S (.inl (step, name'))) ∧
      ∀ (ι : Type) (z : ι → Systems) (H secrets Provable : ∀ _, _),
      (∀ a, H a ∈ flashProveSystemTranslator.provers
        (z a) (secrets a) (Provable a)) →
      ∀ (N J : ℕ) (t : StepCount),
      (∀ a, ∑ i, (((z a).batchProver i).chosen.links + 1) ≤ N ∧
        (z a).judges ≤ J) →
      let Hides (ε : ℝ≥0∞) := ∀ instructions, StatefulProver.ZeroKnowledge
        (fun a => (z a).translated.index)
        (fun a => ((z a).translated.prover (H a) (secrets a)
            (Provable a)).disclosingLater
          (fun | .prove i step => (.prove i step.read.common, step.read.items)
               | step => (step, []))
          (fun (C, strings, own) => ((C, strings), own)) t)
        (simulator <| z ·) instructions fun n _ => if n ≤ 2 ^ 64 then ε else 1
      Hides ((N + 1) * t / 2 ^ 154 + J * t ^ 2 / 2 ^ 172) ∧
      ((∀ a, (z a).judges = 0) →
        Hides ((N + 1) * t / 2 ^ 156))

end Statements
