-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProvePartialInterpreter
import Statements.Code.LabelsApart
import Statements.Running
import Proofs.Earlier.Core
import Proofs.Earlier.HeldProofs
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.extendedBatchProversAreCompleteAndHide [KL.Final.Intake] : Prop :=
    let Parameters := ExtendedParameters (K := flashProveChecker)
      flashProveTranslator flashProveExtendedProverCheck
    let X := flashProveExtendedTranslator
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
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146))

def Goal.extendedProversExist [KL.Final.Intake] : Prop :=
  ∀
    (pp : ExtendedParameters (K := flashProveChecker)
      flashProveTranslator flashProveExtendedProverCheck),
    let par := pp.shapes
    (2 ^ 13 ≤ pp.bound.batches ∧ 1 ≤ pp.bound.links) ∧
    (∀ i < par.variants, pp.isRestricted i →
      ∃ j < par.variants, ¬ pp.isRestricted j ∧ par.longest j = par.longest i) ∧
    (Nonempty pp.iop.Safeguard ∧ ∃ Provable,
      (pp.provers flashProveExtendedTranslator .univ Provable).Nonempty ∧
      ∃ w, ∀ g p requests, Provable (w, g) p requests) ∧
    pp.toSeparatedParameters.HasSecrets

end Statements
