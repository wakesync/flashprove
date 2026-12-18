-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.batchesFollowShapes [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
    pp.FormsBatches

def Goal.batchProversAreComplete [KL.Final.Intake] : Prop :=
  ∀
    (pp : BatchProverParameters flashProveChecker flashProveTranslator),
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
          keys.indexKey view

def Goal.batchProversHideOthers [KL.Final.Intake] : Prop :=
    let K := flashProveChecker
    let T := flashProveTranslator
    ∃ simulator : ∀ pp : BatchProverParameters K T, StatefulSimulator
        pp.iop.Keys Publication (DisclosedStep pp.iop)
        StepAnswer,
      ∀ (ι : Type) (pp : ι → BatchProverParameters K T) (Z : ∀ _, _),
      (∀ i, ∃ secrets, Z i ∈ (pp i).batchProvers secrets) →
      let Hides (steps : ℕ) (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge
        (pp · |>.iop.generateKeys) Z (simulator <| pp ·) (fun _ => steps)
        fun n _ => if n ≤ 2 ^ 64 then ε else 1
      (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧
      ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146))

end Statements
