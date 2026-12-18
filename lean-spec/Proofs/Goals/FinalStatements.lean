-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.FinalStatements
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.sound : Prop :=
  ∀ (setup : PublicSetup) (provider : Provider setup),
    Sound (compile (oldFlashProve setup provider))
      finalSoundnessError

def Goal.soundAndBinding : Prop :=
  ∀ (setup : PublicSetup)
    (provider : Provider setup),
    SoundAndBinding (compile (oldFlashProve setup provider))
      finalSoundnessError

def Goal.complete : Prop :=
  ∀ (setup : PublicSetup)
    (proverSetup : ProverSetup setup.verifierDescription)
    (safeguard : setup.verifierDescription.iop.Safeguard),
    let system :=
      compile (oldFlashProve setup ⟨proverSetup.provers, safeguard⟩)
    Complete system (setup.Serves proverSetup.alone) 0

def Goal.zeroKnowledge : Prop :=
  ∀ (setup : PublicSetup)
    (proverDescription : ParsedProverDescription setup.verifierDescription)
    (alone),
    let P := setup.verifierDescription.iop
    ∃ simulator : Simulator Unit (Option ℕ) (P.Proof × ℕ × Bytes),
    ∀ (proverSetup : ProverSetup setup.verifierDescription) safeguard,
      proverSetup.description = proverDescription →
      proverSetup.alone = alone →
      let H := proverSetup.provers
      let system := compile (oldFlashProve setup ⟨H, safeguard⟩)
      ZeroKnowledge system simulator
        (fun w x y => let x' := setup.score :: x
          if setup.Serves alone x y ∧ system.IsModelOutput w x y
          then some (P.bits (alone (x', y)) w safeguard x' y) else none)
        (finalReplyCount H) zeroKnowledgeErrorAt

def Goal.noProofIfMalformedOrWrong : Prop :=
  ∀ (setup : PublicSetup),
    let P := setup.verifierDescription.iop
    (∀ (proverSetup : ProverSetup setup.verifierDescription) safeguard,
      let system :=
        compile (oldFlashProve setup ⟨proverSetup.provers, safeguard⟩)
      HandsOutNoProof system
        (fun weights (prompt, output) =>
          ¬ (setup.Serves proverSetup.alone prompt output ∧
            system.IsModelOutput weights prompt output))
        (isNoProof (P := P))) ∧
    ∀ provider hash C prompt output proof, isNoProof (P := P) proof →
      ((compile (oldFlashProve setup provider)).verify C prompt output
        proof).evaluate hash = false

def Goal.repliesFit : Prop :=
  ∀ (setup : PublicSetup)
    (proverSetup : ProverSetup setup.verifierDescription)
    (safeguard : setup.verifierDescription.iop.Safeguard),
    let system :=
      compile (oldFlashProve setup ⟨proverSetup.provers, safeguard⟩)
    2 ^ 13 ≤ finalReplyCount proverSetup.provers ∧
      WithinQueryBound system (2 ^ 56)

end Statements
