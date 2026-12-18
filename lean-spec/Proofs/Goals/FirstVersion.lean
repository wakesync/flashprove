-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.FirstVersion
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.definitionsAgree : Prop :=
  ∀ (S : ArgumentSystem),
    let S' := S.copy
    (∀ ε, (Sound S ε ↔ FlashProve0160.Sound S' ε) ∧
      (SoundAndBinding S ε ↔ FlashProve0160.SoundAndBinding S' ε)) ∧
    (Sound S finalSoundnessError → FlashProve0160.Sound S'
      FlashProve0160.finalSoundnessError) ∧
    (SoundAndBinding S finalSoundnessError →
      FlashProve0160.SoundAndBinding S'
        FlashProve0160.finalBindingError) ∧
    (∀ wellFormed α, Complete S wellFormed α ↔
      FlashProve0160.CompleteOn S' (fun _ => wellFormed) α) ∧
    (∀ unserved isNoProof, HandsOutNoProof S unserved isNoProof ↔
      FlashProve0160.HandsOutNoProof S' unserved isNoProof) ∧
    (∀ n, WithinQueryBound S n ↔
      FlashProve0160.AtEveryRequest.WithinBudget S' n) ∧
    ∀ (K : ℕ) (ζ : ℕ → ℕ → ℝ≥0∞) (Told : Type)
      (told : S.Weights → List Token → List Token → Told),
      let ζ' n k := if k ≤ K then ζ n k else 1
      ((∃ simulator, ZeroKnowledge S simulator told K ζ) ↔
        FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S'
          (fun _ => True) (fun w r => told w r.1 r.2) ζ') ∧
      ∀ (wellFormed : List Token → List Token → Prop)
        (ofTexts : List Token → List Token → Told) simulator,
        (∀ w x y, wellFormed x y → S.IsModelOutput w x y →
          told w x y = ofTexts x y) →
        ZeroKnowledge S simulator told K ζ →
        FlashProve0160.ZeroKnowledgeOn S' (fun _ => wellFormed) ζ'

end Statements
