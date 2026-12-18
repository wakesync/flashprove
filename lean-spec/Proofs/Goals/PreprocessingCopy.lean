-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.PreprocessingCopy
import Proofs.Earlier.Argument
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.preprocessingAsInImplementation : Prop :=
  ∀ {R} {Parameters : Type}
    {A : Parameters → PreprocessingArgument R}
    (provider : ∀ pp, (A pp).Provider) (N : Parameters → ℕ) (k : ℕ),
    let most pp := min k (N pp)
    let F : CommitAndProve.Architecture.Family .. :=
      ⟨fun _ => Unit, fun _ => .pure (),
        fun pp _ => (provider pp).copy (most pp)⟩
    let R' pp : CommitAndProve.Architecture.Relation .. :=
      ⟨fun _ x => R.IsValid (A pp).spec ((provider pp).model (x none))
          ((provider pp).constraints (x (some 0))),
        (A pp).Serves, fun _ _ _ => ()⟩
    (∀ pp, (F.argument pp ()).NamesCommitKeys) ∧
    ((∀ pp, Set.BijOn (provider pp).model .univ {w | R.IsModel (A pp).spec w} ∧
        Set.BijOn (provider pp).constraints .univ
          {g | R.AreConstraints (A pp).spec g}) →
      ∀ (E : ∀ pp, (A pp).Extractor) ε,
      let E' : F.Extractor := fun pp _ => fun
        | none, _, C, Q => ((E pp).model C Q).bind
            (Function.partialInv (provider pp).model)
        | some _, _, C, Q => ((E pp).constraints C Q).bind
            (Function.partialInv (provider pp).constraints)
      (PreprocessingArgument.Binding E ε → F.Binding E' (ε <| · + ·)) ∧
      (PreprocessingArgument.Sound E ε → F.Soundness R' E' (ε <| · + ·))) ∧
    ((∀ pp w g, (provider pp).Holds w g) →
      ((∀ pp, (provider pp).Complete) → F.Completeness R'
        (CommitAndProve.Architecture.upTo <| most ·) 0) ∧
      ∀ S ζ, StatefulProver.ZeroKnowledge (A · |>.index)
          (provider · |>.stateful) S N ζ →
        F.ZeroKnowledgeBySetting R'
          (fun pp _ => (S pp).copy (provider pp) (most pp)) (ζ · k))

end Statements
