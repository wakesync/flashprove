-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PreprocessingCopy
import Proofs.Steps.Copy
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The four properties imply the implementation's, under conditions on the providers.** Take a family of preprocessing arguments with providers, numbers $N$ and a number $k$, and copy it into the types of the implementation, for $\min(k, N)$ proofs (`PreprocessingArgument.Provider.copy`). There the parameters are picked after hash queries too. A further step, which hashes them before the indexer runs, does nothing here. Each verifier key names the commit keys.
Let the secrets of the providers stand one to one for the members of the model classes. Their steps aren't read in this row. No theorem shows this of FlashProve's providers, so for FlashProve the two rows may speak of different copies, and no converse is stated. Then binding and soundness imply the implementation's, with extractors that return the secrets. There the adversary may also give up, and openings to values that aren't members don't count.
Let the providers hold all pairs of secrets. Then completeness implies the implementation's with error $0$, and zero knowledge implies its form with a simulator that sees no query (`StatefulSimulator.copy`), with the error at $k$ proofs. Links and batches, which the implementation defines on top, aren't compared. -/
theorem preprocessingAsInImplementation {R} {Parameters : Type}
    {A : Parameters → PreprocessingArgument R}
    (provider : ∀ pp, (A pp).Provider) (N : Parameters → ℕ) (k : ℕ) :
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
          (fun pp _ => (S pp).copy (provider pp) (most pp)) (ζ · k)) := by
  with_reducible_and_instances exact @Proved.preprocessingAsInImplementation R Parameters A provider N k

end Statements
