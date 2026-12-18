-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Earlier.Published
import Proofs.Earlier.Attacks
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Binding and soundness of published protocols.** For each name, let $\mathcal E$ and $\mathcal E'$ map a digest and a query log to a model, or to a constraint set, or to nothing. The protocols _bind and are sound_ with these functions if the following holds.
The argument of each protocol (`ExplicitProtocol.argument`) is binding and sound (`PreprocessingArgument.Extractor.Binding`, `PreprocessingArgument.Extractor.Sound`), with the extractors on digests (`ExplicitProtocol.extractor`) and the soundness error for one proof (`soundnessErrorForOne`). With this error they are also rarely fooled (`PreprocessingArgument.Extractor.RarelyFooled`) as follows, for either secret: a commit key and a commit string pass for the digest (`Encoding.passes`), and no member of the model class is extracted.
The commitments to weights and to safeguards (`HolographicProtocol.commit`, `HolographicProtocol.commitSafeguard`) are binding to their models and constraint sets (`BindsTo`), with $\mathcal E$ and $\mathcal E'$ and the binding error (`fixedBindingError`).
These functions are sound for many proofs (`PublishedProtocols.SoundForManyProofs`), with the error for several commitments (`errorForManyCommitments`).
For each protocol, the map from a digest and a query log to the results of both functions is stable (`IsStable`) with the binding error.
Take two names, a digest and a query log. Let them have the same commitment number for the weights (`ProtocolClaim`), and let a model be extracted for both. Then the models are equal, or the class definitions name different model variants (`KL.Dsl.Model`) and one model is a model variant of the other, at some context length and softmax rule (`KL.Eval.Bf16.variant`). If they have the same number for the safeguard and a constraint set is extracted for both, the sets are equal. -/
def PublishedProtocols.BindAndAreSound (S : PublishedProtocols)
    (E : Published → Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Published → Commitment → Trace → Option KL.Eval.ConstraintSet) :
    Prop :=
  (∀ name, let P := S.protocol name
    let X := P.extractor (E name) (E' name)
    let (s, ε) := (name.claim.spec, soundnessErrorForOne)
    (X.Binding ε ∧ X.Sound ε ∧
    X.RarelyFooled ε (fun _ (C, _) _ => P.iop.weights.passes
        (ofSafeguard := false) P.iop.drawString C)
      (fun model _ _ => ¬ ∃ M ∈ model, KL.Eval.IsMember s M) ∧
    X.RarelyFooled ε (fun _ _ (C', _) => P.iop.safeguard.passes
        (ofSafeguard := true) P.iop.drawString C')
      fun _ constraints _ =>
        ¬ ∃ B ∈ constraints, classRelation.AreConstraints s B) ∧
    BindsTo P.iop.commit P.model (E name) fixedBindingError ∧
    BindsTo P.iop.commitSafeguard P.constraints (E' name)
      fixedBindingError) ∧
  S.SoundForManyProofs E E' errorForManyCommitments ∧
  (∀ name,
    IsStable (fun C Q => (E name C Q, E' name C Q)) fixedBindingError) ∧
  ∀ name name' C Q,
    let (c, c') := (name.claim, name'.claim)
    let Varies (M M' : KL.Eval.LanguageModel) :=
      ∃ N context softmax, M = .bf16 N ∧
        M' = .bf16 (KL.Eval.Bf16.variant N context softmax)
    (c.commitments.weights = c'.commitments.weights →
      ∀ M ∈ E name C Q, ∀ M' ∈ E name' C Q,
        M = M' ∨ c.definition.proves ≠ c'.definition.proves ∧
          (Varies M M' ∨ Varies M' M)) ∧
    (c.commitments.safeguard = c'.commitments.safeguard →
      ∀ B ∈ E' name C Q, ∀ B' ∈ E' name' C Q, B = B')

end Statements
