-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.JudgedArgument
import Proofs.Pair.Judged
import Proofs.Pair.JudgedHides
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Binding and soundness for model classes with a judge model.** There are four tensor extractors (`TensorExtractor`) such that FlashProve binds and is sound on tensors with the first two (`BindsAndIsSound`). With the extractors that all four give (`judgedExtractor`) and twice the soundness error (`adaptiveSoundnessError`), FlashProve for model classes with a judge model (`judgedArgument`) is binding and sound (`PreprocessingArgument.Binding`, `PreprocessingArgument.Sound`). -/
theorem judgedSpecsBindAndAreSound :
    let T : Translator validityChecker.core := translator.core
    let ε n := 2 * adaptiveSoundnessError n
    ∃ E E' F F' : TensorExtractor, BindsAndIsSound T E E' ∧
      let X := judgedExtractor E E' F F' T
        (translator.judge : Translator validityChecker.judge)
      PreprocessingArgument.Binding X ε ∧ PreprocessingArgument.Sound X ε := by
  with_reducible_and_instances exact @Proved.judgedSpecsBindAndAreSound

/-! **Completeness and zero knowledge for model classes with a judge model.** Take public parameters with a judge model, for a prover (`JudgedProverParameters`). The indexer makes at most $2^{55}$ hash queries, and makes keys at every hash function. Every specified provider is complete (`PreprocessingArgument.Provider.Complete`), and has the query bound $2^{57}$.
Take any secrets of judge models that are a member for the model class (`KL.Eval.JudgeModels`). There is a specified provider for all secrets of the served part and one value of the secrets of the judge model's IOP. Its domain (`PreprocessingArgument.Provider`) has secrets that give the same judge bits (`KL.Eval.JudgeModels.bits`) on all requests with a nonempty prompt and output.
There is a simulator for each value of these parameters such that the following holds. In any family of them, specified providers have zero knowledge (`StatefulProver.ZeroKnowledge`) for a number of proofs up to the least of both proof bounds and $2^{15}$. The error is $2^{-127}$ up to $2^{64}$ hash queries, and $1$ past them. -/
theorem judgedSpecsAreCompleteAndHide :
    let Parameters :=
      JudgedProverParameters validityChecker.core validityChecker.judge
    let A (pp : Parameters) := judgedArgument translator.core
      translator.judge pp.toJudgedParameters
    (∀ pp, (A pp).index.toRandomized.QueryBound (2 ^ 55) ∧
      (∀ hash, ((A pp).index.evaluate hash).isSome) ∧
      (∀ secrets secrets', ∀ P ∈ pp.providers translator.core
          translator.judge secrets secrets',
        P.QueryBound (2 ^ 57) ∧ P.Complete) ∧
      let s := pp.served.spec
      ∀ X : KL.Eval.JudgeModels, X.IsMember s.toSpec s.judgeModel →
        ∃ own, ∃ P ∈ pp.providers translator.core translator.judge
          .univ {own}, ∃ w g, P.Holds w g ∧
          let X' := (P.constraints g).judges
          ∀ r : KL.Eval.Request, r.prompt ≠ [] → r.reply ≠ [] →
            X.bits s.toSpec s.judgeModel r =
              X'.bits s.toSpec s.judgeModel r) ∧
    ∃ simulator : ∀ pp, StatefulSimulator (A pp).Keys (A pp).Published
        ((A pp).KeyName × Request) (A pp).Proof,
      ∀ (ι : Type) (pp : ι → Parameters) (P : ∀ i, (A (pp i)).Provider),
      (∀ i, ∃ secrets secrets', P i ∈ (pp i).providers _ _ secrets secrets') →
      StatefulProver.ZeroKnowledge (fun i => (A (pp i)).index)
        (P · |>.stateful) (simulator <| pp ·)
        (fun i => min (min (pp i).servedBound.batches
          (pp i).judgeBound.batches) (2 ^ 15))
        fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 127 else 1 := by
  with_reducible_and_instances exact @Proved.judgedSpecsAreCompleteAndHide

end Statements
