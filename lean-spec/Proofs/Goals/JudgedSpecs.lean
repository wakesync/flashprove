-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveJudges
import Statements.Code.JudgedArgument
import Proofs.Earlier.Core
import Proofs.Earlier.Judges
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.judgedSpecsBindAndAreSound : Prop :=
    let T : Translator flashProveChecker := flashProveTranslator
    let ε n := 2 * adaptiveSoundnessError n
    ∃ E E' F F' : TensorExtractor, BindsAndIsSound T E E' ∧
      let X := judgedExtractor E E' F F' T
        (judgeModelTranslator : Translator judgeModelChecker)
      PreprocessingArgument.Binding X ε ∧ PreprocessingArgument.Sound X ε

def Goal.judgedSpecsAreCompleteAndHide : Prop :=
    let Parameters := JudgedProverParameters flashProveChecker judgeModelChecker
    let A (pp : Parameters) := judgedArgument flashProveTranslator
      judgeModelTranslator pp.toJudgedParameters
    (∀ pp, (A pp).index.toRandomized.QueryBound (2 ^ 55) ∧
      (∀ hash, ((A pp).index.evaluate hash).isSome) ∧
      (∀ secrets secrets', ∀ P ∈ pp.providers flashProveTranslator
          judgeModelTranslator secrets secrets',
        P.QueryBound (2 ^ 57) ∧ P.Complete) ∧
      let s := pp.served.spec
      ∀ X : KL.Eval.JudgeModels, X.IsMember s.toSpec s.judgeModel →
        ∃ own, ∃ P ∈ pp.providers flashProveTranslator judgeModelTranslator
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
        fun n _ => if n ≤ 2 ^ 64 then 1 / 2 ^ 127 else 1

end Statements
