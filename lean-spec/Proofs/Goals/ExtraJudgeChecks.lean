-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveJudges
import Statements.Code.JudgedArgument
import Statements.Code.LabelsApart
import Proofs.Earlier.Core
import Proofs.Earlier.Judges
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.judgeIopMatchesSpec : Prop :=
  ∀
    (pp : SeparatedParameters judgeModelChecker judgeModelTranslator),
    let (s, par) := (pp.onTensors, pp.shapes)
    let I := pp.translated
    ((∀ w, judgeModelRelation.IsModel s (I.weights w)) ∧
      ∀ g, judgeModelRelation.AreConstraints s (I.safeguard g)) ∧
    (par.variants = 1 ∧ (I.batchLayout 0 none).isSome ∧
      (∀ p requests, I.iop.Admitted p requests ↔
        requests.length ≤ (par.shape 0).slots) ∧
      ∀ text, 2 ≤ text.length → s.Takes text →
        let r := s.judgeRequest text 0
        I.iop.WellFormed (0 :: r.prompt) r.output) ∧
    (∀ data, ∀ bound ∈ judgeModelChecker.checkProverDescription pp.description
        data,
      Nonempty I.iop.Secrets ∧ (I.provers data .univ).Nonempty ∧
      0 < (par.shape 0).slots ∧
      (2 ^ 13 ≤ bound.batches ∧ 1 ≤ bound.links) ∧
      ∀ J ∈ s.judge, ∀ M (A : KL.Eval.JudgeModelValues),
        KL.Eval.IsMember s.text M → A.IsMember J s.text → ∃ w g,
          (s.run (I.weights w)).Equivalent (KL.Eval.eval s.text M) ∧
          s.judgeValues (I.safeguard g) = A) ∧
    (let made := judgeModelTranslator.separators pp.description
    made.toRandomized.QueryBound (2 ^ 12) ∧
    (∀ hash, (SeparatedParameters.separatorsPass (T := judgeModelTranslator)
      { pp with separators := made.evaluate hash }).evaluate hash = true) ∧
    made.evaluate blake2bHash = pp.published.separators ∧
    let I := pp.published.translated
    ∀ p, ∀ check ∈ [I.iop.keyPasses p (I.key p),
        I.iop.weights.keyPasses (I.commitKey p (ofSafeguard := false)),
        I.iop.safeguard.keyPasses (I.commitKey p (ofSafeguard := true))],
      check.evaluate blake2bHash = true) ∧
    (judgeModelTranslator.checkSeparators pp.description pp.separators
      0).toRandomized.QueryBound 138 ∧
    ∀ pp' hash, PassWithoutCollision hash pp pp' 0 0 →
      let (t, t', x, x') := (pp.spec, pp'.spec, pp.separators, pp'.separators)
      (x.label = x'.label → t.modelAlone = t'.modelAlone) ∧
      (x.label' = x'.label' → t.judging = t'.judging) ∧
      (x.batchLabel 0 = x'.batchLabel 0 → t.toSpec = t'.toSpec)

def Goal.checkedSpecsAreJudged : Prop :=
  ∀
    (served : PublicParameters flashProveChecker)
    (judging : PublicParameters judgeModelChecker)
    (name : String) (judge : KL.Dsl.Judge),
    let (s, t) := (served.spec, judging.spec)
    s.judges = [(name, judge)] → t.judges = s.judges →
    s.models = [(judge.model, t.modelAlone)] →
    { t with contents := s.contents }.part .model = t.part .model →
    s.IsJudgedBy t (name, judge) ∧ ∃ text ∈ printText t.modelAlone,
      fileDigest ("spec 3\n" ++ text) = judge.model

end Statements
