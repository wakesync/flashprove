-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.JudgedArgument
import Statements.Code.LabelsApart
import Proofs.Pair.JudgeChecks
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Consequences of the validity checks of a judge model.** Take separated parameters of a judge model (`SeparatedParameters`).

The tensors of all secrets of the IOP are members in the relation of judge models (`judgeModelRelation`).
There is one length variant, and it has a batch layout when no layout bytes are given. In each batch layout, a list of requests can form a batch if and only if it has at most as many entries as there are slots. If the judge model can read a token sequence of at least two tokens (`SpecOnTensors.Takes`), the judge request for it (`SpecOnTensors.judgeRequest`) is well formed for the IOP.
If a prover description passes its validity check, the IOP has secrets, honest provers are specified for the set of all secrets, there is a slot, and the proof bound has at least $2^{13}$ batches and one link proof.
Again, let a prover description pass its validity check. Take a member (`KL.Eval.IsMember`) of the resolved class definition (`Spec.resolvedText`), and private parameters that are a member (`KL.Eval.JudgeModelValues`) for the judge model (`SpecOnTensors.judge`). Then the IOP has weights whose tensors give a model behavior that is equivalent to that of the member (`KL.Eval.Run.Equivalent`), and a safeguard whose tensors give these private parameters.
The algorithm for domain separators (`Translator`) makes at most $2^{12}$ hash queries, and its result passes at every hash function. At BLAKE2b it gives the published separators, under which the published keys pass the key check (`HolographicProtocol.keyPasses`, `Encoding.keyPasses`).
The check of the domain separators for length variant $0$ makes at most $138$ hash queries. Take a second choice of separated parameters of a judge model, and let both pass without a collision (`PassWithoutCollision`) at length variant $0$.

- If the commit-key labels of the weights are equal, so are the model parts (`KL.Dsl.Spec.modelAlone`).
- If those of the safeguards are equal, so are the names and public fields of the judge models (`KL.Dsl.Spec.judging`).
- If the batch labels are equal, so are the parsed class definitions. -/
theorem judgeIopMatchesSpec
    (pp : SeparatedParameters validityChecker.judge translator.judge) :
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
    (∀ data, ∀ bound ∈ validityChecker.judge.checkProverDescription
        pp.description data,
      Nonempty I.iop.Secrets ∧ (I.provers data .univ).Nonempty ∧
      0 < (par.shape 0).slots ∧
      (2 ^ 13 ≤ bound.batches ∧ 1 ≤ bound.links) ∧
      ∀ J ∈ s.judge, ∀ M (A : KL.Eval.JudgeModelValues),
        KL.Eval.IsMember s.text M → A.IsMember J s.text → ∃ w g,
          (s.run (I.weights w)).Equivalent (KL.Eval.eval s.text M) ∧
          s.judgeValues (I.safeguard g) = A) ∧
    (let made := translator.judge.separators pp.description
    made.toRandomized.QueryBound (2 ^ 12) ∧
    (∀ hash, (SeparatedParameters.separatorsPass (T := translator.judge)
      { pp with separators := made.evaluate hash }).evaluate hash = true) ∧
    made.evaluate blake2bHash = pp.published.separators ∧
    let I := pp.published.translated
    ∀ p, ∀ check ∈ [I.iop.keyPasses p (I.key p),
        I.iop.weights.keyPasses (I.commitKey p (ofSafeguard := false)),
        I.iop.safeguard.keyPasses (I.commitKey p (ofSafeguard := true))],
      check.evaluate blake2bHash = true) ∧
    (translator.judge.checkSeparators pp.description pp.separators
      0).toRandomized.QueryBound 138 ∧
    ∀ pp' hash, PassWithoutCollision hash pp pp' 0 0 →
      let (t, t', x, x') := (pp.spec, pp'.spec, pp.separators, pp'.separators)
      (x.label = x'.label → t.modelAlone = t'.modelAlone) ∧
      (x.label' = x'.label' → t.judging = t'.judging) ∧
      (x.batchLabel 0 = x'.batchLabel 0 → t.toSpec = t'.toSpec) := by
  with_reducible_and_instances exact @Proved.judgeIopMatchesSpec pp

/-! **Checked model classes that agree on judge model, judge class definition and data files are judged.** Take public parameters with a model class $s$, and public parameters of a judge model with a model class $t$. Let the following hold.

- $s$ has one judge model, which is that of $t$.
- The model part of $t$ is the one judge class definition of $s$, under the digest that the judge model names.
- The data files that this model part names have the same file contents in $s$ and $t$ (`Spec.part`).

Then $s$ is judged by $t$ (`Spec.IsJudgedBy`), and this digest (`fileDigest`) is that of the line `spec 3` followed by the canonical source code of the model part of $t$. -/
theorem checkedSpecsAreJudged
    (served : PublicParameters validityChecker.core)
    (judging : PublicParameters validityChecker.judge)
    (name : String) (judge : KL.Dsl.Judge) :
    let (s, t) := (served.spec, judging.spec)
    s.judges = [(name, judge)] → t.judges = s.judges →
    s.models = [(judge.model, t.modelAlone)] →
    { t with contents := s.contents }.part .model = t.part .model →
    s.IsJudgedBy t (name, judge) ∧ ∃ text ∈ classParser.print t.modelAlone,
      fileDigest ("spec 3\n" ++ text) = judge.model := by
  with_reducible_and_instances exact @Proved.checkedSpecsAreJudged served judging name judge

end Statements
