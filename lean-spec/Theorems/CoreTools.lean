-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.Derive
import Proofs.Tools.Right
import Proofs.Tools.Source
set_option autoImplicit false
noncomputable section
open scoped Classical
open KL
namespace Statements

/-! **Canonical source code and file digests fix the resolved class definition.** The canonical source code of a parsed class definition (`KL.Dsl.Spec`), if there is one, parses to it ("Class parser" of STATEMENTS.html).
Let the program load a list of data files for a parsed class definition. Then the parsed class definition has canonical source code, and it is the parsed class definition of the resulting model class (`Spec`). The resulting model class is regular (`Spec.IsRegular`) and has its file contents from the data files (`Spec.HasFiles`).
For each judge class definition under a digest (`fileDigest`), some data file with this digest is the line `spec 3` followed by the canonical source code of the judge class definition.
Take a second such model class with its list of data files, and let no data file of one list have the digest of a different data file of the other.

- If the inner class definitions (`KL.Dsl.Spec.inner`) are equal, so are the resolved class definitions (`Spec.resolvedText`).
- If the model parts are equal, so are the committed parts for the weights (`Spec.part`). If also the constraint blocks of the inner class definitions are equal, so are the committed parts for the safeguard.
- Under a digest for which both have a judge class definition, the two resolved judge class definitions are equal (`Spec.judgeModel`). -/
theorem canonicalTextFixesSpec :
    (∀ s, ∀ text ∈ classParser.print s, classParser.parse [text] = some s) ∧
    ∀ text files, ∀ s ∈ classParser.loadFiles text files,
      (s.toSpec = text ∧ (classParser.print text).isSome ∧
        s.IsRegular ∧ s.HasFiles files) ∧
      (∀ d model, (d, model) ∈ s.models →
        ∃ own, let file := "spec 3\n" ++ own
          file ∈ files ∧ fileDigest file = d ∧
            classParser.print model = some own) ∧
      ∀ text' files', ∀ s' ∈ classParser.loadFiles text' files',
        (∀ file ∈ files, ∀ file' ∈ files',
          fileDigest file = fileDigest file' → file = file') →
        (s.inner = s'.inner → s.resolvedText = s'.resolvedText) ∧
        (s.modelAlone = s'.modelAlone → s.part .model = s'.part .model ∧
          (s.inner.blocks = s'.inner.blocks →
            s.part .constraints = s'.part .constraints)) ∧
        ∀ d, (s.models.lookup d).isSome → (s'.models.lookup d).isSome →
          s.judgeModel d = s'.judgeModel d := by
  with_reducible_and_instances exact @Proved.canonicalTextFixesSpec

/-! **The tools for model classes give only correct results, and two tests of membership are exact.** If the function that resolves model classes ("Class parser" of STATEMENTS.html) returns a result for a model class, the result is its resolved class definition (`Spec.resolvedText`).
Take a parsed class definition (`KL.Dsl.Spec`). Test 1 of the program accepts a network if and only if it is an instance of some model block and meets the size requirements, as in the first two conditions on members (`KL.Eval.IsMember`).
A model that test 3 accepts, with any auxiliary input (`ModelTest`), is a member.
Test 2 accepts a constraint set for a constraint block if and only if it is a member (`KL.Eval.ConstraintSet.IsMember`).
If test 4 accepts a second parsed class definition, each unpadded member of it (`IsUnpadded`, `KL.Eval.IsMember`) is a member of the first.
For each model and each list of token sequences, a model behavior that the reference implementation returns is the evaluation (`KL.Eval.eval`). It returns a model behavior for all models with no computed table (`HasNoComputedTable`).
Take also a constraint set and a request, and give them to the reference implementation with the evaluation. If it returns a result, the result is this request with some score and safeguard bits that make it valid (`KL.Eval.IsValid`). If some score and safeguard bits make the request valid, it returns a result. -/
theorem specToolsAreRight :
    (∀ s, ∀ text ∈ classParser.resolve s, text = s.resolvedText) ∧
    ∀ s : Dsl.Spec,
    (∀ S (N : Eval.Network S),
      testingTools.allowsIgnoringBounds s N ↔ N.IsMemberWith s fun _ => True) ∧
    (∀ M helpers, testingTools.modelTest.accepts s M helpers →
      Eval.IsMember s M) ∧
    (∀ text B, testingTools.allowsConstraints s text B ↔ B.IsMember s text) ∧
    (∀ member, testingTools.allowsMembersOf s member → ∀ M, IsUnpadded M →
      Eval.IsMember member M → Eval.IsMember s M) ∧
    ∀ M, (∀ ahead, (∀ R ∈ testingTools.evaluate s M ahead, R = Eval.eval s M) ∧
      (HasNoComputedTable M → (testingTools.evaluate s M ahead).isSome)) ∧
    ∀ B r,
      let answer := testingTools.completeRequest (Eval.eval s M) B r
      let Valid score := Eval.IsValid s M B { r with score }
      (∀ x ∈ answer, ∃ score,
        x.toRequest = { r with score } ∧ Valid score x.bits) ∧
      ∀ score bits, Valid score bits → answer.isSome := by
  with_reducible_and_instances exact @Proved.specToolsAreRight

end Statements
