-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Derive
import Statements.Code.FlashProveSpecReader
import Statements.Code.FlashProveSpecTools
import Proofs.Earlier.Core
set_option autoImplicit false
noncomputable section
open scoped Classical
open KL
namespace Statements

def Goal.canonicalTextFixesSpec : Prop :=
    (∀ s, ∀ text ∈ printText s, parseTexts [text] = some s) ∧
    ∀ text files, ∀ s ∈ attachFiles text files,
      (s.toSpec = text ∧ (printText text).isSome ∧
        s.IsRegular ∧ s.HasFiles files) ∧
      (∀ d model, (d, model) ∈ s.models →
        ∃ own, let file := "spec 3\n" ++ own
          file ∈ files ∧ fileDigest file = d ∧
            printText model = some own) ∧
      ∀ text' files', ∀ s' ∈ attachFiles text' files',
        (∀ file ∈ files, ∀ file' ∈ files',
          fileDigest file = fileDigest file' → file = file') →
        (s.inner = s'.inner → s.resolvedText = s'.resolvedText) ∧
        (s.modelAlone = s'.modelAlone → s.part .model = s'.part .model ∧
          (s.inner.blocks = s'.inner.blocks →
            s.part .constraints = s'.part .constraints)) ∧
        ∀ d, (s.models.lookup d).isSome → (s'.models.lookup d).isSome →
          s.judgeModel d = s'.judgeModel d

def Goal.specToolsAreRight : Prop :=
    (∀ s, ∀ text ∈ resolveText s, text = s.resolvedText) ∧
    ∀ s : Dsl.Spec,
    (∀ S (N : Eval.Network S),
      testInstance s N ↔ N.IsMemberWith s fun _ => True) ∧
    (∀ M helpers, testModel.accepts s M helpers →
      Eval.IsMember s M) ∧
    (∀ text B, testBlock s text B ↔ B.IsMember s text) ∧
    (∀ member, testText s member → ∀ M, IsUnpadded M →
      Eval.IsMember member M → Eval.IsMember s M) ∧
    ∀ M, (∀ ahead, (∀ R ∈ referenceRun s M ahead, R = Eval.eval s M) ∧
      (HasNoComputedTable M → (referenceRun s M ahead).isSome)) ∧
    ∀ B r,
      let answer := referenceAnswer (Eval.eval s M) B r
      let Valid score := Eval.IsValid s M B { r with score }
      (∀ x ∈ answer, ∃ score,
        x.toRequest = { r with score } ∧ Valid score x.bits) ∧
      ∀ score bits, Valid score bits → answer.isSome

end Statements
