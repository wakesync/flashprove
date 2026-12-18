-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.ArgumentCalls
import Statements.Code.FlashProveJudges
import Statements.Code.VerifierCall
import Proofs.Earlier.Core
import Proofs.Earlier.Judges
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

def Goal.executableRunsFlashProve : Prop :=
  ∀
    (pp : PublicParameters flashProveChecker) (build logging),
    let T : Translator flashProveChecker := flashProveTranslator
    let I := T.translate pp.description
    ∀ i < (T.shapes pp.description).variants, ∀ bytes,
    ∀ p ∈ I.batchLayout i bytes, ∀ C (strings : ProofStrings),
      strings.links = (none, none) → ∀ r opening,
      let inputs : VerifierInputs (flashProveArgument T pp) :=
        I.inputsOfCall _ _ _
          (flashProveChecker.publishedSeparators pp.description)
          p C strings opening
      runVerifier pp.description build logging i bytes C strings
          [(encode pp.spec.resolvedText r, strings.slotString, opening)] =
        [true] ↔ inputs.Accepted r blake2bHash

def Goal.executableRunsJudgedArgument : Prop :=
  ∀
    (pp : JudgedParameters flashProveChecker judgeModelChecker)
    (request : Request),
    let T : Translator flashProveChecker := flashProveTranslator
    let s := pp.served.spec.toSpec
    let (served, _, bit) := pp.split request
    ∀ inputs : VerifierInputs (flashProveArgument T pp.served),
      inputs.Accepted served blake2bHash →
    ∀ build logging D (strings : ProofStrings), strings.links = (none, none) →
    ∀ bits < 2, ∀ number opening,
      runJudge s pp.judge.description build logging pp.name D strings
          [(strings.batch, [(number, bits, strings.slotString, opening)])]
          [(number, request.toRequest)] = some [some bit] →
      request.bits = KL.Eval.inOrder s
        (KL.Eval.withOuterFlag s ⊥ (served.bits ++ [(pp.name, bit)])) →
      let I := judgeModelTranslator.translate pp.judge.description
      ∀ p, (inputs.withJudge (U := judgeModelTranslator) (I.inputsOfCall _ _ _
        (judgeModelChecker.publishedSeparators pp.judge.description)
        p D strings opening)).Accepted request blake2bHash

end Statements
