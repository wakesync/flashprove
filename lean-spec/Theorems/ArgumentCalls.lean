-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.ArgumentCalls
import Statements.Code.DescriptionBoxes
import Proofs.Extra.ArgumentCalls
import Proofs.Extra.JudgedCalls
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Without link proofs, the executable verifier accepts exactly what FlashProve accepts under the published keys.** Take public parameters, a build number (`executableIsTheVerifier`), a length variant, a byte string, or none, from which one of its batch layouts is decoded, a digest for the weights, a proof-string tuple without link proofs (`ProofStrings`), a request and an opening (`HolographicProtocol.readOpening`). The executable verifier (`runVerifier`) says yes if and only if FlashProve (`flashProveArgument`) accepts (`VerifierInputs`) the verifier inputs from this tuple (`KeyedIOP.inputsOfCall`) under the published separators, with BLAKE2b. -/
theorem executableRunsFlashProve
    (pp : PublicParameters validityChecker.core) (build logging) :
    let T : Translator validityChecker.core := translator.core
    let I := T.translate pp.description
    ∀ i < (T.shapes pp.description).variants, ∀ bytes,
    ∀ p ∈ I.batchLayout i bytes, ∀ C (strings : ProofStrings),
      strings.links = (none, none) → ∀ r opening,
      let inputs : VerifierInputs (flashProveArgument T pp) :=
        I.inputsOfCall _ _ _
          (validityChecker.core.publishedSeparators pp.description)
          p C strings opening
      descriptionVerifier.verify pp.description build logging i bytes C strings
          [(encode pp.spec.resolvedText r, strings.slotString, opening)] =
        [true] ↔ inputs.Accepted r blake2bHash := by
  with_reducible_and_instances exact @Proved.executableRunsFlashProve pp build logging

/-! **The argument for a model class with a judge model accepts what the executable's entry points accept.** Take public parameters with a judge model (`JudgedParameters`) and a request, with its served part and the judge bit of its judge part (`JudgedParameters.split`).
Let FlashProve accept some verifier inputs (`VerifierInputs`) for the served part with BLAKE2b.
Let the entry point for judge bits (`executableJudgeCallsAreRight`) return this bit on the following inputs.

- A digest, and a proof-string tuple without link proofs.
- The batch string of this proof, with one judge response line. This line has the client string of the proof, and the number that holds its safeguard bits is $0$ or $1$.
- The request, with the number of this line.
Let the safeguard bits of the request be those of the served part and this bit, with their flag extension and in reveal order as in `judgedArgument`.
Take any batch layout of the judge model, and the verifier inputs from the digest, proof-string tuple and opening that the entry point was given, under the published separators (`KeyedIOP.inputsOfCall`). Join them (`VerifierInputs.withJudge`) with the inputs for the served part. Then the argument for the model class (`judgedArgument`) accepts the request on the joined inputs with BLAKE2b. -/
theorem executableRunsJudgedArgument
    (pp : JudgedParameters validityChecker.core validityChecker.judge)
    (request : Request) :
    let T : Translator validityChecker.core := translator.core
    let s := pp.served.spec.toSpec
    let (served, _, bit) := pp.split request
    ∀ inputs : VerifierInputs (flashProveArgument T pp.served),
      inputs.Accepted served blake2bHash →
    ∀ build logging D (strings : ProofStrings), strings.links = (none, none) →
    ∀ bits < 2, ∀ number opening,
      descriptionVerifier.verifyJudge s pp.judge.description build logging
          pp.name D strings
          [(strings.batch, [(number, bits, strings.slotString, opening)])]
          [(number, request.toRequest)] = some [some bit] →
      request.bits = KL.Eval.inOrder s
        (KL.Eval.withOuterFlag s ⊥ (served.bits ++ [(pp.name, bit)])) →
      let I := translator.judge.translate pp.judge.description
      ∀ p, (inputs.withJudge (U := translator.judge) (I.inputsOfCall _ _ _
        (validityChecker.judge.publishedSeparators pp.judge.description)
        p D strings opening)).Accepted request blake2bHash := by
  with_reducible_and_instances exact @Proved.executableRunsJudgedArgument pp request

end Statements
