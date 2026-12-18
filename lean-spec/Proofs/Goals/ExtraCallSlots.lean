-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.Code.Slots
import Statements.Code.VerifierCallWithSlots
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.cachedCallsCheckSlots : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator)
    (i : Fin pp.shapes.variants) (build : ℕ)
    (o : CallOptions) (B : ClientBatch) (bySlot : List SlotRequest),
    let S := cachingVerifierWithSlots build bySlot
    S.Gives pp i o B (B.answer pp i ++
      let (_, answers) := pp.published.translated.answerWithSlots i
        B.batchLayout B.commitment B.proof [] bySlot
      answers) ∧
    S = { flashProveCachingVerifier build with
      onDescription := S.onDescription, onKeyCache := S.onKeyCache
      onCommitmentCache := S.onCommitmentCache, exitCode := S.exitCode } ∧
    (bySlot ≠ [] → ∀ answers, S.exitCode B answers ≠ 0 ∧
      (S.exitCode B answers ≠ 1 ↔
        answers = .replicate (a := true) (B.records.length + bySlot.length))) ∧
    ∀ hash, printedDigest hash B = concreteHash (hash ++
      concreteHash B.proof.batch ++ B.batchLayout.elim [] concreteHash)

end Statements
