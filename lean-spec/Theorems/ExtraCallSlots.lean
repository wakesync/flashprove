-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Code.Slots
import Proofs.Extra.CallSlots
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The caching verifier also runs the check without prompt and output.** Take separated parameters (`SeparatedParameters`), one of their length variants, verifier options (`CallOptions`), a client's batch (`ClientBatch`) and a list of requests by slot (`SlotRequest`). Let $S$ be FlashProve's caching verifier at any build number, with these requests by slot (`cachingVerifierWithSlots`).

$S$ reproduces (`CachingVerifier.Gives`) the verifier decisions on the client records (`ClientBatch.answer`), followed by the decisions on the requests by slot (`KeyedIOP.answerWithSlots`).
Apart from the three entry points that return decisions and the exit code of a batch, the entry points of $S$ are those of the caching verifier without requests by slot, at the same build number (`flashProveCachingVerifier`).
Let there be a request by slot. The exit code of a list of decisions isn't $0$. It differs from $1$ if and only if the list consists of one positive decision for each client record and each request by slot.
The digest that the entry point on commitment caches is meant to print (`printedDigest`) is the concrete hash (`concreteHash`) of the concatenation of the following strings:

- the supplied hash of the cache file;
- the concrete hash of the batch string;
- the concrete hash of the bytes for the batch layout, if there are any. -/
theorem cachedCallsCheckSlots
    (pp : SeparatedParameters validityChecker.core translator.core)
    (i : Fin pp.shapes.variants) (build : ℕ)
    (o : CallOptions) (B : ClientBatch) (bySlot : List SlotRequest) :
    let S := descriptionVerifier.cachingWithSlots build bySlot
    S.Gives pp i o B (B.answer pp i ++
      let (_, answers) := pp.published.translated.answerWithSlots i
        B.batchLayout B.commitment B.proof [] bySlot
      answers) ∧
    S = { descriptionVerifier.caching build with
      onDescription := S.onDescription, onKeyCache := S.onKeyCache
      onCommitmentCache := S.onCommitmentCache, exitCode := S.exitCode } ∧
    (bySlot ≠ [] → ∀ answers, S.exitCode B answers ≠ 0 ∧
      (S.exitCode B answers ≠ 1 ↔
        answers = .replicate (a := true) (B.records.length + bySlot.length))) ∧
    ∀ hash, descriptionVerifier.printedDigest hash B = concreteHash (hash ++
      concreteHash B.proof.batch ++ B.batchLayout.elim [] concreteHash) := by
  with_reducible_and_instances exact @Proved.cachedCallsCheckSlots pp i build o B bySlot

end Statements
