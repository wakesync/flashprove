-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.TwinsBoxes
import Proofs.Family.Expand
import Proofs.Family.PublishedBatches
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The same-weights verifier accepts exactly what the verifier of the IOP accepts with BLAKE2b.** Take a published same-weights protocol.

Its IOP has exactly one batch layout. Neither its batches nor the commit IOP of the reference weights have an index (`HolographicProtocol`, `Encoding`). On all inputs, the same-weights verifier ("The same-weights verifiers (Lean)" of STATEMENTS.html) decides positively if and only if the same-weights proof with this batch layout is accepted (`ExplicitSameWeights.accepts`) with BLAKE2b (`blake2bHash`).
The commit IOP of the weights has the same index as in the IOP of the served protocol (`Encoding`). At every hash function, the commit verifiers for the model in both arguments (`ExplicitSameWeights.batchArgument`, `ExplicitProtocol.batchArgument`) decide alike, and a model that opens a commitment in the argument of the served protocol also opens it in this one.
Without the proof-of-work fallback (`workFallback`), the full request check (`HolographicProtocol.checkAll`) makes at most $2^{49}$ hash queries. -/
theorem publishedSameWeightsVerifiersAreTheVerifiers
    (files : AuxiliaryFiles)
    (name : PublishedSameWeights) :
    let T := sameWeightsProtocols files name
    let P := (publishedProtocols files).protocol name.claim.served
    (∃ p, (∀ q, q = p) ∧
      (T.iop.indices = [] ∧ T.iop.safeguard.index = none) ∧
      ∀ logging C M r strings opening,
        sameWeightsVerifier files name logging C M r strings opening =
          (T.accepts C M (p, r, strings, opening)).evaluate blake2bHash) ∧
    (T.iop.weights.index = P.iop.weights.index ∧ ∀ hash key C,
      (∀ π, (T.batchArgument.model.verify key C π).evaluate hash =
        (P.batchArgument.model.verify key C π).evaluate hash) ∧
      ∀ N o, (P.batchArgument.model.opens key C N o).evaluate hash = true →
        ∃ o', (T.batchArgument.model.opens key C N o').evaluate hash = true) ∧
    ∀ C M r proof opening,
      (T.iop.checkAll C M r proof opening).run.toRandomized.QueryBound
        (2 ^ 49) := by
  with_reducible_and_instances exact @Bridged.publishedSameWeightsVerifiersAreTheVerifiers _ files name

end Statements
