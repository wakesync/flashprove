-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Core.InSteps
import Proofs.Core.MakesKeys
import Proofs.Core.Without
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Generated and published keys pass.** Take separated parameters (`SeparatedParameters`). For every hash function, the checked keys (`SeparatedParameters.checkedKeys`) pass the key check (`HolographicProtocol.keyPasses`, `Encoding.keyPasses`).
With BLAKE2b (`blake2bHash`), the published separators pass their check (`SeparatedParameters.published`). Under them each batch layout has an index, and its three published keys, the index key (`IndexKey`) and the two commit keys, pass the key check.
The result of checking a commit proof or a link proof doesn't depend on how the random string of the protocol (`HolographicProtocol.drawString`) is drawn. -/
theorem indexerMakesKeys
    (pp : SeparatedParameters validityChecker.core translator.core) :
    let P := pp.iop
    (∀ hash, ∀ keys ∈ pp.checkedKeys.evaluate hash, ∀ p,
      ∀ check ∈ [P.keyPasses p (keys.indexKey p),
          P.weights.keyPasses keys.commitKeys.weights,
            P.safeguard.keyPasses keys.commitKeys.safeguard],
        check.evaluate hash = true) ∧
    (pp.published.separatorsPass.evaluate blake2bHash ∧
      let I := pp.published.translated
      ∀ p, (I.iop.index p).isSome ∧
        ∀ check ∈ [I.iop.keyPasses p (I.key p),
            I.iop.weights.keyPasses (I.commitKey p (ofSafeguard := false)),
            I.iop.safeguard.keyPasses (I.commitKey p (ofSafeguard := true))],
          check.evaluate blake2bHash = true) ∧
    ∀ linking draw draw' key cm π hash,
      let first draw := P.weights.verify (ofSafeguard := false) linking draw key
        cm π
      let second draw := P.safeguard.verify (ofSafeguard := true) linking draw
        key cm π
      (first draw).evaluate hash = (first draw').evaluate hash ∧
        (second draw).evaluate hash = (second draw').evaluate hash := by
  with_reducible_and_instances exact @Proved.indexerMakesKeys pp

/-! **The executable verifier runs the checks of the IOP.** Take separated parameters (`SeparatedParameters`) and one of their length variants. Take the executable verifier (`runVerifier`) at any _build number_, a natural number, with or without logging. On all further inputs, with any number of requests, it returns the verifier decisions of the full request check with BLAKE2b (`KeyedIOP.answer`) under the published separators (`SeparatedParameters.published`). -/
theorem executableIsTheVerifier
    (pp : SeparatedParameters validityChecker.core translator.core)
    (build : ℕ) (logging : Bool) (i : Fin pp.shapes.variants)
    (batchLayout C proof requests) :
    descriptionVerifier.verify pp.description build logging i batchLayout C proof
        requests =
      pp.published.translated.answer i batchLayout C proof
        requests := by
  with_reducible_and_instances exact @Proved.executableIsTheVerifier pp build logging i batchLayout C proof requests

/-! **The indexer and the full request check make few hash queries.** For all separated parameters, making the checked keys (`SeparatedParameters.checkedKeys`) takes at most $2^{54}$ hash queries. The full request check (`HolographicProtocol.checkAll`), executed without the proof-of-work fallback (`workFallback`), makes at most $2^{49}$ hash queries on any input. -/
theorem fewQueries
    (pp : SeparatedParameters validityChecker.core translator.core) :
    pp.checkedKeys.toRandomized.QueryBound (2 ^ 54) ∧
    ∀ C C' r proof opening,
      (pp.iop.checkAll C C' r proof opening).run.toRandomized.QueryBound
        (2 ^ 49) := by
  with_reducible_and_instances exact @Proved.fewQueries _ pp

end Statements
