-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Core.Without
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **If the published keys are the indexer's, the executable verifier accepts honest proofs.** Take the parameters of a batch prover (`BatchProverParameters`) whose domain separators are the published ones (`SeparatedParameters.published`), a specified batch prover (`BatchProverParameters.batchProvers`), and the keys that the indexer of the IOP makes with BLAKE2b (`HolographicProtocol.generateKeys`). Suppose that the published keys equal these keys.
Take a real execution with BLAKE2b of a session with this batch prover (`StatefulProver.Session.real`), a batch step in its view, and a length variant and bytes off which its batch layout is read. Give the executable verifier (`runVerifier`) the published commitment to weights and the step response of this batch step. At each build number, with or without logging, it accepts all disclosed requests of the batch in one call. -/
theorem executableAcceptsHonestProofs
    (pp : BatchProverParameters validityChecker.core translator.core)
    (published : pp.separators = pp.published.separators) (secrets)
    (x) (specified : x ∈ pp.translated.provers pp.proverDescription secrets)
    (keys) (made : keys ∈ pp.iop.generateKeys.evaluate blake2bHash)
    (same : ∀ p, let I := pp.translated
      I.key p = keys.indexKey p ∧
        (I.commitKey p (ofSafeguard := false),
          I.commitKey p (ofSafeguard := true)) = keys.commitKeys) :
    let Z := pp.translated.batchProver pp.onTensors.IsValid x.provers
      pp.chosen secrets
    ∀ n k (session : Z.Session n k),
    ∀ view ∈ ((session.real keys).run blake2bHash).support,
    ∀ p disclosed strings own,
      (some (p, disclosed), strings, own) ∈ view.proofs →
    ∀ build logging (i : Fin pp.shapes.variants) bytes,
      pp.translated.batchLayout i bytes = some p →
      descriptionVerifier.verify pp.description build logging i bytes
          view.key.commitment strings
          (disclosed.zipWith (fun (_, r) pair => (r, pair)) own) =
        disclosed.map fun _ => true := by
  with_reducible_and_instances exact @Proved.executableAcceptsHonestProofs pp published secrets x specified keys made same

end Statements
