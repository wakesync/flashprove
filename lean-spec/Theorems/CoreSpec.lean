-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.DecodingRules
import Proofs.Core.Spec
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The IOP's requests match the model class, and its secrets give members.** Take separated parameters (`SeparatedParameters`), with their model class on tensors (`SpecOnTensors`), batch shapes (`BatchShape`) and translated protocol (`KeyedIOP`).

There is at least one length variant. A request to prove (`ProofRequest`) is well formed for the IOP exactly if it is well formed up to the length bound of some length variant (`SpecOnTensors.WellFormed`, `BatchShapes.longest`).
Each batch shape has the vocabulary size and the start token of the resolved class definition. Consider the requests to prove that are well formed up to the length bound of its length variant. Their underlying requests are no longer than one of the declared lengths in the protocol parameters (`ProtocolParameters.commitment`, `ProofRequest.Carries`).
Each batch layout belongs to a length variant, and can be decoded, from a byte string or none, for this length variant and for no other. Batch layouts of one length variant have the same published commit keys. All batch layouts allow exactly the permitted requests (`SpecOnTensors.MeetsScore`). Each length variant has a batch layout in which all requests that are well formed up to its length bound are well formed for the IOP and can form a batch alone.
All secrets of the IOP give members of the model class (`SpecOnTensors.IsValid`).
The encoding of a request (`encode`) is valid on tensors exactly if the request is valid, in the served part of the model class, for the model and the constraint secrets (`ConstraintValues`) that are read off the tensors. For secrets of the IOP, a request to prove is valid exactly if it meets its score and the number that encodes its safeguard bits is its safeguard number (`SpecOnTensors.MeetsScore`, `SpecOnTensors.bits`). All decoding rules of the model class are standard decoding rules (`IsStandard`). -/
theorem iopMatchesSpec
    (pp : SeparatedParameters validityChecker.core translator.core) :
    let (s, par) := (pp.onTensors, pp.shapes)
    let I := pp.translated
    (0 < par.variants ∧
      ∀ r : ProofRequest, I.iop.WellFormed (0 :: r.prompt) r.output ↔
        ∃ i < par.variants, s.WellFormed r (par.longest i)) ∧
    (∀ i < par.variants, let B := par.shape i
      B.tokens = s.text.vocab ∧ B.firstToken = s.text.start ∧
      ∃ n ∈ pp.parameters.lengths, ∀ r x, s.WellFormed r (par.longest i) →
        r.Carries x → x.text.length ≤ n) ∧
    ((∀ p, I.iop.indexOf p < par.variants ∧
        ∃ bytes, I.batchLayout (I.iop.indexOf p) bytes = some p) ∧
      (∀ i bytes, ∀ p ∈ I.batchLayout i bytes, I.iop.indexOf p = i) ∧
      (∀ p q, I.iop.indexOf p = I.iop.indexOf q →
        I.commitKey p = I.commitKey q) ∧
      (∀ p r, I.iop.Allows p (r.score :: r.prompt) ↔ s.Permits r) ∧
      ∀ i < par.variants, ∃ p, I.iop.indexOf p = i ∧
        ∀ r, s.WellFormed r (par.longest i) →
          I.iop.WellFormed (0 :: r.prompt) r.output ∧
            I.iop.Admitted p [⟨r.prompt, r.output, 0⟩]) ∧
    ((∀ w, s.IsModel (I.weights w)) ∧
      ∀ g, s.AreConstraints (I.safeguard g)) ∧
    (∀ W G x, s.IsValid W G (encode s.text x) ↔ specRelation.IsValid
      pp.spec.served (s.model W) (s.values G) x) ∧
    (∀ w g r, let (W, G) := (I.weights w, I.safeguard g)
      s.IsValid W G r ↔ s.MeetsScore W r ∧ r.bits = s.bits W G r) ∧
    ∀ D, s.IsRule D → IsStandard D := by
  with_reducible_and_instances exact @Proved.iopMatchesSpec _ pp

end Statements
