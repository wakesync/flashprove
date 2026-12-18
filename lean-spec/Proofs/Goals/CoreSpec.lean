-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Statements.DecodingRules
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.iopMatchesSpec [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedParameters flashProveChecker flashProveTranslator),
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
    ∀ D, s.IsRule D → IsStandard D

end Statements
