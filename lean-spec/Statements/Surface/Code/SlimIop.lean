-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Earlier.OneArgument
import Statements.Surface.Compiler
import Statements.Surface.Code.SlimEncoding
/-! From the types that the proofs use to those of the page, which have fewer fields. -/
set_option autoImplicit false
noncomputable section
namespace Statements

@[reducible] def HolographicProtocol.slim (P : HolographicProtocol) : Surface.HolographicIOP :=
  { P with
    weights := P.weights.as .weights, safeguard := P.safeguard.as .safeguard, batchLabel p := (P.describe p).1, layoutBytes p := (P.describe p).2
    WellFormed prompt output := P.WellFormed (0 :: prompt) output
    Admitted p texts := P.Admitted p (texts.map fun x => ⟨x.1, x.2, 0⟩)
    acceptsSlot := P.acceptsSlot }
@[reducible] def HonestProvers.joining {P} (H : HonestProvers P) (join : H.Tape → H.Tape → H.Tape) : P.slim.Provers :=
  { H with joinTapes := join, modelCommitter w ρ ρ' := (H.modelCommitter w ρ ρ').as _, safeguardCommitter x ρ ρ' := (H.safeguardCommitter x ρ ρ').as _ }
/-- For joint, linked and restricted provers, which start on both secrets at once: no theorem on them joins tapes. -/
@[reducible] def HonestProvers.trim {P} (H : HonestProvers P) : P.slim.Provers := H.joining fun ρ _ => ρ

end Statements
