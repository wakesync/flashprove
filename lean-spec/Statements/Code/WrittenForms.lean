-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Digests
import KL.FinalSystem
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Written forms.** For a length variant of a verifier description, validated or not, and each secret, a program of the implementation computes a byte string, the length variant's _written form_ for this secret. In a validated one, its written hash (`writtenHash`) ends the secret's commit-key label. Informally, it lists the code and the tensor layout, with the settings of the model or of the safeguard. The long function in bf16 is written as the short one. -/
def writtenForm (F : KL.Final.Files) (ofSafeguard : Bool) : Bytes :=
  KL.Bridge.reading F.schedules F.layout ofSafeguard

end Statements
