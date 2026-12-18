-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Fixing
import Statements.Code.FlashProveInterpreter
import Statements.CommittedMatrices
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable [intake : KL.Final.Intake]

/-! **The codes of a description.** For each secret, the code (`MatrixCode`) has the sizes of its commitment format. The tensors are read off the part of the matrix that holds the secret, by the maps of the translator (`translate`). A description that isn't read as a parsed one has the zero code. -/
def matrixCode (description : flashProveChecker.VerifierDescription)
    (ofSafeguard : Bool) : MatrixCode :=
  match chosen fun V : ParsedVerifierDescription => V.last = description.last ∧
    ∀ i, (description.raw i).ReadAs (V.variant (.ofNat _ i)) with
  | some V =>
    let S := V.format ofSafeguard
    let read := bif ofSafeguard then safeguardTensorsOf else tensorsOf
    ⟨S.rows + S.spareRows, S.tails + S.columns, S.skipped, fun M =>
      read ((V.contents 0).layout.laid.headD []) (arrayOf
        fun (r : Fin S.rows) (k : Fin S.columns) => M r (S.tails + k))⟩
  | none => ⟨0, 0, 0, 0⟩

end Statements
