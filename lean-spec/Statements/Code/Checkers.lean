-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Executable
import Statements.Code.Identifiers
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The summary of a length variant.** A program of the implementation reads a raw verifier description (`RawVerifierDescription`), and gives a short _summary_ of its length variant or fails. It may also be given a prover description, which it then validates, and a mark that the length variant is restricted (`ExtendedProverCheck`). -/
def RawVerifierDescription.summary (raw : RawVerifierDescription)
    (proverDescription : Option KL.Klv.Scrolls)
    (isPartial : Bool) : Option KL.Klp.Rooms.Line :=
  KL.Klp.Rooms.room raw.certificates raw.oneTimeNames raw.batchNames
    proverDescription isPartial raw.statement raw.tokens raw.pin raw.texts

/-! **Tapes of the common size.** The prover description of a length variant _with the common tape_ states a tape (`ListedProgram`) of $2^{32}$ lines of $2^{40}$ cells in its data for the first attempt at a batch, and is otherwise unchanged. -/
def withCommonTape (X : KL.Klv.Scrolls) : KL.Klv.Scrolls :=
  { X with batch :=
    ({ X.batch.1 with slots := 2 ^ 32, size := 2 ^ 40 }, X.batch.2) }

end Statements
