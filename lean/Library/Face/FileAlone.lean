-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/FileAlone.lean: a commitment to raw values with one file that is checked under it alone, as an argument system, so that the library's opened forms of soundness speak of it. A definition.
-/
import Face.Service

set_option autoImplicit false
noncomputable section

namespace VerifiableInference

/-- **Laying and checking.** Its weights are raw values, of which nothing is asked; lay commits to them on a tape; a proof is a file of bytes; the verifier runs the check on the commitment and the file and reads neither prompt nor output. Its next word and prover are blanks that no statement on it reads. -/
@[reducible] def fileAlone {Raw Tape File : Type} [Inhabited File] (sample : RandomizedOracleAlgorithm Tape) (lay : Raw → Tape → DeterministicOracleAlgorithm Commitment)
    (check : Commitment → File → DeterministicOracleAlgorithm Bool) : ArgumentSystem :=
  ⟨Raw, Unit, fun _ => (), Tape, File, fun _ _ => none, sample, lay, fun _ _ _ _ => .done default, fun commitment _ _ file => check commitment file⟩

end VerifiableInference
