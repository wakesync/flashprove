-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/CompilerSkip.lean: the check of a weights file, whose one-time proof is left out where the verifier keeps its digest from a
check of an earlier request.
-/
import Face.Compiler

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference

variable {Weights Safeguard Verdict : Type}

/-- The first block of Committed.check: the weights file gives the commitment, and its proof passes or is left out at the kept digest. It gives the file's head, the copies' root and the index. -/
def Committed.first {Name Secret : Type} [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (commitment : Commitment) (weightsFile : Bytes)
    (kept : Option Digest) : Check (Bytes × Bytes × Bytes) :=
  Reading.whole weightsFile do
    let options ← read 2
    let sealRoot ← read 32
    let copiesRoot ← read 32
    let index ← read part.indexLength
    guard (options.all (·.toNat ≤ 1) ∧ (← part.commitment sealRoot) = commitment)
    let statement := part.configuration ++ (← part.fileHashes) ++ options ++ sealRoot ++ copiesRoot
    (if kept = none then do
        let anchorRoot ← part.unseal sealRoot
        guard ((← (part.rounds string options).start part.label statement
          [(part.anchor.1, part.anchor.2, anchorRoot), (part.sealName, part.sealShape, sealRoot)]) = index)
      else do
        guard (kept = some (← part.keep commitment weightsFile))
        set ([] : Bytes))
    pure (options ++ sealRoot ++ copiesRoot ++ index, copiesRoot, index)

end FlashProve.Compiler
