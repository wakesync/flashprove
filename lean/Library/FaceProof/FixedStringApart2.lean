-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FixedStringApart2.lean: when a protocol's trees are regular.
-/
import FaceProof.FixedStringApart
import FaceProof.RoundSealed
import Face.Trying

set_option autoImplicit false

namespace FlashProve.Compiler
open VerifiableInference HashCore

variable {Name Secret Weights Safeguard Verdict : Type}

/-- The two trees and the trees of the one-time proof are regular. -/
def Committed.RegularTrees (part : Committed Name Secret) : Prop :=
  part.anchor.2.Regular ∧ part.copy.2.Regular ∧ ∀ string options, (part.rounds string options).RegularTrees

structure Protocol.RegularTrees (protocol : Protocol Weights Safeguard Verdict) : Prop where
  model : protocol.model.RegularTrees
  safeguard : ∀ part ∈ protocol.safeguard, part.RegularTrees
  batch : ∀ string options data data', (protocol.rounds string options data data').RegularTrees

theorem Committed.Regular.trees {part : Committed Name Secret} {bound errors} (regular : part.Regular bound errors) : part.RegularTrees :=
  ⟨regular.1, regular.2.1, fun string options => (regular.2.2.1 string options).trees⟩

theorem Protocol.RoundByRound.Regular.trees {protocol : Protocol Weights Safeguard Verdict} {extract extract' goal} {error : Errors}
    {sound : protocol.RoundByRound extract extract' goal error} (regular : sound.Regular) : protocol.RegularTrees :=
  ⟨regular.model.trees, fun part m => (regular.safeguard part m).trees, fun string options data data' =>
    (regular.batch string options data data').trees⟩

end FlashProve.Compiler
