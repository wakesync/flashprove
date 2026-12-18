-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherIop.lean: the compiler on interactive oracle proofs with a layout.
Limits: the proof system of a protocol that follows a layout is a reading of that protocol, not a second text. The statement speaks of
public-coin proof systems of the shape of Face/Iop. The bound on the verifier's queries (few), Small and Within are premises on the compiled object.
No statement here gives one value of the interaction for a whole proof system.
-/
import FaceProof.IopCompiled
import Face.IopLinks
import FaceProof.IopHidesDress

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open VerifiableInference

namespace FlashProve.Iop
open Compiler

variable {Name α Weights Safeguard Verdict : Type} {iop : Protocol Weights Safeguard Verdict} {layout : ProtocolLayout iop.Name}

theorem laidOutRoundByRound {goal errors bounds} (sound : iop.RoundByRound goal errors) (regular : iop.Regular layout errors bounds) :
    ∃ compiled : (iop.laidOut layout).RoundByRound iop.model.extract iop.extractSafeguard goal bounds, compiled.Regular ∧ compiled.Good = sound.Good ∧
      ∀ total, iop.RegularLinks layout errors total → Nonempty (compiled.WithLinks (iop.links layout) total) :=
  Proof.laidOutRoundByRound sound regular

end FlashProve.Iop
