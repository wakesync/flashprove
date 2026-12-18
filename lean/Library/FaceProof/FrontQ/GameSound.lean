-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQ/GameSound.lean: lemmas on slotRead, and ProofFiles.under, for a protocol whose rounds read a number.
-/
import Face.CompilerService
import FaceProof.RoundEach
import FaceProof.TryingEach
import FaceProof.ProverGeneralTrees

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Weights Safeguard Verdict : Type} {fam : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors}

/-- Every question of the bit check's reading of one file is silent, under every hash function. -/
theorem hush_slotRead (p : Protocol Weights Safeguard Verdict) (batch : Bytes × p.Outcome) (file : Bytes) :
    HushC (p.slotRead batch file) Any := by
  unfold Protocol.slotRead
  refine HushC.whole' ?_
  iterate 4 refine HushR.bind' (HushR.read' _) fun _ _ => ?_
  refine HushR.bind' (HushR.lift' (HushA.hash' (quiet_tagged (by omega) (by omega) (by omega) _))) fun _ _ => ?_
  refine HushR.bind' (HushR.lift' (HushA.hash' (quiet_tagged (by omega) (by omega) (by omega) _))) fun _ hd => ?_
  refine HushR.bind' (HushR.paths' ?_) fun _ _ => ?_
  · intro e m
    rw [List.mem_singleton.1 m]
    exact hd
  · split
    · exact HushR.pure' trivial
    · exact HushR.failure'

theorem slotRead_silent (p : Protocol Weights Safeguard Verdict) (batch : Bytes × p.Outcome) (file : Bytes) (h : Hash) :
    Silent (asks h (p.slotRead batch file).run) :=
  (hush_slotRead p batch file h).1

/-- The files with the client's own second commitment in the field that the compiler's check reads. -/
abbrev ProofFiles.under (files : ProofFiles) (commitment' : Commitment) : ProofFiles :=
  { files with safeguardCommitment := commitment' }

end FlashProve.Compiler
