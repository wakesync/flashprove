-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BareSides.lean: checks with modes and links, run with their work and accounted with no credit for it. -/
import FaceProof.ChargedOnce.Verdicts
import FaceProof.BareCompiled.FreeGame
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game
variable {h : Hash} {H : Log}
section part
variable {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret} {Z : Family Name} {string : List Bytes} {sampleError : ℝ≥0∞} {Sep : Oracle → Bytes → Prop} {errors linkErrors : Bytes → List ℝ≥0∞}
def LinkProof.marked (link : LinkProof Name) : LinkProof Name := ⟨link.label, fun s o => (link.rounds s o).marked⟩
end part

variable {Mode Weights Safeguard Verdict : Type} (M : Modes Mode Weights Safeguard Verdict) (g : Committed M.Name Safeguard)
variable {M g} {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {goal : ∀ mode, (M.at mode).Goal} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields : ℕ}
/-- What one check may cost: both one-time proofs, the links that it brings, each with a sample, and the batch. -/
def checkCharge (charge : FileKind → ℝ≥0∞) (links : LinkFiles) : ℝ≥0∞ := (charge .sample + charge .offline) + (charge .sample + charge .safeguardOffline) + charge .online +
  ((if links.1.isSome then charge .sample + charge .link else 0) + if links.2.isSome then charge .sample + charge .safeguardLink else 0)
end FlashProve.Compiler
