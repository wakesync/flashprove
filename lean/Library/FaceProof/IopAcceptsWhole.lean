-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopAcceptsWhole.lean: small lemmas for the completeness of a protocol, between the interactive oracle proof and its layout.
-/
import FaceProof.IopAccepts

set_option autoImplicit false
noncomputable section

namespace FlashProve.Iop.Proof
open Compiler

variable {Name α β Secret Weights Safeguard Verdict : Type}

theorem options_small (second : Bool) : ([0, second.toUInt8] : Bytes).all (·.toNat ≤ 1) := by cases second <;> rfl

theorem seal_point {root point answer : Bytes} (r : root.length = 32) (p : point.length = 32) :
    ((root ++ point ++ answer).drop 32).take 32 = point ∧ (root ++ point ++ answer).drop 64 = answer := by
  constructor
  · rw [List.append_assoc, List.drop_left' r, List.take_left' p]
  · exact List.drop_left' (by rw [List.length_append, r, p])

variable [DecidableEq Name]

theorem carried_nil (oracles : Oracles Name) : Carried [] oracles := nofun

omit [DecidableEq Name] in
theorem length_zero32 (index) : (zeroSalts 32 index).length = 32 := by simp [zeroSalts, littleEndian]

end FlashProve.Iop.Proof
