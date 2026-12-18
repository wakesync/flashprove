-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvPacked.lean: the program for packed requests, whose layout comes with the proof. -/
import KL.KlvLink
import Face.ChargedOnceVerdicts
namespace KL.Klv
open KL.File KL.Hash HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped NNRat

variable (T : Papers) (round total : ℚ≥0) (proofs : Run.Proofs) (rest : Unit → Bool)
/-- **The program.** -/
def programPacked (log : Bool) (c c' : Commitment) (layout : ByteArray) (f : Shared) (later : Option ByteArray × Option ByteArray) (all : List Client) (evidence : List ByteArray) :
    List Bool × Option (List (ℕ × ℕ)) :=
  let S := (T.under layout).thin; let found := if T.Fits layout then (ahead T true round total proofs rest).bind fun R => checkedLinked S log true R c c' f later else none
  (clients S true found all, readings S true found evidence)
def Papers.pick (b : ByteArray) : Option {b // T.Fits b} := if h : T.Fits b then some ⟨b, h⟩ else none
theorem packed_apart (M) : Function.Injective (T.packed M).describe := fun _ _ h => Subtype.ext (Quick.Run.L_inj (List.append_cancel_left h))
end KL.Klv
