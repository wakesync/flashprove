-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What own.rs has to do. -/
import FV.Gen.Funs
import FV.Proof.Value
import KL.KlvOk
open Aeneas Aeneas.Std Result Tie fv
open FV.ByteIo (bytes)
open Quick.Run (L)
namespace FV.Own

/-- The tests don't depend on the meaning. -/
def noMeaning : KL.Klv.Meaning := ⟨fun _ => True, fun _ => True, fun _ _ _ => True, fun _ _ _ _ _ => True⟩
/-- What the batch's rounds leave for clients. -/
noncomputable def tests (S : KL.Klv.Papers) (checks : List KL.Claim) (σ : KL.Leaves Z) (ρ : KL.Coins Z) : KL.File.Tests ℕ :=
  KL.Klv.meant (S.reading noMeaning (S.terms.packedInputs S.spans S.room S.own)) () (fun _ => checks) (false, σ, ρ)

/-- With this code and these values, the Rust passes only the clients that the tests pass. -/
def Holds (code : Slice U8) (kept : Slice value.Val) (q : KL.File.Tests ℕ) : Prop := ∀ slot masks prompt output,
  own.holds code kept slot masks prompt output ⦃ _ => q.holds slot.val (bytes masks.val) (prompt.val.map (·.val)) (output.val.map (·.val)) = true ⦄ok
/-- Likewise it gives only the tests' verdict. -/
def Reads (code : Slice U8) (kept : Slice value.Val) (q : KL.File.Tests ℕ) : Prop := ∀ slot masks,
  own.bits code kept slot masks ⦃ v => q.verdict slot.val (bytes masks.val) = some v.val ⦄ok
end FV.Own
