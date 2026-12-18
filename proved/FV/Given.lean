-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The Rust verifier's arguments (src/files.rs) as the Lean verifier's. With Top.lean, this is all of FV that the statement rests on. -/
import FV.Gen.Funs
import KL.RequestGame
import KL.RequestKlv
open Aeneas.Std (U8)
open Aeneas.Std.alloc.vec (Vec)

/-- Rust's bytes as Lean's. -/
def FV.file (v : Vec U8) : ByteArray := (v.val.map fun x => (⟨x.bv⟩ : UInt8)).toByteArray

namespace fv.files
open FV (file)

/-- The 256 bits of the id, lowest first, as klv reads them (KL/Main.lean). -/
def Committed.commitment (c : Committed) : VerifiableInference.Commitment := fun i =>
  (FlashProve.Compiler.number (c.id.val.map fun x => (⟨x.bv⟩ : UInt8))).testBit i
/-- The files that all clients of the batch share. -/
def Batch.shared (b : Batch) (weights safeguard : Committed) : KL.Klv.Shared where
  weights := file weights.proof
  names := file weights.names
  guardWeights := file safeguard.proof
  guardNames := file safeguard.names
  batch := file b.proof
/-- Where each request begins, if requests share slots. -/
def Batch.places (b : Batch) : ByteArray := (b.layout.map file).getD .empty
/-- Prompt, reply and bits. -/
def Client.request (c : Client) : KL.OnRequest.Request := ⟨c.prompt.val.map (·.val), c.output.val.map (·.val), c.bits.val⟩
/-- The same with receipt and opening, as klv takes them. -/
def Client.asked (c : Client) : KL.Klv.Asked := ⟨(c.request.prompt, c.request.reply, file c.receipt), c.request.bits, file c.opening⟩
def Veiled.asked (x : Veiled) : KL.Klv.Veiled := ⟨x.slot.val, x.bits.val, file x.opening⟩
end fv.files

namespace FV.Reading
open fv
def endingOf (s : String) : reading.Ending := if s = "" then .Wrong else if s = "finished" then .Finished else if s = "closed" then .Closed else .Open
/-- What the Rust is told of a request. -/
structure Told (own : reading.Own) (ending : String) (limit : Option ℕ) (cut : Bool) (beyond : Option ℕ) : Prop where
  ending : own.ending = endingOf ending
  limit : own.limit.map (·.val) = limit
  cut : own.cut = cut
  beyond : own.beyond = beyond.isSome
end FV.Reading
