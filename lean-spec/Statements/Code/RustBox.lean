-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import RustSpec.Checks
import Statements.Code.SlotsBoxes
import Statements.Code.TwinsBoxes
import Statements.Code.Earlier.RustType
import Emit.Bytecode
set_option autoImplicit false
namespace Statements

/-! **The programs of the Rust verifier.** These functions make the verifier bytecode from the text of a protocol, the auxiliary files and the keys. Length variants are numbered as in the protocol, where the one whose batches read the most places comes first. -/
def bytecode (files : AuxiliaryFiles) :
    Published → ℕ → ByteArray → Option FV.Programs :=
  fun n i keys => (List.ofFn n.rooms.2)[i]?.bind
    (·.bytecode files false keys)
def sameWeightsBytecode (files : AuxiliaryFiles) :
    PublishedSameWeights → ByteArray → Option FV.Programs :=
  fun n => (n.claim.served.rooms.2 0).bytecode files true

/-! **The Rust verifier.** This is the Rust verifier (`RustVerifier`). -/
open FV Aeneas.Std in
def rustVerifier (files : AuxiliaryFiles) : RustVerifier :=
  let bytes v := Quick.Run.L (file v)
  let read (p : fv.files.Programs) : Option Programs :=
    some ⟨file p.weights, file p.safeguard, file p.batch⟩
  { batch n i keys layout C strings requests bySlot := ∃ p w g b,
      bytecode files n i keys.toByteArray = read p ∧
      (fv.verifier.verify p w g b = .ok () ∨ ∃ head head' last,
        fv.once.check p.weights.deref w = .ok head ∧
        fv.once.check p.safeguard.deref g = .ok head' ∧
        fv.batch.check p.batch.deref head.deref head'.deref b = .ok last) ∧
      (layout, C, strings, requests, bySlot) = (b.layout.map bytes,
        w.commitment, stringsOf w g b, requestsOf b,
        b.veiled.val.map fun x => ⟨x.slot.val, x.bits.val, bytes x.opening⟩)
    commit n i keys ofSafeguard C string :=
      ∃ p, ∃ x : fv.files.Committed, ∃ front,
      bytecode files n i keys.toByteArray = read p ∧
      fv.once_proof.first (if ofSafeguard then p.safeguard else p.weights).deref
        0#u8 x.id x.proof = .ok front ∧
      (C, string) = (x.commitment, bytes x.proof)
    sameWeights n keys C M r strings opening := ∃ p own root b,
      sameWeightsBytecode files n keys.toByteArray = read p ∧
      fv.twin.verify p own root b = .ok () ∧
      (C, M, { strings with slotString := [] }) =
        (own.commitment, root.commitment, stringsOf own root b) ∧
      (r, strings.slotString, opening) ∈ requestsOf b }

end Statements
