-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/DrawnServicePlain.lean: lemmas for the service with drawn tapes without a safeguard.
-/
import FaceProof.DrawnServiceKit
import FaceProof.SimulatorComposed
import Face.Numbering
import FaceProof.ProverBitCheckFits
import Face.CompilerHides
import Face.SimulatorShowing

set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference
variable {Weights Safeguard Verdict : Type} (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers)
  (prover : protocol.Prover) (names : ℕ → Bytes) (h : Hash)

theorem digestBytes_digestIn (before after : Bytes) (d : Digest) {offset : ℕ} (length : before.length = offset) :
    digestBytes (digestIn (before ++ digestBytes d ++ after) offset) = digestBytes d := by
  have len : (digestBytes d).length = 32 := length_of_littleEndian _ _
  congr 1
  funext bit
  rw [digestIn, List.append_assoc, List.drop_left' length, List.take_left' len, digestBytes,
    number_eq, littleEndian_eq, HashCore.ofLE_le, Nat.mod_eq_of_lt (lt_of_lt_of_eq (Nat.ofBits_lt_two_pow d) (by norm_num)), Nat.testBit_ofBits_lt _ _ bit.2]

theorem name_cut {a request v₁ v₂ v₃ v₄ v₅ v₆ w₁ w₂ w₃ : Bytes} (d : Digest) (ha : a.length = 4) (hr : request.length = 32) :
    (([0] ++ a ++ digestBytes d ++ v₁ ++ v₂ ++ v₃ ++ v₄ ++ v₅ ++ v₆).drop 1).take 36 =
      a ++ digestBytes (digestIn (a ++ request ++ digestBytes d ++ w₁ ++ w₂ ++ w₃) 36) := by
  rw [List.append_assoc (a ++ request ++ _), List.append_assoc (a ++ request ++ _), digestBytes_digestIn _ _ _ (by simp [ha, hr])]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  rw [← List.append_assoc a, List.take_left' (by simp [ha])]

theorem Protocol.proved_shared (slot : ℕ) : let files := (protocol.prove committers prover names).evaluate h
    (files slot).1 = { (files 0).1 with client := (files slot).1.client } := by
  simp only [Protocol.prove, evaluate_bind, evaluate_pure]

theorem Protocol.proved_name {slot : ℕ} (lt : slot < protocol.slots) : let files := (protocol.prove committers prover names).evaluate h
    ((files slot).1.client.drop 1).take 36 = littleEndian 4 slot ++ digestBytes (digestIn (files slot).2 36) := by
  simp only [Protocol.prove, evaluate_bind, evaluate_pure, evaluate_mapM, List.getD, List.getElem?_map, List.getElem?_range lt, Option.map_some,
    Option.getD_some, Protocol.seals]
  exact name_cut (h _) (length_of_littleEndian _ _) (length_hash h _)

end FlashProve.Compiler

namespace FlashProve.Final.Proof
open VerifiableInference VerifiableInference.Drawn HashCore HashCore.Sh FlashProve.Compiler

theorem relabel {α β γ : Type} (f : α → β) (g : α → γ) (d : γ) (l : List α) :
    ((l.map f).zipIdx.map fun m => (m.1, (l.map g).getD m.2 d)) = l.map fun a => (f a, g a) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have : i < l.length := by simpa using h₂
  simp [List.getD, this]

theorem corrupted_eq {Mode : Type} (batch : Batch Mode) : batch.corrupted = (batch.members.zipIdx.filter (·.1.2)).map (·.1.1) := by
  rw [Batch.corrupted]
  conv_lhs => rw [← List.zipIdx_map_fst 0 batch.members, List.filter_map, List.map_map]
  rfl

end FlashProve.Final.Proof
