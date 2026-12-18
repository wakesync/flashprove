-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/HashEq.lean: the hash function of Face/Hash is the library's, given that the library's BLAKE2b is the plain definition.
-/
import Face.Hash
import FaceProof.CompilerBase

set_option autoImplicit false

namespace FlashProve
open VerifiableInference HashCore

/-- The library's BLAKE2b is the first 32 bytes of the plain definition's 64-byte digest, at every length. -/
def HashIsReference : Prop := ∀ l : Bytes, (Run.Blake2b.Spec.blake2b #[] (FlashProve.spreadBytes l).toArray 64).toList.take 32 = (HashCore.blake2b l).bytes

theorem hashIsReference : HashIsReference := HashCore.Blake2bSpec.spec_eq_bytes

theorem ofBits_fold : ∀ (n : ℕ) (l : List Bool),
    (Nat.ofBits fun k : Fin n => l[k.val]!) = (l.take n).foldr (fun (b : Bool) acc => b.toNat + 2 * acc) 0
  | 0, _ => rfl
  | n + 1, [] => by
    have := ofBits_fold n []
    rw [Nat.ofBits_succ]
    rw [List.take_nil] at this ⊢
    exact (congrArg (2 * · + false.toNat) this)
  | n + 1, a :: l => by
    rw [Nat.ofBits_succ, List.take_succ_cons, List.foldr_cons, ← ofBits_fold n l, Nat.add_comm]
    rfl

theorem blake2b_eq (same : HashIsReference) : blake2b = fun x => digestOfDig (HashCore.blake2b (bytesOfBits x)) := by
  funext x i
  have e : ((List.range (x.length / 8)).map fun j => (Nat.ofBits fun k : Fin 8 => x[8 * j + k.val]!).toUInt8) =
      bytesOfBits x := by
    refine List.map_congr_left fun j _ => ?_
    unfold byteOfBits
    rw [← ofBits_fold]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  unfold blake2b digestOfDig
  simp only [e]
  have hi : i.val / 8 < 32 := by have := i.isLt; omega
  have cut : ∀ b : List UInt8, b[i.val / 8]! = (b.take 32)[i.val / 8]! := fun b => by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  rw [← Array.getElem!_toList, cut, same]
  generalize HashCore.blake2b (bytesOfBits x) = d
  have h8 : i.val % 8 < 8 := Nat.mod_lt _ (by omega)
  rw [Dig.bytes, le, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, h8, decide_true,
    Bool.true_and, Nat.testBit_shiftRight, Nat.div_add_mod, BitVec.testBit_toNat]

end FlashProve
