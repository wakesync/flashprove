-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalPolicy
import KL.RuleSums
import Proofs.Earlier.Digests
import Proofs.Hash.Blake
import Proofs.Standard.Oracle

/-! The page's concrete hashes are the implementation's. -/

namespace Proofs.Surface
open Statements
open Quick.Run (L)

theorem toList_eq (b : ByteArray) : b.toList = L b := by
  have k i r : ByteArray.toList.loop b i r = r.reverse ++ (L b).drop i := by
    fun_induction ByteArray.toList.loop b i r with
    | case1 i r lt ih => rw [← Quick.Run.L_length] at lt; rw [ih, List.drop_eq_getElem_cons lt, Quick.Run.get!_eq, List.getD_eq_getElem _ _ lt]; simp
    | case2 i r ge => rw [List.drop_eq_nil_of_le (by rw [Quick.Run.L_length]; omega), List.append_nil]
  exact k 0 []

theorem concreteHash_L (x : ByteArray) : concreteHash (L x) = L (KL.Hash.blake false x) := by
  rw [concreteHash, Proofs.Hash.blake2bHash_eq, KL.Hash.blake_eq]; rfl

theorem concreteHash_toList (x : ByteArray) : concreteHash x.toList = L (KL.Hash.blake false x) := by
  rw [toList_eq, concreteHash_L]

theorem blake_eq (x) : KL.Hash.blake false x = (concreteHash x.toList).toByteArray := by
  rw [concreteHash_toList, Standard.toByteArray_eq]

theorem writtenHash_eq : writtenHash = KL.Bridge.hexDigest := by
  funext x
  rw [writtenHash, KL.Bridge.hexDigest, ← concreteHash_L, Quick.Run.L_toByteArray, KL.Bridge.hex]
  refine congrArg (List.flatMap · _) (funext fun b => ?_)
  obtain ⟨⟨b⟩⟩ := b; revert b; decide +kernel

theorem fingerprint_eq : fingerprint = KL.Says.digest := by
  funext x
  rw [fingerprint, writtenHash_eq]; rfl

theorem digests_eq : List.map (concreteHash ·.toList) = KL.Bridge.digests := by
  funext l
  simp only [KL.Bridge.digests, concreteHash_toList]
  generalize KL.Hash.blake false = f
  rw [List.map_map]; rfl

theorem label_iff (a b : String) : KL.Entry.label a = KL.Entry.label b ↔ fingerprint a.toUTF8.toList = fingerprint b.toUTF8.toList := by
  have chars : Function.Injective UInt8.toChar := fun a b e => UInt8.toUInt32_inj.1 (congrArg Char.val e)
  simp only [KL.Entry.label, ← String.toList_inj, String.toList_append, String.toList_ofList, fingerprint_eq,
    List.append_cancel_left_eq, List.map_inj_right (f := fun x : UInt8 => x.toChar) chars]

theorem lot_eq (salt : String) (i : ℕ) : (concreteHash ("pick\n" ++ salt ++ "\nrequest-" ++ ("".pushn '0' (8 - (toString i).length) ++ toString i) ++ "\t").toUTF8.toList).map (·.toNat) =
    KL.Reading.lotOf salt i := by
  rw [concreteHash_toList, ← String.append_assoc]; rfl

end Proofs.Surface
