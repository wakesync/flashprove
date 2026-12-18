-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Executable.Lemmas
import Proofs.Goals.Notes
import Proofs.Surface.Lengths

/-! The note that ends a stored result. -/

namespace Proofs.Picked
open Statements hiding littleEndian
open KL.Klv
open FlashProve.Compiler (littleEndian)
open Quick.Run (L)

/-- Parts, each behind its length. -/
def laidOut (parts : List ByteArray) : List UInt8 := parts.flatMap fun p => littleEndian 8 p.size ++ L p

theorem fold_eq (parts : List (Task ByteArray)) (a : ByteArray) :
    L (parts.foldl (fun a t => a ++ (littleEndian 8 t.get.size).toByteArray ++ t.get) a) = L a ++ laidOut (parts.map (·.get)) := by
  induction parts generalizing a with
  | nil => simp [laidOut]
  | cons t l ih => rw [List.foldl_cons, ih]; simp [laidOut, L]

theorem cut_end {a : ByteArray} (small : a.size < 2 ^ 64) (n) : ∀ (parts front rest z), n ≤ List.length parts → L a = front ++ (laidOut parts ++ rest) →
    ((cutUp a n front.length).getLastD (z, front.length)).2 = (front ++ laidOut (parts.take n)).length := by
  induction n with
  | zero => intros; simp [cutUp, laidOut]
  | succ n ih =>
    rintro (_ | ⟨p, parts⟩) front rest z few e; · cases few
    have eight : (littleEndian 8 p.size).length = 8 := by simp [littleEndian]
    have cons (l) : laidOut (p :: l) = littleEndian 8 p.size ++ L p ++ laidOut l := rfl
    have lt : p.size < 2 ^ 64 := by
      have := congrArg List.length e
      simp only [cons, List.length_append, L, Array.length_toList, ByteArray.size_data] at this; omega
    have size : (Quick.Run.rd8 a front.length).toNat = p.size := by
      rw [Quick.Run.rd8_toNat, e, List.drop_left, cons, List.append_assoc, List.append_assoc, Quick.Run.ofLE_append, eight,
        show littleEndian = HashCore.le from rfl, Quick.Run.ofLE_le, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_eq_of_lt lt]
    have len : front.length + 8 + p.size = (front ++ (littleEndian 8 p.size ++ L p)).length := by
      simp only [List.length_append, eight, L, Array.length_toList, ByteArray.size_data]; omega
    rw [cutUp, size, List.getLastD_cons, len, ih parts _ rest _ (Nat.le_of_succ_le_succ few) (by rw [e, cons]; simp only [List.append_assoc]),
      List.take_succ_cons, cons, List.append_assoc]

attribute [local irreducible] KL.Bridge.hexDigest String.fromUTF8! KL.Ends.Lineup.name in
theorem settings_eq (T laid) (tail : String) : ∃ rest, (KL.Entry.settings T laid ++ tail).toList = laid.lineup.name.toList ++
    ' ' :: ((String.fromUTF8! (KL.Bridge.hexDigest laid.lineup.bytes).toByteArray).toList ++ ',' :: rest) := by
  have plain (a : String) : toString a = a := rfl
  have cut (N D R : String) : ∃ rest, (N ++ (" " ++ (D ++ (", question " ++ R)))).toList = N.toList ++ ' ' :: (D.toList ++ ',' :: rest) :=
    ⟨" question ".toList ++ R.toList, by simp⟩
  obtain ⟨R, e⟩ : ∃ R, KL.Entry.settings T laid = laid.title ++ (", question " ++ R) := by
    unfold KL.Entry.settings; generalize laid.title = t
    simp only [String.append_assoc]; rw [plain t, plain ", question "]
    generalize toString T.terms.question ++ _ = R
    exact ⟨R, rfl⟩
  rw [e, KL.Bridge.Setup.title]; simp only [String.append_assoc]
  exact cut _ _ (R ++ tail)

open KL.Entry in
attribute [local irreducible] readKept writeKept noteOf KL.Entry.checked farOf KL.Entry.fits Kept.sealedAll sealsPass KL.Hash.blake KL.Main.hex in
/-- The seal only adds to the note. -/
theorem sealed_note {build digest a sealed b} (h : sealingAll build digest a sealed = some b) : ∃ more, noteOf b = noteOf a ++ more := by
  simp only [sealingAll, told_eq, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨k, -, k', -, -, ⟨-, v, -⟩, rfl⟩ := h
  exact ⟨_, v.trans (by simp only [onceNote, sealedNote, toString, String.append_assoc]; rfl)⟩

end Proofs.Picked
