-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Swift
/- Strings for the kernel: linear, and compared as numbers. -/
namespace Consts
def bytes (s : String) : List UInt8 := s.toByteArray.data.toList
theorem bytes_inj {s t : String} (h : bytes s = bytes t) : s = t := String.toByteArray_inj.1 (ByteArray.ext (Array.ext' h))
theorem bytes_ofList (l : List Char) : bytes (.ofList l) = l.flatMap String.utf8EncodeChar := by simp [bytes, List.utf8Encode]
def ofBytes (l : List UInt8) (s : String) (h : bytes s = l) : String := ⟨⟨⟨l⟩⟩, h ▸ s.isValidUTF8⟩
theorem ofBytes_eq {l s h} : ofBytes l s h = s := bytes_inj h.symm
def encode (c : Char) (l : List UInt8) : List UInt8 := cond (Nat.ble 128 c.toNat) (String.utf8EncodeChar c ++ l) (.ofNat c.toNat :: l)
theorem low : ∀ n < 128, String.utf8EncodeChar (.ofNat n) = [.ofNat n] ∧ (Char.ofNat n).toNat = n := by decide +kernel
theorem encode_eq (c l) : encode c l = String.utf8EncodeChar c ++ l := by
  unfold encode; cases e : Nat.ble 128 c.toNat; swap; · rfl
  have := (low c.toNat (Nat.lt_of_not_le fun h => by simp [Nat.ble_eq_true_of_le h] at e)).1; rw [Char.ofNat_toNat] at this; rw [this]; rfl
noncomputable def ofList (l : List Char) : String := ofBytes (List.rec [] (fun c _ ih => encode c ih) l) (.ofList l) (by
  rw [bytes_ofList]; induction l; rfl; rename_i ih; rw [List.flatMap_cons, ih, ← encode_eq])
@[swift] theorem ofList_eq : @String.ofList = @ofList := funext fun _ => ofBytes_eq.symm
def toList (s : String) : List Char := cond ((bytes s).all (Nat.ble ·.toNat 127)) ((bytes s).map (.ofNat ·.toNat)) s.toList
@[swift] theorem toList_eq : @String.toList = @toList := funext fun s => by
  unfold toList; cases e : (bytes s).all _; · rfl
  rw [cond, ← String.toList_ofList (l := List.map _ _)]; congr 1; apply bytes_inj; rw [bytes_ofList]
  generalize bytes s = l at e; induction l; rfl
  rename_i b l ih; rw [List.all_cons, Bool.and_eq_true] at e
  rw [List.map_cons, List.flatMap_cons, ← ih e.2, (low _ (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true e.1))).1, UInt8.ofNat_toNat]; rfl
@[reducible] def joinTwo : Append String := ⟨fun a b => ofBytes (bytes a ++ bytes b) (a ++ b) (by simp [bytes])⟩
@[swift] theorem join_eq : @instAppendString = @joinTwo := congrArg Append.mk (funext₂ fun _ _ => ofBytes_eq.symm)
noncomputable def numberOf (l : List UInt8) : ℕ := List.rec 1 (fun b _ ih => Nat.add (Nat.mul ih 256) b.toNat) l
theorem numberOf_inj : ∀ {l m}, numberOf l = numberOf m → l = m := by
  have pos l : 0 < numberOf l := by induction l; decide; rename_i ih; exact Nat.add_pos_left (Nat.mul_pos ih (by decide)) _
  have e b l : numberOf (b :: l) = numberOf l * 256 + b.toNat := rfl
  intro l; induction l with
  | nil => rintro (_ | ⟨b, m⟩) h; rfl; have := pos m; rw [e] at h; change 1 = _ at h; omega
  | cons a l ih =>
    rintro (_ | ⟨b, m⟩) h; · have := pos l; rw [e] at h; change _ = 1 at h; omega
    rw [e, e] at h; have := a.toNat_lt; have := b.toNat_lt
    rw [ih (show numberOf l = numberOf m by omega), UInt8.toNat_inj.1 (show a.toNat = b.toNat by omega)]
noncomputable def number (s : String) : ℕ := numberOf (bytes s)
noncomputable def same (s t : String) : Decidable (s = t) := decidable_of_iff (Nat.beq (number s) (number t) = true) ⟨fun h => bytes_inj (numberOf_inj (Nat.eq_of_beq_eq_true h)), fun h => h ▸ Nat.beq_refl _⟩
@[swift] theorem same_eq : @String.decEq = @same := Subsingleton.elim ..
noncomputable def same' : DecidableEq String := same
@[swift] theorem same_eq' : @instDecidableEqString = @same' := Subsingleton.elim ..
end Consts
