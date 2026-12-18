-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Faster forms of strings. -/
import Run.Numbers
noncomputable section
def instDecidableEqChar.quick : DecidableEq Char := fun a b => .byTest (a.1.1.1.1.beq b.1.1.1.1) (by simp [Char.ext_iff, ← UInt32.toNat_inj])
theorem instDecidableEqChar.quick_eq : instDecidableEqChar = instDecidableEqChar.quick := Subsingleton.elim ..
def byte (n : ℕ) : UInt8 := ⟨⟨⟨n % 128, (Nat.mod_lt n (by decide)).trans (by decide)⟩⟩⟩
def letter (n : ℕ) : Char := ⟨⟨⟨⟨n % 128, (Nat.mod_lt n (by decide)).trans (by decide)⟩⟩⟩, .inl ((Nat.mod_lt n (by decide)).trans (by decide))⟩
theorem encode_letter (n) : String.utf8EncodeChar (letter n) = [byte n] := by
  have : ∀ k : Fin 128, String.utf8EncodeChar (letter k) = [byte k] := by decide +kernel
  simpa [letter, byte] using this ⟨n % 128, Nat.mod_lt n (by decide)⟩
def encoded : List Char → List UInt8 := List.rec [] fun c _ r => Bool.rec (String.utf8EncodeChar c ++ r) (byte c.1.1.1.1 :: r) (c.1.1.1.1.ble 127)
theorem encoded_eq (l : List Char) : l.utf8Encode = ⟨⟨encoded l⟩⟩ := by
  suffices l.flatMap String.utf8EncodeChar = encoded l by ext1; simp [List.utf8Encode, this]
  induction l with | nil => rfl | cons c l ih =>
    rw [List.flatMap_cons, ih]; simp only [encoded]; cases h : c.1.1.1.1.ble 127; · rfl
    obtain ⟨⟨⟨n, _⟩⟩, _⟩ := c; have : n % 128 = n := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h))
    rw [show Char.mk _ _ = letter n by simp [letter, this], encode_letter]; simp [letter, byte]
def String.ofList.quick (l : List Char) : String := ⟨⟨⟨encoded l⟩⟩, encoded_eq l ▸ (String.ofList l).2⟩
theorem String.ofList.quick_eq : String.ofList = String.ofList.quick := funext fun l => String.toByteArray_inj.1 (encoded_eq l)
theorem encoded_letters (l : List ℕ) : encoded (l.map letter) = Consts.mapped byte l := by
  induction l with | nil => rfl | cons n l ih =>
    have : (letter n).1.1.1.1.ble 127 = true := Nat.ble_eq_true_of_le (Nat.le_of_lt_succ (Nat.mod_lt n (by decide)))
    simp only [encoded, Consts.mapped, List.map] at ih ⊢; rw [this, ih]; simp [letter, byte]
def ascii (l : List ℕ) : String := ⟨⟨⟨Consts.mapped byte l⟩⟩, encoded_letters l ▸ (String.ofList.quick _).2⟩
/-- So many letters, as digits of base 128 above four that are free. -/
def lettered (length n : ℕ) : String := ascii (Nat.rec (fun _ => []) (fun _ r n => n :: r (Nat.div n 128)) length (Nat.div n 268435456))
def String.toList.quick (s : String) : List Char := String.rec (fun b _ => Bool.rec s.toList (Consts.mapped (letter ·.1.1.1) b.1.1)
  (Consts.every b.1.1 (·.1.1.1.ble 127))) s
theorem String.toList.quick_eq : String.toList = String.toList.quick := by
  funext ⟨⟨⟨l⟩⟩, v⟩; simp only [quick]; generalize h : Consts.every .. = b; cases b; · rfl
  refine (congrArg _ (String.toByteArray_inj.1 ?_)).trans String.toList_ofList
  refine .trans ?_ (encoded_eq _).symm; dsimp only; congr 2; clear v
  induction l with | nil => rfl | cons x l ih =>
    cases g : x.1.1.1.ble 127 <;> simp only [Consts.every, g] at h; · cases h
    obtain ⟨⟨n, _⟩⟩ := x; have : n % 128 = n := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true g))
    refine (congrArg _ (ih h)).trans ?_; dsimp only at g; simp only [encoded, Consts.mapped, letter, byte, this, g]
theorem joined (a b : ByteArray) : a ++ b = ⟨⟨Consts.Rec.append a.1.1 b.1.1⟩⟩ := by
  obtain ⟨⟨a⟩⟩ := a; obtain ⟨⟨b⟩⟩ := b; ext1; simp [← Consts.Rec.append.eq]
def String.append.quick (s t : String) : String := ⟨⟨⟨Consts.Rec.append s.1.1.1 t.1.1.1⟩⟩, joined .. ▸ (s ++ t).2⟩
theorem String.append.quick_eq : String.append = String.append.quick := funext₂ fun _ _ => String.toByteArray_inj.1 (joined ..)
end
