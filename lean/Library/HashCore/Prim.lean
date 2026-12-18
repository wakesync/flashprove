-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Prim.lean: the primes, the field's type and operations, and little-endian bytes.
Their fast twins are in HashCore/Fast/Prim.lean, which everything else imports.
-/

namespace HashCore

/-- The field's prime. -/
def p : Nat := 2 ^ 160 - 21 * 2 ^ 32 + 1
/-- The key's prime. -/
def q : Nat := 2 ^ 31 - 1

theorem p_pos : 0 < p := Nat.succ_pos _
theorem F.p_lit : p = 1461501637330902918203684832716283019565738229761 := by decide
attribute [irreducible] p

/-- The field: a number below p, kept as three machine words in base 2 ^ 54. -/
structure F where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  ok : w0.toNat < 2 ^ 54 ∧ w1.toNat < 2 ^ 54 ∧ w0.toNat + 2 ^ 54 * w1.toNat + 2 ^ 108 * w2.toNat < p

namespace F
/-- The representative in [0, p). -/
def val (a : F) : Nat := a.w0.toNat + 2 ^ 54 * a.w1.toNat + 2 ^ 108 * a.w2.toNat
/-- The word of a number below p. -/
def ofLt (n : Nat) (h : n < p) : F :=
  ⟨(n % 2 ^ 54).toUInt64, (n / 2 ^ 54 % 2 ^ 54).toUInt64, (n / 2 ^ 108).toUInt64, by
    rw [p_lit] at h ⊢
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega⟩
/-- f n (known_eq), by cases on n. -/
def known {α : Type} (f : Nat → α) : Nat → α
  | 0 => f 0
  | n + 1 => f (n + 1)
theorem known_eq {α : Type} (f : Nat → α) (n : Nat) : known f n = f n := by cases n <;> rfl
/-- The residue of a natural number. -/
def ofNat (n : Nat) : F := known (fun n => ofLt (n % p) (Nat.mod_lt _ p_pos)) n
/-- The residue of g of the numbers of a and b. -/
def op2 (g : Nat → Nat → Nat) (a b : F) : F := known (fun x b => known (fun y => ofNat (g x y)) (val b)) a.val b
/-- Addition mod p. -/
def add (a b : F) : F := op2 (fun x y => x + y) a b
/-- Subtraction mod p. -/
def sub (a b : F) : F := op2 (fun x y => p - y + x) a b
/-- Multiplication mod p. -/
def mul (a b : F) : F := op2 (fun x y => x * y) a b
/-- Negation mod p. -/
def neg (a : F) : F := known (fun x => ofNat (p - x)) a.val

theorem isLt (a : F) : a.val < p := a.ok.2.2
theorem val_ofLt (n : Nat) (h : n < p) : (ofLt n h).val = n := by
  rw [p_lit] at h
  simp only [val, ofLt, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  omega
theorem val_ofNat (n : Nat) : (ofNat n).val = n % p := by rw [ofNat, known_eq, val_ofLt]
theorem val_op2 (g : Nat → Nat → Nat) (a b : F) : (op2 g a b).val = g a.val b.val % p := by
  simp only [op2, known_eq, val_ofNat]
theorem ext {a b : F} (h : a.val = b.val) : a = b := by
  obtain ⟨a0, a1, a2, ha⟩ := a
  obtain ⟨b0, b1, b2, hb⟩ := b
  simp only [val] at h
  have e0 : a0 = b0 := UInt64.toNat_inj.1 (by omega)
  have e1 : a1 = b1 := UInt64.toNat_inj.1 (by omega)
  have e2 : a2 = b2 := UInt64.toNat_inj.1 (by omega)
  subst e0 e1 e2
  rfl
theorem val_ops : (∀ a b, (add a b).val = (a.val + b.val) % p) ∧ (∀ a b, (mul a b).val = (a.val * b.val) % p) ∧
    (∀ a b, (sub a b).val = (p - b.val + a.val) % p) ∧ ∀ a, (neg a).val = (p - a.val) % p :=
  ⟨val_op2 _, val_op2 _, val_op2 _, fun _ => by rw [neg, known_eq, val_ofNat]⟩
attribute [irreducible] add sub mul neg op2 ofNat ofLt val
end F

/-- A byte string. -/
abbrev Bytes := List UInt8

/-- The low k bytes of n, little-endian. -/
def le (k n : Nat) : Bytes := (List.range k).map fun i => (n >>> (8 * i)).toUInt8
/-- The number whose little-endian bytes are l. -/
def ofLE (l : Bytes) : Nat := l.foldr (fun b acc => b.toNat + 256 * acc) 0

end HashCore
