-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Defs.lean: the field, bytes, digests, tables and sums that every other file reads.
Fast twins of these definitions are in HashCore/Fast/Defs.lean.
-/
import HashCore.Fast.Prim
namespace HashCore

namespace F
instance : Add F := ⟨add⟩
instance : Sub F := ⟨sub⟩
instance : Mul F := ⟨mul⟩
instance : Neg F := ⟨neg⟩

/-- The residue of an integer. -/
def ofInt (z : Int) : F := ofNat (z % (p : Int)).toNat
/-- ofInt with no division for a small integer. -/
def ofInt.fast (z : Int) : F := if 0 ≤ z then ofNat z.toNat else neg (ofNat (-z).toNat)
@[csimp] theorem ofInt_eq_fast : @ofInt = @ofInt.fast := by
  funext z
  apply ext
  simp only [ofInt, ofInt.fast]
  split <;> simp only [val_ofNat, val_ops.2.2.2, p_lit] <;> omega

instance : NatCast F := ⟨ofNat⟩
instance : IntCast F := ⟨ofInt⟩
instance (n : Nat) : OfNat F n := ⟨ofNat n⟩
instance : Zero F := ⟨ofNat 0⟩
instance : One F := ⟨ofNat 1⟩
instance : Inhabited F := ⟨ofNat 0⟩

/-- Square and multiply, with fuel at least the number of bits of n. -/
def powFuel : Nat → F → Nat → F
  | 0, _, _ => 1
  | f + 1, a, n =>
    if n = 0 then 1
    else if n % 2 = 1 then a * powFuel f (a * a) (n / 2)
    else powFuel f (a * a) (n / 2)

instance : Pow F Nat := ⟨fun a n => powFuel n a n⟩
/-- The inverse is the power p - 2, so 0 has inverse 0. -/
instance : Inv F := ⟨fun a => a ^ (p - 2)⟩
theorem val_add (a b : F) : (a + b).val = (a.val + b.val) % p := val_ops.1 a b
theorem val_mul (a b : F) : (a * b).val = (a.val * b.val) % p := val_ops.2.1 a b
theorem val_sub (a b : F) : (a - b).val = (p - b.val + a.val) % p := val_ops.2.2.1 a b
theorem val_neg (a : F) : (-a).val = (p - a.val) % p := val_ops.2.2.2 a
end F

/-- A digest of the hash. -/
abbrev Dig := BitVec 256

/-- A digest's 32 bytes. -/
def Dig.bytes (d : Dig) : Bytes := le 32 d.toNat
/-- The digest with these little-endian bytes. -/
def Dig.ofBytes (b : Bytes) : Dig := BitVec.ofNat 256 (ofLE b)

/-- f 0 + .. + f (n - 1). -/
def sumTo {α : Type} [Add α] [Zero α] : Nat → (Nat → α) → α
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- f 0 * .. * f (n - 1). -/
def prodTo {α : Type} [Mul α] [One α] : Nat → (Nat → α) → α
  | 0, _ => 1
  | n + 1, f => prodTo n f * f n

end HashCore
