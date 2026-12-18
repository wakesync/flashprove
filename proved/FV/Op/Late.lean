-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Arithmetic modulo a late prime: the meaning of the instructions of op_late.rs.
   Code 8 makes the register of a modulus, which the others take as their first argument. -/
import FV.Op.Sum
import FV.Op.Halves
import FV.Op.Bits
namespace FV.Op.Late

/-- Row i is the integer with n limbs of 64 bits, which are the least absolute values of the entries from stride * i on. -/
noncomputable def limbs (h : ℕ) (table : Val) (rows stride n : ℕ) : Val :=
  .table (.late h) rows fun i => ((∑ j ∈ Finset.range n, (table.f (stride * i + j)).valMinAbs * 2 ^ (64 * j) : ℤ) : ZMod (2 * h + 1))
/-- The numbers of the residues, or of 2 ^ 128 times them, modulo p. -/
noncomputable def lifted (h : ℕ) (table : Val) (n grown : ℕ) : Val := .table .F n fun i => (ZMod.val ((if grown = 1 then 2 ^ 128 else 1) * table.tab (.late h) i) : Z)
/-- 1 / 2 ^ 128. The Rust holds residues times 2 ^ 128, so this factor spares products where numbers come and go. -/
def unit (h : ℕ) : ZMod (2 * h + 1) := (h + 1 : ℕ) ^ 128
theorem cancel (h : ℕ) (a : ZMod (2 * h + 1)) : 2 ^ 128 * (unit h * a) = a := by
  have := ZMod.natCast_self (2 * h + 1)
  rw [← mul_assoc, unit, ← mul_pow, show (2 : ZMod (2 * h + 1)) * (h + 1 : ℕ) = 1 by push_cast at this ⊢; linear_combination this, one_pow, one_mul]

noncomputable def under (h code : ℕ) (x : List Val) (w : List ℕ) : Val := match code with
  | 0 => Sum.constants (.late h) w
  | 1 => Sum.sum (.late h) x w
  | 2 => Table.halve (.late h) x w
  | 3 => Table.raise (.late h) x w
  | 4 => Bits.spread (.late h) (x.getD 0 .none) (w.getD 0 0) (w.getD 1 0)
  | 5 => limbs h (x.getD 0 .none) (w.getD 0 0) (w.getD 1 0) (w.getD 2 0)
  | 6 => lifted h (x.getD 0 .none) (w.getD 0 0) (w.getD 1 0)
  | 7 => .table (.late h) 1 fun _ => ((h + 1 : ℕ) : ZMod (2 * h + 1))
  | 9 => Polys.eval (.late h) x w
  | 10 => Bits.picksIn (.late h) (x.getD 0 .none) (x.getD 1 .none) (w.getD 0 0) (w.getD 1 0) (w.getD 2 0) (w.getD 3 0) (w.getD 4 0) (w.getD 5 0)
  | 11 => .table (.late h) (w.getD 0 0) fun i => ((x.getD 0 .none).f i).valMinAbs * unit h
  | 12 => .table (.late h) 2 fun i => if i = 0 then unit h else 2 ^ 128
  | _ => .none
noncomputable def eval (code : ℕ) (x : List Val) (w : List ℕ) : Val := match code with
  | 8 => .residues (((x.getD 0 .none).f 0).val % 2 ^ 126 / 2) []
  | _ => under (x.getD 0 .none).half code x.tail w
end FV.Op.Late
