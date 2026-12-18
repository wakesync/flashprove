-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ShortDeal.lean: the draw by bytes, one place of each group of a table's chunk. -/
import KL.Syntax
namespace KL
/-- Byte b of the strings. -/
def byteOf (x : ℕ → ℕ) (b : ℕ) : ℕ := x (b / 32) / 2 ^ (8 * (b % 32)) % 256
/-- Digit b: a byte, or packed six bits, of which three strings give four runs. -/
def digitAt (packed : Bool) (β : ℕ → ℕ) (b : ℕ) : ℕ := let o := 96 * (b / 128) + b % 128
  if packed then if b % 128 < 96 then β o % 64 else β (o - 96) / 64 + 4 * (β (o - 64) / 64) + 16 * (β (o - 32) / 64) else β b
def digitBytes (packed : Bool) (n : ℕ) : ℕ := if packed then 96 * ((n + 127) / 128) else n
def digitTop (packed : Bool) : ℕ := 2 ^ if packed then 6 else 8
/-- A table of J1 x A x J2 places on S sides, in groups of g with j draws each. A side has Q groups' numbers; the table's begin at q0, w for each chunk. -/
structure Lot where
  (S J1 J2 A g j Q q0 w : ℕ) (packed : Bool)
deriving DecidableEq, Repr
namespace Lot
variable (d : Lot)
def groups : ℕ := (d.A + d.g - 1) / d.g
def rows : ℕ := d.S * d.J1 * d.J2 * d.j * d.groups
def places : ℕ := d.S * d.J1 * d.A * d.J2
def byte (s c k i : ℕ) : ℕ := (k * d.Q + (d.q0 + c * d.w + i)) * d.S + s
def drawn (i v : ℕ) : ℕ := d.g * i + v % d.g % min d.g (d.A - d.g * i)
/-- Rows are (side, j1, j2, draw, group), places (side, j1, a, j2). -/
def place (β : ℕ → ℕ) (r : ℕ) : ℕ := let i := r % d.groups; let j2 := r / d.groups / d.j % d.J2; let u := r / d.groups / d.j / d.J2
  (u * d.A + d.drawn i (β (d.byte (u / d.J1) (u % d.J1 * d.J2 + j2) (r / d.groups % d.j) i))) * d.J2 + j2
def column (s c t : ℕ) : ℕ := (s * d.Q + (d.q0 + c * d.w)) * d.g + t
def ok : Bool := d.g ∣ 256 ∧ d.A ≤ d.g * d.w ∧ d.q0 + d.J1 * d.J2 * d.w ≤ d.Q
/-- The tables' numbers follow one another up to Q. -/
def tile (Q : ℕ) : ℕ → List Lot → Bool | q, [] => Q ≤ q | q, d :: ds => d.q0 = q && tile Q (q + d.J1 * d.J2 * d.w) ds
end Lot
end KL
