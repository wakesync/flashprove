-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Cells.lean: a curve for exp in cells (functions/ints/FUNCTION.md, "Cells"). -/
import KL.SpecKit
namespace KL.Ints
open Spec
/-- Each unit of 2^cell has a code and pinned planes. Gates and the fine form read the gap from six planes under a unit; the fine form also the code, the mark and the gates.
The function doesn't read lengths, rule and direct (the mark isn't stored). -/
structure Cells where
  (cell pins : ℕ)
  units : List (ℕ × ℕ)
  lengths : List ℤ
  rule : List (List ℤ)
  gates : List (ℤ × List ℤ)
  coarse : List ℤ
  one : ℤ
  (low high : List ℤ)
  direct : Bool
namespace Cells
variable (c : Cells)
def size : ℕ := c.lengths.length
def unit (x : ℤ) : Option (ℕ × ℕ) := c.units[((x - 1) / 2 ^ c.cell).toNat]?
def code (x : ℤ) : ℕ := (c.unit x).elim 0 (·.1)
def gap (x : ℤ) : ℤ := (c.unit x).elim (x - 1 - 2 ^ c.cell * c.units.length) fun u => (x - 1) % 2 ^ c.cell + 2 ^ c.cell * u.2
def shifted (x : ℤ) (k : ℕ) : ℤ := x >>> k % 2
@[csimp] theorem bit_shifted : @bit = @shifted := by funext x k; rw [bit, shifted, Int.shiftRight_eq_div_pow]; rfl
/-- The code's planes, the mark and the gates. -/
def upper (y : ℕ) (z mark : ℤ) (k : ℕ) : ℤ :=
  if k < c.size then bit y k else if k = c.size then mark else let g := c.gates.getD (k - (c.size + 1)) default; (g.1 + weigh (bit z) 0 g.2) / 2
def stepAt (y : ℕ) : ℤ := weigh (bit y) 0 c.coarse
def factorAt (y : ℕ) (z mark : ℤ) : ℤ := c.one + weigh (bit z) 0 c.low + weigh (c.upper y z mark) 0 c.high
def step (x : ℤ) : ℤ := c.stepAt (c.code x)
def factor (x : ℤ) : ℤ := c.factorAt (c.code x) (c.gap x / 2 ^ (c.cell - 6)) (if x = 0 then 1 else 0)
end Cells
end KL.Ints
