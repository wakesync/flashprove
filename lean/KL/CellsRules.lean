-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CellsRules.lean: the rules of a curve in cells (functions/ints/rules.py, cell_rules), and the check of its numbers. -/
import KL.Cells
import KL.IntsRules
namespace KL.Ints.Cells
open Spec
variable (c : Cells) (G : ℕ) (t : Cell)
/-- The gap has G planes. -/
def width : ℕ := G + (c.size + 1 + c.gates.length)
def row (a : ℕ) : List ℤ := c.rule.getD a []
def argument : Ex := t.number 0 G + 1 + pow2 c.cell * (.num c.units.length - t.plane (G + c.size) - t.form G c.lengths)
def stepOf : Ex := t.form G c.coarse
def factorOf : Ex := .num c.one + t.form (c.cell - 6) c.low + t.form G c.high
def rules : List Ex :=
  let mark := t.plane (G + c.size)
  (Ex.upTo c.size (fun a => t.form G (c.row a) * t.plane (G + a)) + .upTo c.pins fun j => t.form G (c.row (c.size + j)) * t.plane (c.cell + j)) ::
  (Ex.upTo c.size fun k => t.plane (G + k)) * t.number (c.cell + c.pins) (G - (c.cell + c.pins)) :: mark * c.argument G t ::
  mark * (pow2 c.cell - 1 - t.number 0 c.cell + .upTo c.size fun k => if (c.code 0).testBit k then 1 - t.plane (G + k) else t.plane (G + k)) ::
  (List.range c.gates.length).map fun j => let g := c.gates.getD j default; let f := .num g.1 + t.form (c.cell - 6) g.2 - 2 * t.plane (G + (c.size + 1 + j)); f * (f - 1)
def test (y k : ℕ) : ℤ := if y.testBit k then 1 else 0
def base (y : ℕ) : ℤ := weigh (test y) 0 ((List.range c.size).map fun a => weigh (test y) 0 (c.row a))
def slopes (y : ℕ) : List ℤ := (List.range c.pins).map fun j => weigh (test y) 0 (c.row (c.size + j))
def index (y : ℕ) : ℤ := c.units.length - weigh (test y) 0 c.lengths
def lo (l : List ℤ) : ℤ := (l.map (min 0)).sum
def hi (l : List ℤ) : ℤ := (l.map (max 0)).sum
/-- The rule is 0 only on the code 0 and on units. -/
def tried : Bool := (List.range (2 ^ c.size)).all fun y => let a := c.base y; let s := c.slopes y; let i := c.index y
  (List.range (2 ^ c.pins)).all fun P => let q := a + weigh (test P) 0 s; |q| ≤ 2 ^ 60 ∧ (q = 0 → y = 0 ∨ 0 ≤ i + P ∧ c.units[(i + P).toNat]? = some (y, P))
def ok : Bool := (6 ≤ c.cell ∧ c.cell + c.pins < G ∧ G ≤ 41 ∧ c.size ≤ 20 ∧ 0 < c.units.length ∧ c.units.length ≤ 2 ^ 10 ∧ -2 ^ 19 ≤ lo c.lengths ∧ hi c.lengths ≤ 2 ^ 19 ∧
    c.coarse.length ≤ c.size ∧ c.low.length ≤ 6 + c.pins ∧ c.high.length ≤ c.size + 1 + c.gates.length ∧ -2 ^ 16 ≤ lo c.coarse ∧ hi c.coarse ≤ 2 ^ 16 ∧ -2 ^ 16 ≤ c.one + lo c.low + lo c.high ∧ c.one + hi c.low + hi c.high ≤ 2 ^ 16) ∧
  (∀ a < c.size + c.pins, (c.row a).length ≤ c.size) ∧ (∀ j < c.gates.length, let g := c.gates.getD j default; g.2.length ≤ 6 + c.pins ∧ 0 ≤ g.1 + lo g.2 ∧ g.1 + hi g.2 ≤ 3) ∧
  (∀ i < c.units.length, ∀ u ∈ c.units[i]?, u.1 < 2 ^ c.size ∧ u.2 < 2 ^ c.pins ∧ c.index u.1 + u.2 = i ∧ c.base u.1 + weigh (test u.2) 0 (c.slopes u.1) = 0) ∧ c.tried
def weights : List ℤ := c.units.flatMap fun u => (List.range 64).map fun j : ℕ => c.stepAt u.1 * c.factorAt u.1 (j + 64 * u.2) 0
def most : ℤ := c.weights.foldl max (c.step 0 * c.factor 0)
end KL.Ints.Cells
