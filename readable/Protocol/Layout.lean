-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Where the committed tensors lie in the rows of their stacks (spec/PROTOCOL.md, section 4; spec/MACHINE.md, section 5). -/
import Protocol.Shape
import Protocol.Link
namespace Readable
open List Model

/-- Adds a x b x the tensor of that number, whose entries a and b number one after the other. -/
def Kept.take (k : Kept) (shapes : List Shape) (number : ℕ) (a b : Arr) (onLimb : Option Arr) : O Unit := do
  let t := k.tensors[number]!; let columns := volume shapes[number]!.columns; let lines := a.shape[1]!
  require (lines * b.size = t.rows * columns ∧ (lines = t.rows ∨ t.pitch = columns)) "entries"
  require (onLimb.isNone ∨ (← get).stack[k.stack]!.limbs = 4) "limbs"
  k.claim number a b onLimb
/-- Under these weights the limbs of a bf16 number add up to it, in units of 2 ^ -unit. -/
def limbWorth (unit : ℕ) : List ℤ := (range 4).map fun l => fraction (2 ^ (64 * l + unit)) (2 ^ 133)
section
variable [M : Outline]

/-- Oracles with rows of this length, in places of width words. In the stack they follow one another by name. -/
def layOracles (stack length width : ℕ) (oracles : List (String × List Shape)) (least := 0) (step := 1) : List Kept :=
  let held (x : Shape) := (volume x.rows / M.cards, volume x.columns, ceilDiv x.bits 8)
  let laid : List (String × Kept) := oracles.map fun (name, shapes) =>
    (name, layTensors stack 0 M.cards (length / M.cards) width (shapes.map held) least (step := step))
  laid.map fun (name, k) => { k with first := M.cards * ((laid.filter (·.1 < name)).map (·.2.rows)).sum }
/-- Rows have 2 ^ 20 random coefficients. -/
def frameOf (n length : ℕ) (oracles : List Kept) : Frame :=
  ⟨M.cards, n, 2 ^ 20, length, (oracles.sortBy (·.first ≤ ·.first)).map (·.rows), 1⟩
def guardWidth : ℕ := (volume channels).gcd 512
def guardLayout : Kept := (layOracles 1 (2 ^ 23) guardWidth [("safeguard", guardOracle)] (volume channels) (2 ^ 13)).head!
/-- The same rows as they are committed: those of steps and those of words, both at the greater length. -/
def guardRows : List Shape × Kept :=
  let (steps, length) := guardLayout.parts[0]!; let (words, columns) := guardLayout.parts[1]!; let length := max length columns
  let part (name : String) (rows bits : ℕ) : Shape :=
    ⟨name, [card, axis (name ++ "_row") rows], [axis "guard_place" (length / guardWidth), axis "guard_word" guardWidth], bits⟩
  ([part "step" steps 8, part "word" words 16],
    ⟨0, 0, guardLayout.rows, [(steps, length), (words, length)], [⟨0, 0, steps, length⟩, ⟨1, 0, words, length⟩], none⟩)
def guardFrame : Frame := frameOf (2 ^ 28) (2 ^ 23) [guardLayout]
end
def modelLayout [M : Model] : List Kept := layOracles 0 M.rowLength 512 modelOracles
def modelFrame [M : Model] : Frame := frameOf M.symbols M.rowLength modelLayout
end Readable
