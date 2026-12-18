-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Ints.lean: the devices of the integer functions (functions/ints/FUNCTION.md), on all integers. -/
import KL.SpecKit
import KL.SpecReach
namespace KL.Ints
open Finset Function Spec

def round (x : ℤ) (k : ℕ) : ℤ := (x + 2 ^ (k - 1)) / 2 ^ k
/-- y above its low bits is held to 0 .. 2^top - 1. -/
def clamp (y : ℤ) (low top : ℕ) : ℤ := y % 2 ^ low + 2 ^ low * max 0 (min (y / 2 ^ low) (2 ^ top - 1))
/-- The first index up to n with the largest value. -/
def first (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if f (first f n) < f (n + 1) then n + 1 else first f n
def largest (f : ℕ → ℤ) (n : ℕ) : ℤ := f (first f n)

/-- For each feature a constant and the coefficients of the bits of n, which is the input plus half its range. -/
abbrev Code := List (ℤ × List ℤ)
def Code.feature (code : Code) (n : ℤ) (j : ℕ) : ℤ := (code.getD j default).1 + weigh (bit n) 0 (code.getD j default).2

inductive Plane | low (i : ℕ) | above | below | gate (i : ℕ)
abbrev Form := ℤ × List (Plane × ℤ)
def Form.val (f : Form) (p : Plane → ℤ) : ℤ := f.1 + (f.2.map fun q => q.2 * p q.1).sum
structure Curve where
  low : ℕ
  offset : ℤ
  gates : List Form
def Curve.plane (c : Curve) (x : ℤ) (gate : ℕ → ℤ) : Plane → ℤ
  | .low i => bit x i
  | .above => if 0 < x / 2 ^ c.low then 1 else 0
  | .below => if x / 2 ^ c.low < 0 then 1 else 0
  | .gate i => gate i
/-- The first n gates: each is half its form on earlier planes. -/
def Curve.gate (c : Curve) (x : ℤ) : ℕ → ℕ → ℤ
  | 0 => fun _ => 0
  | n + 1 => update (c.gate x n) n ((c.gates.getD n default).val (c.plane x (c.gate x n)) / 2)
def Curve.value (c : Curve) (f : Form) (x : ℤ) : ℤ := f.val (c.plane (x + c.offset) (c.gate (x + c.offset) c.gates.length))

/-- A stage has its bits and the log of its step. It takes as many steps as it can. -/
def taken (bits step : ℕ) (z : ℤ) : ℤ := min (z / 2 ^ step) (2 ^ bits - 1)
def left : List (ℕ × ℕ) → ℤ → ℤ
  | [], z => z
  | (bits, step) :: more, z => left more (z - 2 ^ step * taken bits step z)
def stepBit : List (ℕ × ℕ) → ℤ → ℕ → ℤ
  | [], _, _ => 0
  | (bits, step) :: more, z, k => if k < bits then bit (taken bits step z) k else stepBit more (z - 2 ^ step * taken bits step z) (k - bits)
def sizePlane (stages : List (ℕ × ℕ)) (z : ℤ) (k : ℕ) : ℤ := if k < 27 then bit (left stages z) k else if k = 27 then 0 else stepBit stages z (k - 28)
/-- 27 bits of what is left, the sign, and the stages' bits. A negative x has those of -1 - x, turned over. -/
def stepPlane (stages : List (ℕ × ℕ)) (x : ℤ) (k : ℕ) : ℤ := if x < 0 then 1 - sizePlane stages (-1 - x) k else sizePlane stages x k

def exp : Curve := ⟨22, -1, [
  (1, [(.below, -1), (.above, 1), (.low 21, 1)]),
  (1, [(.below, -1), (.gate 0, 1), (.low 20, 1)]),
  (0, [(.gate 0, 1), (.above, 1), (.low 20, 1)]),
  (1, [(.below, -1), (.gate 1, 1), (.low 19, 1)]),
  (0, [(.gate 1, 1), (.gate 0, 1), (.low 19, 1)]),
  (0, [(.gate 0, 1), (.gate 2, 1), (.low 19, 1)]),
  (0, [(.gate 2, 1), (.above, 1), (.low 19, 1)]),
  (0, [(.low 17, 1), (.low 18, 1)]),
  (0, [(.low 16, 1), (.low 18, 1)]),
  (0, [(.low 15, 1), (.low 18, 1)]),
  (0, [(.low 16, 1), (.low 17, 1), (.low 18, 1), (.gate 7, -1)]),
  (0, [(.low 15, 1), (.low 17, 1), (.gate 8, 1), (.gate 9, -1)]),
  (0, [(.low 14, 1), (.low 16, 2), (.low 18, 1), (.gate 8, -1), (.gate 10, -1)]),
  (0, [(.low 15, 1), (.low 16, 1), (.low 18, 2), (.gate 7, -1), (.gate 8, -1)]),
  (0, [(.low 13, 1), (.low 15, 2), (.low 18, 1), (.gate 9, -2)]),
  (0, [(.low 14, 1), (.low 16, 2), (.low 17, 1), (.low 18, 2), (.gate 7, -2), (.gate 8, -1), (.gate 10, -1), (.gate 12, -2)]),
  (0, [(.low 13, 1), (.low 15, 1), (.low 16, 2), (.low 17, 1), (.gate 7, -1), (.gate 8, 1), (.gate 10, -2), (.gate 14, -1)]),
  (0, [(.low 14, 1), (.low 16, 1), (.low 17, 1), (.low 18, 1), (.gate 7, -1), (.gate 8, -1)]),
  (0, [(.low 12, 1), (.low 18, 1)])]⟩
def coarse : Form := (16384, [(.above, -1), (.gate 0, -192), (.gate 1, -3072), (.gate 2, -12), (.gate 3, -12288), (.gate 4, -768), (.gate 5, -48), (.gate 6, -3)])
def fine : Form := (500, [(.low 11, -1), (.low 12, -4), (.low 13, -9), (.low 14, -20), (.low 15, -45), (.low 16, -91), (.low 17, -145), (.low 18, -259), (.gate 7, 81), (.gate 8, 24), (.gate 9, 26), (.gate 10, 29), (.gate 11, 11), (.gate 12, 11), (.gate 13, 5), (.gate 14, 5), (.gate 15, 3), (.gate 16, 2), (.gate 17, 3), (.gate 18, 2), (.below, 379)])
def sigmoid : Curve := ⟨32, 2147483648, [
  (0, [(.low 31, 1), (.above, 1), (.below, 1)]),
  (0, [(.low 30, 1), (.above, 1), (.below, 1)]),
  (0, [(.low 29, 1), (.low 30, 1), (.low 31, 1), (.above, 2), (.below, 2), (.gate 0, -1), (.gate 1, -1)]),
  (0, [(.low 28, 1), (.low 31, 1), (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -2), (.gate 2, 1)]),
  (0, [(.low 27, 1), (.low 31, 1), (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -2), (.gate 2, 1)]),
  (0, [(.low 26, 1), (.low 29, 2), (.low 30, 2), (.low 31, 1), (.above, 3), (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3)]),
  (0, [(.low 28, 1), (.low 30, 1), (.low 31, 1), (.gate 0, 1), (.gate 1, -2), (.gate 2, 1), (.gate 4, -1)]),
  (0, [(.low 25, 1), (.low 26, 2), (.low 29, 2), (.low 30, 2), (.low 31, 1), (.above, 3), (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3), (.gate 5, -2)]),
  (0, [(.low 26, 1), (.low 30, 1), (.low 31, 1), (.below, 2), (.gate 0, -1), (.gate 2, -1), (.gate 3, 1)]),
  (0, [(.low 27, 1), (.low 28, 2), (.low 31, 2), (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -3), (.gate 2, 2), (.gate 4, -3), (.gate 6, -1)]),
  (0, [(.low 24, 1), (.low 29, 2), (.low 30, 2), (.low 31, 1), (.above, 3), (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3)]),
  (0, [(.low 26, 1), (.low 28, 3), (.low 29, 2), (.low 30, 3), (.low 31, 3), (.above, 3), (.below, 3), (.gate 1, -5), (.gate 2, -1), (.gate 4, -2), (.gate 5, -2), (.gate 6, -3), (.gate 9, -1)]),
  (0, [(.low 25, 1), (.low 26, 2), (.low 29, 2), (.low 30, 3), (.low 31, 3), (.above, 4), (.below, 6), (.gate 0, -3), (.gate 1, -4), (.gate 2, -3), (.gate 3, -1), (.gate 5, -2), (.gate 7, -2)]),
  (0, [(.low 27, 1), (.low 28, 1), (.low 30, 1), (.low 31, 2), (.gate 0, -1), (.gate 1, -4), (.gate 2, 3), (.gate 4, -3), (.gate 6, -1), (.gate 9, -1)]),
  (0, [(.low 23, 1), (.low 27, 2), (.low 31, 1), (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -2), (.gate 2, 1), (.gate 4, -2)]),
  (0, [(.low 30, 1), (.low 31, 3), (.above, 2), (.below, 3), (.gate 0, -3), (.gate 1, -3), (.gate 2, 1), (.gate 3, -1), (.gate 4, -1), (.gate 9, 1), (.gate 12, -1)]),
  (0, [(.low 29, 2), (.low 30, 2), (.low 31, 2), (.above, 4), (.below, 4), (.gate 0, -3), (.gate 1, -3), (.gate 2, -2), (.gate 3, -1), (.gate 6, 1), (.gate 10, -1)]),
  (0, [(.low 26, 3), (.low 29, 2), (.low 30, 4), (.low 31, 3), (.above, 5), (.below, 6), (.gate 0, -3), (.gate 1, -5), (.gate 2, -3), (.gate 4, -1), (.gate 5, -2), (.gate 6, -1), (.gate 7, -1), (.gate 8, -1)]),
  (0, [(.low 24, 1), (.low 31, 1), (.gate 0, -2), (.gate 6, 1)]),
  (0, [(.low 22, 1), (.low 28, 2), (.low 31, 1), (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -2), (.gate 2, 1), (.gate 3, -2)]),
  (0, [(.low 27, 1), (.low 29, 2), (.low 30, 3), (.low 31, 3), (.above, 5), (.below, 6), (.gate 0, -3), (.gate 1, -3), (.gate 2, -3), (.gate 8, -1), (.gate 10, -1), (.gate 16, -1)]),
  (0, [(.low 23, 1), (.low 27, 2), (.low 30, 1), (.low 31, 3), (.above, 4), (.below, 2), (.gate 0, -3), (.gate 1, -4), (.gate 2, 1), (.gate 3, -1), (.gate 4, -2), (.gate 14, -2)]),
  (0, [(.low 29, 1), (.low 30, 1), (.low 31, 1), (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -1), (.gate 3, 1), (.gate 4, -1), (.gate 9, 1), (.gate 15, -1)]),
  (0, [(.low 28, 2), (.low 29, 1), (.low 30, 1), (.low 31, 2), (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -1), (.gate 2, 1), (.gate 4, -2), (.gate 6, -1), (.gate 15, -1), (.gate 18, 1), (.gate 22, -1)]),
  (0, [(.low 25, 1), (.low 26, 4), (.low 29, 4), (.low 30, 6), (.low 31, 4), (.above, 6), (.below, 7), (.gate 0, -1), (.gate 1, -6), (.gate 2, -6), (.gate 3, 1), (.gate 4, -1), (.gate 5, -4), (.gate 6, -1), (.gate 7, -3), (.gate 8, -1), (.gate 17, -1)]),
  (0, [(.low 24, 1), (.low 29, 3), (.low 30, 2), (.low 31, 1), (.above, 3), (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3), (.gate 5, 1), (.gate 10, -2)]),
  (0, [(.low 27, 2), (.low 30, 2), (.low 31, 4), (.above, 4), (.below, 5), (.gate 0, -3), (.gate 1, -6), (.gate 2, 2), (.gate 3, -1), (.gate 4, -3), (.gate 6, -1), (.gate 9, 1), (.gate 12, -1), (.gate 14, -1), (.gate 15, -1)]),
  (0, [(.low 22, 1), (.low 28, 2), (.low 30, 1), (.low 31, 1), (.gate 0, -1), (.gate 2, 1), (.gate 3, -1), (.gate 19, -2)]),
  (0, [(.below, -1), (.gate 2, 1), (.gate 12, 1), (.gate 17, 1)]),
  (0, [(.low 26, 1), (.above, -1), (.below, -1), (.gate 0, -1), (.gate 2, 1), (.gate 24, 1)]),
  (0, [(.above, -2), (.below, -2), (.gate 0, 2), (.gate 1, 1), (.gate 2, 1), (.gate 4, 1), (.gate 17, 1), (.gate 22, 1), (.gate 28, -1)]),
  (0, [(.low 27, 3), (.low 30, 2), (.low 31, 4), (.above, 4), (.below, 5), (.gate 0, -3), (.gate 1, -6), (.gate 2, 2), (.gate 3, -1), (.gate 4, -3), (.gate 6, -1), (.gate 9, 2), (.gate 12, -1), (.gate 14, -1), (.gate 15, -1), (.gate 26, -2)]),
  (0, [(.low 28, 1), (.above, -1), (.gate 1, 1), (.gate 5, 1), (.gate 21, 1)]),
  (0, [(.low 31, 1), (.above, 1), (.gate 0, -1), (.gate 17, 1), (.gate 25, 1)]),
  (0, [(.low 28, 1), (.low 30, 1), (.above, -1), (.gate 5, 1), (.gate 21, 1), (.gate 26, 1), (.gate 32, -2)]),
  (0, [(.low 25, 1), (.low 26, 2), (.low 29, 2), (.low 30, 2), (.low 31, 1), (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -1), (.gate 2, -1), (.gate 4, 1), (.gate 5, -2), (.gate 7, -2), (.gate 17, 1), (.gate 24, 1), (.gate 28, -1), (.gate 29, -1), (.gate 30, -1)]),
  (0, [(.low 31, 1), (.above, 2), (.below, 1), (.gate 0, -1), (.gate 17, 1), (.gate 33, -1)]),
  (0, [(.low 27, 1), (.above, 1), (.below, 1), (.gate 1, -1), (.gate 13, 1), (.gate 27, 1)]),
  (0, [(.low 27, 1), (.low 31, 1), (.gate 0, -1), (.gate 1, 1), (.gate 19, 1), (.gate 27, 1), (.gate 37, -1)]),
  (0, [(.low 27, 2), (.low 30, 2), (.low 31, 4), (.above, 3), (.below, 4), (.gate 0, -2), (.gate 1, -5), (.gate 2, 3), (.gate 3, -1), (.gate 4, -2), (.gate 6, -1), (.gate 9, 1), (.gate 12, -1), (.gate 14, -1), (.gate 15, -1), (.gate 17, 2), (.gate 26, -2), (.gate 28, -1), (.gate 30, -1), (.gate 36, -1)]),
  (0, [(.low 24, 1), (.low 26, 3), (.low 29, 2), (.low 30, 4), (.low 31, 3), (.above, 5), (.below, 5), (.gate 0, -2), (.gate 1, -5), (.gate 2, -3), (.gate 4, -1), (.gate 5, -2), (.gate 6, -1), (.gate 7, -1), (.gate 17, -2)]),
  (0, [(.low 24, 1), (.low 30, 1), (.above, -1), (.below, -1), (.gate 0, 1), (.gate 1, -1), (.gate 2, 1), (.gate 8, 1), (.gate 24, 1), (.gate 29, -1), (.gate 40, -1)]),
  (0, [(.low 27, 2), (.low 29, 1), (.low 30, 2), (.low 31, 4), (.above, 5), (.below, 5), (.gate 0, -3), (.gate 1, -6), (.gate 2, 2), (.gate 3, -1), (.gate 4, -3), (.gate 6, -1), (.gate 9, 1), (.gate 12, -1), (.gate 13, 1), (.gate 14, -1), (.gate 15, -1), (.gate 26, -2)]),
  (0, [(.low 29, 1), (.low 31, 1), (.above, 2), (.below, -1), (.gate 1, 1), (.gate 4, 1), (.gate 13, 1), (.gate 17, 1), (.gate 22, 1), (.gate 30, -1), (.gate 33, -1), (.gate 36, -1), (.gate 42, -1)]),
  (0, [(.low 25, 1), (.low 26, 2), (.low 29, 2), (.low 30, 3), (.low 31, 1), (.above, 2), (.below, 2), (.gate 0, -2), (.gate 1, -3), (.gate 2, -2), (.gate 5, -2), (.gate 7, -2), (.gate 22, 1), (.gate 24, 1), (.gate 29, -1), (.gate 35, -1)]),
  (0, [(.low 26, 1), (.low 29, 1), (.low 31, 2), (.above, 2), (.gate 0, -1), (.gate 1, 1), (.gate 13, 1), (.gate 17, 1), (.gate 19, 1), (.gate 33, -1), (.gate 36, -1), (.gate 38, -1), (.gate 42, -1), (.gate 43, -1)]),
  (0, [(.low 24, 1), (.below, -1), (.gate 2, 1), (.gate 8, 1), (.gate 13, 1), (.gate 24, 1), (.gate 29, -1), (.gate 32, 1), (.gate 40, -1), (.gate 41, -1)]),
  (0, [(.low 27, 1), (.low 28, 1), (.low 29, 2), (.low 30, 3), (.low 31, 3), (.above, 4), (.below, 6), (.gate 0, -3), (.gate 1, -2), (.gate 2, -3), (.gate 5, 1), (.gate 8, -1), (.gate 10, -1), (.gate 13, 1), (.gate 16, -1), (.gate 20, -2), (.gate 21, 1), (.gate 26, 1), (.gate 32, -1), (.gate 34, -1), (.gate 46, -1)])]⟩
def share : Form := (1, [(.low 20, 1), (.low 21, 2), (.low 25, 1), (.low 26, -62), (.low 27, -20), (.low 28, -33), (.low 29, -130), (.low 30, -116), (.low 31, 979), (.above, 1080), (.below, -1022), (.gate 0, -1097), (.gate 1, 747), (.gate 2, 311), (.gate 3, 333), (.gate 4, 301), (.gate 5, 125), (.gate 6, 120), (.gate 7, 56), (.gate 8, 47), (.gate 9, 44), (.gate 10, 8), (.gate 11, -23), (.gate 12, 17), (.gate 13, 25), (.gate 14, 17), (.gate 15, 7), (.gate 16, -15), (.gate 17, 6), (.gate 18, 6), (.gate 19, 7), (.gate 20, 6), (.gate 21, 6), (.gate 22, 14), (.gate 23, 3), (.gate 24, -6), (.gate 25, 1), (.gate 26, 6), (.gate 27, 1), (.gate 28, -2), (.gate 29, 1), (.gate 30, 3), (.gate 31, 2), (.gate 32, -4), (.gate 33, 2), (.gate 34, -2), (.gate 35, -1), (.gate 36, 2), (.gate 37, 2), (.gate 38, 1), (.gate 41, 1), (.gate 42, -1), (.gate 43, -1), (.gate 44, 1), (.gate 47, -1)])
def codeFine : Code := [(-96, [-1, -2, 1, 2, 4, 3, 6, 12, 24, 48, 96]), (-128, [1, 2, 0, 0, 0, 4, 8, 16, 32, 64, 128])]
def codeFinest : Code := [(-96, [1, -1, 1, 2, 1, 1, 6, 12, 24, 48, 96]), (-96, [-2, 3, -1, -2, 3, 7, 6, 12, 24, 48, 96]), (-112, [1, -1, 1, 2, 1, 2, 7, 14, 28, 56, 112])]
def stages : List (ℕ × ℕ) := [(3, 15), (1, 16), (1, 16), (1, 16), (1, 17), (1, 17), (1, 18), (1, 18), (1, 18), (1, 18), (1, 19), (1, 19)]
/-- The cells of the stages, and the planes at either end of one, on either side of 0. -/
def cellWidth (n : ℕ) : ℕ := [15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 18, 18, 18, 18, 19, 19].getD n 0
def cellStart (n : ℕ) : ℤ := ∑ j ∈ range n, 2 ^ cellWidth j
def cellEnd (side n top k : ℕ) : ℤ := let p := if k < 27 then if top = 1 ∧ n < 18 ∧ k < cellWidth n then 1 else 0 else if k = 27 then 0 else stepBit stages (cellStart n) (k - 28); if side = 0 then p else 1 - p

/-- A layer's weights and words by key. A single number is the sum of eight words. -/
abbrev Layer := String → List ℕ → ℤ
def word (w : Layer) (key : String) : ℤ := ∑ k ∈ range 8, w key [k]

/-- A norm's numbers, and the widths of its excess (less the sign), root, m and carry's overflow. -/
structure Norm where
  name : String
  target : ℤ
  (width shift top excess root m spill : ℕ)
  floored : Bool := false
  floorBits : ℕ := 45
def Norm.length (N : Norm) (w : Layer) (V : ℕ → ℤ) : ℤ :=
  max (Int.sqrt (∑ c ∈ range N.width, V c * V c + word w ("words/" ++ N.name ++ "_eps")) + 1) (if N.floored then word w ("words/" ++ N.name ++ "_floor") else 0)
def Norm.code (N : Norm) (w : Layer) (V : ℕ → ℤ) (c : ℕ) : ℤ := clamp (N.target / N.length w V * V c / 2 ^ N.shift + 2 ^ 13 + 4) (14 - N.top) N.top
/-- The output in sixteenths. -/
def sixteenths (code : ℤ) : ℤ := 2 * code - 2 ^ 14 - 7
/-- A row of the stream, and how many bits are set in what the cap took off its carry. -/
structure Row where
  code : ℕ → ℤ
  (carry capped : ℤ)
def Norm.row (N : Norm) (w : Layer) (V : ℕ → ℤ) : Row :=
  let carry := round (word w "words/gain" * N.length w V) 32
  ⟨N.code w V, min carry (2 ^ 24 - 1), ∑ k ∈ range N.spill, bit (carry - min carry (2 ^ 24 - 1)) k⟩

def power (gap : ℤ) : ℤ := exp.value coarse gap * exp.value fine gap
/-- A head's output at row t, from the scores and values of the rows up to t. -/
def attend [Reach] (scale : ℤ) (score value : ℕ → ℤ) (t : ℕ) : ℤ :=
  let P r := power (largest score t - score r)
  let total := ∑ r ∈ range (t + 1), P r
  round ((2 * scale + total) / (2 * total) * ∑ r ∈ range (t + 1), P r * value r) (40 + Reach.more)
/-- A neuron of the group g, from its two sums. -/
def neuron (w : Layer) (half : String) (g : ℕ) (gate up : ℤ) : ℤ :=
  let x := 96 * gate / (1 + w ("words/" ++ half ++ "times") [g])
  let form f := w ("words/" ++ half ++ "silu") [g, f, 0] + ∑ k ∈ range 42, w ("words/" ++ half ++ "silu") [g, f, k + 1] * stepPlane stages x k
  round ((form 0 * form 1 + form 2) * up) 22
end KL.Ints
