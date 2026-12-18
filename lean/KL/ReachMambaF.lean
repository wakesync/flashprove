-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaF.lean: Mamba in long rooms, with one rule at all positions: decays and weights go eight octaves further down (functions/super/gadgets.py, Lower) and the scan keeps four more bits (steps.py). After SuperMambaF and HybridF. -/
import KL.HybridF
namespace KL.Super
open Finset
open Nemotron (Layer near line)
/-- A power of two whose lowest octave is low. -/
structure Lower where
  (plain : Doubling) (low : ℤ) (means : List ℤ)
namespace Lower
variable (L : Lower)
def short (step : ℕ) : ℤ := (L.plain.steps.getD step 0 + 2 ^ L.plain.read / 2 + 8) / 16
/-- Of the eight octaves under the lowest, counted upward: four have a shorter second factor, and four their means. -/
def factor (o : ℤ) : ℤ := if 4 ≤ o ∧ o < 8 then 2 ^ (o - 4).toNat else 0
def mean (o : ℤ) : ℤ := if 0 ≤ o then L.means.getD o.toNat 0 else 0
def more (a : ℤ) : ℤ := let o := a / 2 ^ 22 - (L.low - 8); factor o * L.short (a / 2 ^ (22 - L.plain.coarse) % 2 ^ L.plain.coarse).toNat + L.mean o
def value (a : ℤ) : ℤ := L.plain.value a + L.more a
end Lower
def fading : Lower := ⟨decaying, -17, [3, 6, 12, 23]⟩
def lighter : Lower := ⟨weighing, -6, [12, 23, 46, 92]⟩
namespace Low
def next (s : Words) (floor : ℤ) (k : Token) : Words :=
  let jump := s.jump floor k; let depth := s.depth - k.decay + 2 ^ 29 * jump
  let carried := if jump = 0 then s.total else s.total / 256; let total := carried + lighter.value (k.height - depth / 16)
  ⟨depth, total, s.bucket + jump, total / 2 ^ 13 - carried / 2 ^ 13, total / 2 ^ 21 - carried / 2 ^ 21⟩
def walk (floor : ℤ) (k : ℕ → Token) : ℕ → Words
  | 0 => next ⟨-2 ^ 29, 0, 0, 0, 0⟩ floor (k 0)
  | t + 1 => next (walk floor k t) floor (k (t + 1))
variable (s : ℕ → Words)
def carried : ℕ → ℤ
  | 0 => 0
  | t + 1 => if (s (t + 1)).bucket = (s t).bucket then (s t).total else (s t).total / 256
def step (cut j : ℕ) : ℤ := (s j).total / 2 ^ cut - carried s j / 2 ^ cut
/-- The weight of key j in row t, in sixteenths. -/
def reads (t j : ℕ) : ℤ := if (s j).bucket = (s t).bucket then step s 13 j else if (s j).bucket + 1 = (s t).bucket then step s 21 j else 0
end Low
namespace Hybrid.Far.Mamba
open Hybrid.Mamba (x bc log choice)
variable [Shape] (finer : Bool) (w : Layer) (r : ℕ → Row)
def token (g h t : ℕ) : Token :=
  ⟨log w r g h t + (Shorter.exponent (choice w r t g 0) + 2 ^ 22 * 44), fading.value (log w r g h t + 16 * w "rate" [g, h]), Shorter.exponent (choice w r t g 1) - 2 ^ 22 * 22⟩
def words (g h : ℕ) : ℕ → Words := Low.walk (w "floor" [g, h]) (token w r g h)
def gain (t g h : ℕ) : ℤ := gaining.value ((words w r g h t).depth / 16 + (token w r g h t).lift)
def scanned (t g h c : ℕ) : ℤ := ∑ j ∈ range (t + 1), Low.reads (words w r g h) t j * ((∑ k ∈ range 128, bc w r t g 1 k * bc w r j g 0 k) * x finer w r j g h c)
def y (t g h c : ℕ) : ℤ := near (scanned finer w r t g h c + 16 * (2 ^ 41 * w "skip" [g, h] / gain w r t g h) * x finer w r t g h c) 34
def gated (t g h c : ℕ) : ℤ := y finer w r t g h c * (zSilu finer).value (w "z_scale" [g, h, c] * onStream (r t) (w "z") [g, h, c])
def out (t g h c : ℕ) : ℤ := Gate.out finer (gain w r t g) (gated finer w r t g) h c
def update (t k : ℕ) : ℤ := ∑ g ∈ range (group.top + 1), ∑ h ∈ range (head.top + 1), line 64 (out finer w r t g h) (w (Super.Mamba.last finer)) [k, g, h]
end Hybrid.Far.Mamba
end KL.Super
