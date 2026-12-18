-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16F.lean: bfloat16 with exact sums, as plain functions on the rationals (functions/exact/FUNCTION.md). -/
import Mathlib
import KL.Bf16Curves
namespace KL.Bf16
open Finset

/-! ## Numbers -/
/-- The number with these 16 bits, in units of 2 ^ -133. -/
def coded (word : ℕ) : ℤ := (-1) ^ (word / 2 ^ 15) * if word / 128 % 256 = 0 then word % 128 else (128 + word % 128) * 2 ^ (word / 128 % 256 - 1)
def largest : ℚ := 255 * 2 ^ 120
/-- The distance of neighbouring numbers near x. -/
def spacing (x : ℚ) : ℚ := 2 ^ max (Int.log 2 |x| - 7) (-133)
/-- The nearest bf16 number. Ties go up, and past the largest it stays there. -/
def nearest (x : ℚ) : ℚ := let y := max (-largest) (min x largest); ⌊y / spacing y + 1 / 2⌋ * spacing y

/-! ## Curves -/
def wire (x : List ℤ) (i : ℤ) : ℤ := if 0 ≤ i then x.getD i.toNat 0 else 1 - x.getD (-1 - i).toNat 0
/-- A one, the bits of the cell, and the gates. -/
def wires (cell : ℤ) : List ℤ := gates.foldl (fun x g => x ++ [(g.map (wire x)).sum / 2]) (1 :: (List.range 8).map fun i => cell / 2 ^ i % 2)
/-- About 2 ^ -x, for x from 0 on. -/
def decay (x : ℚ) : ℚ := if x < 144 then (wireWeights.zipWith (· * ·) (wires ⌊256 * x⌋)).sum / 2 ^ (12 + ⌊x⌋) else 0
/-- The middle of the cell of this width. -/
def centre (width x : ℚ) : ℚ := (⌊x / width⌋ + 1 / 2) * width
/-- Cells of 9 to 12 bits, at least a unit wide. -/
def cellWidth (unit x : ℚ) : ℚ := let n := ⌊x / unit⌋; unit * 16 ^ (((max n (-1 - n)).toNat.size - 9) / 4)
/-- A straight part of the sigmoid, on cells of 2 ^ -8. -/
structure Segment where
  (start : ℤ) (length root slope halvings : ℕ)
deriving DecidableEq
def Piece.has (p : Piece) (quarters : ℕ) : Bool := quarters % p.width = 0 ∧ quarters < p.width * p.repeats
def Piece.first (p : Piece) : ℤ := 64 * p.start + if p.start < 0 then -1 else 1
def Piece.segment (p : Piece) (step : ℕ × ℕ) : Segment := ⟨p.first + 64 * step.1, 64 * p.width, p.root, p.slope * step.2, p.halvings + 6⟩
def segments : List Segment := pieces.flatMap fun p => (steps.filter (p.has ·.1)).map p.segment
def straight (cell : ℤ) : ℚ := (segments.find? fun s => s.start ≤ cell ∧ cell < s.start + s.length).elim 0 fun s => (s.root + (cell - s.start) % 512 : ℤ) * s.slope / 2 ^ s.halvings
/-- About x sigmoid(x). -/
def silu (x : ℚ) : ℚ := let cell := ⌊256 * x⌋
  if -1 ≤ 2 ^ 136 * x ∧ 2 ^ 136 * x < 1 then (⌊2 ^ 144 * x⌋ + if x < 0 then 1 else 0) / 2 ^ 145
  else if cell = -1 ∨ cell = 0 then centre (cellWidth (1 / 2 ^ 144) x) x / 2
  else if cell ≤ 4096 then centre (if -129 ≤ cell ∧ cell ≤ 128 then 1 / 2 ^ 16 else 1 / 2 ^ 8) x * straight cell
  else let y := x - 1 / 256; if y < 2 ^ 132 then centre (cellWidth (1 / 16) y) y else 2 ^ 132
/-- The value of the last step that begins at or under t. -/
def sigmoid (t : ℚ) : ℚ := (sigmoidSteps.reverse.find? fun s => s.1 ≤ 2 ^ 20 * t).elim 0 (coded ·.2 / 2 ^ 133)

/-! ## A layer -/
/-- The sizes of the frame. By layer, alone has the neurons of a layer without experts, or 0. far lists the layers that see all keys, and warm has digits and places of their slope for late queries. pins has the public values, and mix what each layer of the mixed function has. A bound frame serves the far function too; fixes lists what the tables of turns may be, and strict what else is held: groups of heads, routers and the width. -/
structure Frame where
  (layers width heads sources neurons experts turns : ℕ)
  bound : Bool := false
  fixes : List ℕ := []
  (pins alone far warm mix : List ℕ := [])
  strict : Bool × Bool × Bool := (false, false, false)
abbrev Frame.groups (Z : Frame) : Bool := Z.strict.1
abbrev Frame.routers (Z : Frame) : Bool := Z.strict.2.1
abbrev Frame.narrow (Z : Frame) : Bool := Z.strict.2.2
/-- A layer's number adds 1 for state space, 2 for attention, 4 for gated neurons and 8 for several experts. -/
def Frame.kind (Z : Frame) (i : ℕ) : ℕ := Z.mix.getD i 15
abbrev Frame.hasScan (Z : Frame) (i : ℕ) : Bool := (Z.kind i).testBit 0
abbrev Frame.hasHeads (Z : Frame) (i : ℕ) : Bool := (Z.kind i).testBit 1
abbrev Frame.hasGated (Z : Frame) (i : ℕ) : Bool := (Z.kind i).testBit 2
abbrev Frame.hasMany (Z : Frame) (i : ℕ) : Bool := (Z.kind i).testBit 3
/-- The neurons of layer i if it has no experts, and else 0. -/
def Frame.hidden (Z : Frame) (i : ℕ) : ℕ := min (Z.alone.getD i 0) (2 ^ 15)
abbrev Frame.isFar (Z : Frame) (i : ℕ) : Prop := i ∈ Z.far
/-- A layer's weights by key. -/
abbrev Layer := String → List ℕ → ℚ
/-- The root of width / total, rounded down to 14 bits. -/
def inverseRoot (width total : ℚ) : ℚ := let root := ⌊2 ^ 296 * width / total⌋.toNat.sqrt; let step := 2 ^ (root.size - 14); (root / step * step : ℕ) / 2 ^ 148
def line (n : ℕ) (x : ℕ → ℚ) (w : List ℕ → ℚ) (l : List ℕ) : ℚ := ∑ d ∈ range n, x d * w (l ++ [d])
variable (Z : Frame) (w : Layer)
/-- The numbers are the model's own width, and that times epsilon, each in four pieces. -/
def factor (numbers : List ℕ → ℚ) (x : ℕ → ℚ) : ℚ := inverseRoot (∑ i ∈ range 4, numbers [0, i]) (∑ d ∈ range Z.width, x d * x d + ∑ i ∈ range 4, numbers [1, i])
def normed (numbers gain : List ℕ → ℚ) (x : ℕ → ℚ) (d : ℕ) : ℚ := x d * factor Z numbers x * gain [d]
/-- Neighbours a, b become a cos - b sin and a sin + b cos. -/
def turned (turn : List ℕ → ℚ) (t : ℕ) (a : ℕ → ℚ) (c : ℕ) : ℚ := let trig k := turn [t, c / 2, k, 0] + turn [t, c / 2, k, 1]
  if c % 2 = 0 then a c * trig 0 - a (c + 1) * trig 1 else a (c - 1) * trig 1 + a c * trig 0
section
variable (x : ℕ → ℕ → ℚ)
def input (t : ℕ) : ℕ → ℚ := normed Z (w "numbers1") (w "gain1") (x t)
def query (t h c : ℕ) : ℚ := nearest (turned (w "turn_q") t (line Z.width (input Z w x t) (w "q") [h, ·]) c)
def key (t g c : ℕ) : ℚ := nearest (turned (w "turn_k") t (line Z.width (input Z w x t) (w "k") [g, ·]) c)
def value (t g c : ℕ) : ℚ := nearest (line Z.width (input Z w x t) (w "v") [g, c])
/-- What a head takes from its source. -/
def source (h : ℕ) (a : ℕ → ℚ) : ℚ := ∑ g ∈ range Z.sources, w "sources" [h, g] * a g
def score (t h j : ℕ) : ℚ := (∑ c ∈ range 128, query Z w x t h c * source Z w h (key Z w x j · c)) / 8
def reference (t h : ℕ) : ℚ := 8 * ⌈(range (t + 1)).sup' nonempty_range_add_one (score Z w x t h) / 8⌉
def weight (t h j : ℕ) : ℚ := decay (reference Z w x t h - score Z w x t h j)
def mean (t h : ℕ) : ℚ := ⌊2 ^ 38 / ∑ j ∈ range (t + 1), weight Z w x t h j⌋ / 2 ^ 38
def mixed (t h c : ℕ) : ℚ := nearest (mean Z w x t h * ∑ j ∈ range (t + 1), weight Z w x t h j * source Z w h (value Z w x j · c))
def middle (t d : ℕ) : ℚ := nearest (x t d + ∑ h ∈ range Z.heads, line 128 (mixed Z w x t h) (w "o") [d, h])
end
section
variable (x : ℕ → ℚ)
def second : ℕ → ℚ := normed Z (w "numbers2") (w "gain2") x
def logit (e : ℕ) : ℚ := line Z.width (second Z w x) (w "router") [e]
/-- The first expert with the largest logit. -/
def chosen : ℕ := (List.range Z.experts).findIdx fun e => ∀ e' < Z.experts, logit Z w x e' ≤ logit Z w x e
/-- With the switch dense the share is 1. -/
def share : ℚ := sigmoid (logit Z w x (chosen Z w x) + w "dense" [0, 0] * 2 ^ 271)
def neuron (n : ℕ) : ℚ := nearest (silu (line Z.width (second Z w x) (w "gate") [n]) * line Z.width (second Z w x) (w "up") [n])
def routedSum (key : String) (n : ℕ) : ℚ := ∑ d ∈ range Z.width, second Z w x d * share Z w x * w key [chosen Z w x, d, n]
def routed (n : ℕ) : ℚ := nearest (silu (routedSum Z w x "routed_gate" n) * routedSum Z w x "routed_up" n)
def added (d : ℕ) : ℚ := nearest (x d + line Z.neurons (neuron Z w x) (w "down") [d] + ∑ n ∈ range Z.neurons, routed Z w x n * w "routed_down" [chosen Z w x, n, d])
def gatedOnly (n d : ℕ) : ℚ := nearest (x d + line n (neuron Z w x) (w "down") [d])
/-- The second block of layer i. -/
def finished (i : ℕ) : ℕ → ℚ := if Z.hidden i = 0 then added Z w x else gatedOnly Z w x (Z.hidden i)
end
/-- The stream before layer i, by position. -/
def stream (T : ℕ → Layer) (u : ℕ → ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0 => u
  | i + 1 => fun t => finished Z (T i) (middle Z (T i) (stream T u i) t) i
/-- What the probe of layer i reads; after the last layer also the head. -/
def probed (T : ℕ → Layer) (u : ℕ → ℕ → ℚ) (i t : ℕ) : ℕ → ℚ :=
  if i < Z.layers then input Z (T i) (stream Z T u i) t else normed Z (T 0 "last/numbers") (T 0 "last/gain") (stream Z T u i t)
/-- A weight is committed as four limbs, its last index. -/
def numbers (T : ℕ → String → List ℕ → ℤ) (i : ℕ) : Layer := fun key l => (∑ h ∈ range 4, 2 ^ (64 * h) * T i key (l ++ [h]) : ℤ) / 2 ^ 133
end KL.Bf16
