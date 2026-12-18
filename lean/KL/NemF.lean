-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemF.lean: a layer's weights, the nearest integer, pieces and lines of weights for Nemotron, as plain integer functions. -/
import Mathlib
namespace KL.Nemotron
open Finset

/-- A layer's weights by key. -/
abbrev Layer := String → List ℕ → ℤ
/-- The nearest integer to a / 2^k, ties going up. -/
def near (a : ℤ) (k : ℕ) : ℤ := (a + 2 ^ k / 2) / 2 ^ k

/-- Pieces whose lengths are powers of two; widest is the largest width, and last the number of the last piece. -/
structure Pieces where
  (starts : List ℤ) (widths : List ℕ) (widest last : ℕ)
def Pieces.start (P : Pieces) (i : ℕ) : ℤ := P.starts.getD i 0
def Pieces.width (P : Pieces) (i : ℕ) : ℕ := P.widths.getD i 0
def Pieces.piece (P : Pieces) (a : ℤ) : ℕ := Nat.findGreatest (P.start · ≤ a) P.last

/-! ## The stream -/
structure Cut where
  (drop grain top shift cap width : ℕ)
def afterMixer : Cut := ⟨15, 127, 41, 33, 34, 4096⟩
def afterExperts : Cut := ⟨9, 127, 47, 39, 34, 4096⟩
def latentCut : Cut := ⟨0, 11520, 32, 32, 0, 1024⟩
def Cut.epsilon (C : Cut) : ℤ := if C.drop = 0 then 0 else C.width * 2 ^ 46 / 100000
/-- A row of fixed length, and its step. -/
structure Row where
  x : ℕ → ℤ
  step : ℤ
def Cut.step (C : Cut) (V : ℕ → ℤ) : ℤ := Int.sqrt ((∑ c ∈ range C.width, near (V c) C.drop * near (V c) C.drop + C.epsilon) / C.grain ^ 2) + 1
def Cut.row (C : Cut) (V : ℕ → ℤ) : Row := ⟨fun c => near (near (V c) C.drop * (2 ^ C.top / C.step V)) C.shift, C.step V⟩
/-- Whether the cap acts on a stream, and the step as it is read. -/
def Row.marker (r : Row) : ℤ := if r.step < 2 ^ 34 then 0 else 1
def Row.capped (r : Row) : ℤ := 2 ^ 34 * r.marker + r.step % 2 ^ 34
def firstRow (embedded : ℕ → ℤ) : Row := afterMixer.row fun c => 2 ^ 16 * embedded c
def Cut.add (C : Cut) (old : Row) (update : ℕ → ℤ) : Row := C.row fun c => 2 ^ (C.drop - 8) * (old.capped * old.x c) + update c
/-- A line of weights on a row of n entries. -/
def line (n : ℕ) (x : ℕ → ℤ) (w : List ℕ → ℤ) (l : List ℕ) : ℤ := ∑ d ∈ range n, x d * w (l ++ [d])
/-- The output matrix on a mixer's result, which has three axes. -/
def mixerUpdate (w : Layer) (n₁ n₂ n₃ : ℕ) (o : ℕ → ℕ → ℕ → ℤ) (c : ℕ) : ℤ :=
  w "out_scale" [c] * ∑ i ∈ range n₁, ∑ j ∈ range n₂, ∑ k ∈ range n₃, o i j k * w "out" [c, i, j, k]

/-! ## Attention: g is the key head, h the query in its group. -/
namespace Attention
variable (w : Layer) (x : ℕ → ℕ → ℤ)
def query (t g h c : ℕ) : ℤ := near (w "q_scale" [g, h, c] * line 4096 (x t) (w "q") [g, h, c]) 15
def key (t g c : ℕ) : ℤ := near (line 4096 (x t) (w "k") [g, c]) 15
def value (t g c : ℕ) : ℤ := near (line 4096 (x t) (w "v") [g, c]) 15
def score (t g h j : ℕ) : ℤ := ∑ c ∈ range 128, query w x t g h c * key w x j g c
def reference (t g h : ℕ) : ℤ := (range (t + 1)).sup' nonempty_range_add_one (score w x t g h) / 2 ^ 22 + 1
def eighths : List ℤ := [2966, 3234, 3527, 3846, 4194, 4574, 4988, 5439]
/-- 2^a for a < 0 in octaves of 2^22, in units of 2^-46. -/
def power (a : ℤ) : ℤ := 2 ^ (a / 2 ^ 22 + 23).toNat / 2 * (eighths.getD (a / 2 ^ 19 % 8).toNat 0 * (5654 + a % 2 ^ 19 / 2 ^ 10))
def weight (t g h j : ℕ) : ℤ := power (score w x t g h j - 2 ^ 22 * reference w x t g h)
def out (t g h c : ℕ) : ℤ :=
  near ((2 ^ 72 / ∑ j ∈ range (t + 1), weight w x t g h j) * ∑ j ∈ range (t + 1), weight w x t g h j * value w x j g c) 67
end Attention

/-! ## Experts -/
namespace Experts
def knots : Pieces := ⟨[-35970351104, -1610612736, -1476395008, -1342177280, -1207959552, -1073741824, -1006632960, -939524096, -872415232, -805306368, -738197504, -671088640, -637534208, -603979776, -570425344, -536870912, -503316480, -469762048, -436207616, -402653184, -385875968, -369098752, -352321536, -335544320, -318767104, -301989888, -285212672, -268435456, -251658240, -234881024, -218103808, -201326592, -184549376, -167772160, -150994944, -134217728, -117440512, -100663296, -83886080, -67108864, -50331648, -33554432, -16777216, 0, 16777216, 33554432, 50331648, 67108864, 83886080, 100663296, 117440512, 134217728, 150994944, 167772160, 184549376, 201326592, 218103808, 234881024, 251658240, 268435456, 301989888, 335544320, 369098752, 402653184, 436207616, 469762048, 503316480, 536870912, 671088640, 805306368, 939524096, 1073741824, 1610612736],
  [35, 27, 27, 27, 27, 26, 26, 26, 26, 26, 26, 25, 25, 25, 25, 25, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 29, 35], 35, 72⟩
def slopes : List ℤ := [0, 3, 7, 20, 54, 113, 187, 307, 506, 832, 1366, 1973, 2522, 3221, 4107, 5226, 6633, 8392, 10576, 12532, 14012, 15640, 17426, 19375, 21492, 23779, 26236, 28855, 31627, 34535, 37556, 40658, 43803, 46946, 50034, 53007, 55804, 58359, 60609, 62492, 63955, 64956, 65465, 65465, 64956, 63955, 62492, 60609, 58359, 55804, 53007, 50034, 46946, 43803, 40658, 37556, 34535, 31627, 28855, 24994, 20419, 16520, 13260, 10576, 8392, 6633, 5226, 2886, 1077, 398, 147, 15, 0]
def constants : List ℤ := [6597, 5191, 16474, 42787, 117022, 351469, 578543, 954595, 1572387, 2590298, 4264535, 7147528, 9160766, 11734330, 15021020, 19212049, 24545769, 31316848, 39884996, 50870230, 57283140, 64453823, 72457933, 81376221, 91292390, 102292674, 114464021, 127893649, 142664863, 158856000, 176536669, 195764936, 216582736, 239012254, 263052445, 288675473, 315822564, 344403431, 374293907, 405337637, 437346825, 470106135, 503378301, 536910908, 570443173, 603713994, 636470775, 668476718, 699516944, 729403416, 757979774, 785122005, 810740164, 834775755, 857200650, 878014039, 897238439, 914915564, 931103270, 946189619, 971742445, 992611796, 1009491669, 1023037580, 1033839960, 1042410496, 1049183577, 1055557260, 1066985321, 1071247720, 1072822439, 1073533941, 1073735227]
def sigmoid (a : ℤ) : ℤ := slopes.getD (knots.piece a) 0 * ((a - knots.start (knots.piece a)) / 2 ^ 15) + constants.getD (knots.piece a) 0
/-- max(a, 0)^2 on the tangent at the nearest multiple of 2^low, read at 2^fine points. -/
def rectify (low fine : ℕ) (a : ℤ) : ℤ :=
  let b := a + (2 ^ (low - 1) + 2 ^ (low - fine - 1))
  max (b / 2 ^ low) 0 * (2 ^ (fine - 1) * (max (b / 2 ^ low) 0 - 1) + b % 2 ^ low / 2 ^ (low - fine))
/-- The nearest integer to a / 2^28, held under 2^22. -/
def clamp (a : ℤ) : ℤ := (a + 2 ^ 27) % 2 ^ 49 / 2 ^ 28 + 2 ^ 21 * max (-2) (min ((a + 2 ^ 27) / 2 ^ 49) 1)
variable (w : Layer) (x : ℕ → ℤ)
def latent : Row := latentCut.row fun l => line 4096 x (w "latent") [l]
def score (e : ℕ) : ℤ := sigmoid (w "router_scale" [e] * line 4096 x (w "router") [e] + 2 ^ 17 * w "router_bias" [e])
def rank (e : ℕ) : ℤ := 512 * (score w x e + 2 ^ 8 * w "bonus" [e]) - e
/-- Those that fewer than 22 others outrank. -/
def chosen : Finset ℕ := (range 512).filter fun e => ((range 512).filter fun e' => rank w x e < rank w x e').card < 22
def share (e : ℕ) : ℤ := near (score w x e * (2 ^ 22 * ((latent w x).step * (latent w x).step) / ∑ e' ∈ chosen w x, score w x e')) 36
def neuron (e n : ℕ) : ℤ := rectify 18 5 (line 1024 (latent w x).x (w "up") [e, n])
def gathered (l : ℕ) : ℤ := clamp (∑ e ∈ chosen w x, share w x e * line 2688 (neuron w x e) (w "down") [e, l])
def shared (s : ℕ) : ℤ := rectify 20 4 (line 4096 x (w "shared_up") [s])
def update (c : ℕ) : ℤ :=
  w "routed_out_scale" [c] * line 1024 (gathered w x) (w "routed_out") [c] + w "shared_down_scale" [c] * line 5376 (shared w x) (w "shared_down") [c]
end Experts

/-! ## The 48 layers: a mixer, then experts unless the next layer attends. -/
def attending : List ℕ := [4, 9, 14, 20, 26, 32, 38, 43]
end KL.Nemotron
