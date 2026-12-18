-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanF.lean: the state-space mixer in bf16, as a plain function (functions/hybrid: scan_format.py, scan_model.py). -/
import KL.MixCurves
namespace KL.Bf16.Mix
open Finset

/-! ## Curves. Logarithms count octaves in units of 2 ^ -20. -/
/-- A step of Horner's rule reads the top bits of the argument and drops cut bits. Its field is raised and so wide. -/
structure Turn where
  (read cut : ℕ) (raised : ℤ) (width : ℕ) (coefs : List ℤ)
structure Curve where
  (places : ℕ) (first : List ℤ) (turns : List Turn)
def Turn.next (s : Turn) (places p : ℕ) (r q : ℤ) : ℤ := (q * (r / 2 ^ (places - s.read)) + s.coefs.getD p 0 * 2 ^ s.read + 2 ^ (s.cut - 1)) / 2 ^ s.cut
/-- In piece p, at r / 2 ^ places. -/
def Curve.run (c : Curve) (p : ℕ) (r : ℤ) : ℤ := c.turns.foldl (fun q s => s.next c.places p r q) (c.first.getD p 0)
/-- At the part of a under an octave. -/
def Curve.at (c : Curve) (a : ℤ) : ℤ := c.run (a % 2 ^ 20 / 2 ^ c.places).toNat (a % 2 ^ c.places)
namespace Scan
def stepping : Curve := ⟨22, [0, 0, 0, -30, -180, -168, -667, -2614, -866, -1611, -2792, -4246, -5087, -3928, -756, 2274, 3550, 3394, 2701, 1994, 1437, 1036, 5215, 2979, 1829, 1196, 5575, 3046, 1843, 1198, 0], [⟨14, 14, 61096, 30, [0, 0, 0, 25, 63, -117, -471, -1902, -2607, -5116, -9847, -18224, -31260, -47081, -59128, -61096, -53856, -42993, -32768, -24690, -18744, -14464, -44747, -29449, -20674, -15265, -45946, -29677, -20720, -15274, 0]⟩,
  ⟨17, 17, 0, 41, [0, 8388608, 8388608, 8388602, 4194249, 2096883, 2096079, 2092877, 1040456, 1032550, 1017339, 989089, 939806, 862170, 756610, 636457, 521249, 424171, 348284, 290763, 247297, 214070, 376247, 302113, 252005, 216065, 377936, 302442, 252072, 216079, 0]⟩,
  ⟨22, 22, 45088768, 48, [-45088768, -45088768, -36700160, -28311552, -18874379, -13631672, -11535073, -9440128, -6303197, -5266213, -4240389, -3235689, -2269072, -1365618, -554459, 142268, 719906, 1190850, 1575423, 1893640, 2161708, 2391698, 1543770, 1880483, 2156124, 2389284, 1542708, 1880270, 2156080, 2389274, 2591276]⟩]⟩
def decaying : Curve := ⟨17, [1028, 1121, 1222, 1333, 1453, 1585, 1728, 1885], [⟨12, 12, 0, 28, [22697, 24751, 26991, 29434, 32098, 35003, 38171, 41626]⟩,
  ⟨17, 17, 0, 37, [262145, 285871, 311745, 339960, 370729, 404283, 440873, 480776]⟩]⟩
def rising : Curve := ⟨16, [5803, 6060, 6328, 6608, 6901, 7206, 7525, 7859, 8206, 8570, 8949, 9345, 9759, 10191, 10642, 11114], [⟨15, 19, 0, 33, [131057, 136859, 142918, 149246, 155853, 162754, 169959, 177484, 185342, 193548, 202117, 211065, 220410, 230168, 240359, 251000]⟩]⟩
def falling : Curve := ⟨16, [-11114, -10642, -10191, -9759, -9345, -8949, -8570, -8206, -7859, -7525, -7206, -6901, -6608, -6328, -6060, -5803], [⟨15, 19, 0, 33, [262114, 251001, 240360, 230169, 220411, 211066, 202118, 193548, 185343, 177485, 169960, 162754, 155854, 149246, 142919, 136859]⟩]⟩
def asking : Curve := ⟨16, [-2778, -2661, -2548, -2440, -2336, -2237, -2142, -2052, -1965, -1881, -1802, -1725, -1652, -1582, -1515, -1451], [⟨13, 17, 0, 30, [65529, 62750, 60090, 57542, 55103, 52767, 50529, 48387, 46336, 44371, 42490, 40689, 38963, 37312, 35730, 34215]⟩]⟩
def bases : List ℤ := [-5, -5, -4, -3, -4, -6, -5, -4, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7, 8]
def widths : List ℕ := [3, 3, 3, 3, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 99, 99, 99, 99, 12]
/-- A piece has this power of two as its width. Four pieces repeat by octaves. -/
def suits (p e : ℕ) : Bool := if widths.getD p 0 = 99 then 2 ≤ e else widths.getD p 0 = e
def start (q : ℕ × ℕ) : ℤ := bases.getD q.1 0 * 2 ^ q.2
def cells : List (ℕ × ℕ) := (List.range' 1 25).map (fun p => (p, widths.getD p 0)) ++ (List.range' 2 11).flatMap fun e => (List.range' 26 4).map (·, e)
/-- The piece and the power, and where t lies in the piece. -/
def located (t : ℚ) : (ℕ × ℕ) × ℤ := if t < -40 then ((0, 3), 0) else if 2 ^ 15 ≤ t then ((30, 12), 0) else
  let q := (cells.find? fun q => start q ≤ ⌊t⌋ ∧ ⌊t⌋ < start q + 2 ^ q.2).getD 0; (q, ⌊(t - start q) * 2 ^ 22 / 2 ^ q.2⌋)
/-- About the logarithm of ln (1 + 2 ^ t). -/
def softly (t : ℚ) : ℤ := let q := located t; stepping.run q.1.1 q.2 + 2 ^ 20 * q.1.2
/-- About 2 ^ a in units of 2 ^ -48. It is 0 under -30 octaves, and from 5 on clears all windows. -/
def fading (a : ℤ) : ℤ := if a / 2 ^ 20 < -30 then 0 else if 5 ≤ a / 2 ^ 20 then 24 * 2 ^ 48 else decaying.at a * 2 ^ (a / 2 ^ 20 + 30).toNat
/-- The depth within a bucket of eight octaves, and the bucket. -/
def walk (decay : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | t + 1 => let total := (walk decay t).1 + decay (t + 1); (total % 2 ^ 51, (walk decay t).2 + total / 2 ^ 51)
def window (since : ℤ) : ℚ := if since < 3 then 2 ^ (-8 * since) else 0
def Low (x : ℚ) : Prop := -2 ^ 14 ≤ x ∧ x < 2 ^ 14
instance (x) : Decidable (Low x) := by unfold Low; infer_instance
end Scan

/-! ## The mixer: position t, group g, head h of the group, channel c of the group, side s (0 for B, 1 for C) and state k -/
structure Scan where
  (heads groups : ℕ)
namespace Scan
variable (K : Scan) (Z : Frame) (w : Layer) (x : ℕ → ℕ → ℚ)
def members : ℕ := K.heads / K.groups
/-- A group's channels, for its norm. -/
def frame : Frame := ⟨0, K.members * 64, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩
def product (key : String) (l : List ℕ) (t : ℕ) : ℚ := line Z.width (input Z w x t) (w key) l
def conv (key : String) (l : List ℕ) (t : ℕ) : ℚ := ∑ a ∈ range 4, w (key ++ "_taps") (l ++ [a]) * (if 3 ≤ t + a then product Z w x key l (t + a - 3) else 0) + w (key ++ "_bias") l
def argument (g h t : ℕ) : ℚ := (product Z w x "scan_step" [g, h] t + w "scan_bias" [g, h]) * 12102203 / 2 ^ 23
def log (g h t : ℕ) : ℤ := softly (argument Z w x g h t)
def rate (g h : ℕ) : ℚ := (∑ j ∈ range 4, w "scan_rate" [g, h, j]) * 2 ^ 20
def walked (g h : ℕ) : ℕ → ℤ × ℤ := walk fun t => fading (log Z w x g h t + ⌊rate w g h⌋)
def depth (g h t : ℕ) : ℤ := (walked Z w x g h t).1 / 2 ^ 28
def height (g h t : ℕ) : ℤ := log Z w x g h t + depth Z w x g h t
def asked (g h t : ℕ) : ℤ := let a := depth Z w x g h t; asking.at a * 2 ^ (7 - (a / 2 ^ 20).toNat)
def entry (g c t : ℕ) : ℚ := nearest (silu (conv Z w x "scan_x" [g, c] t) * (rising.at (height Z w x g (c / 64) t) / 2 ^ 13))
def full (s g k t : ℕ) : ℚ := silu (conv Z w x "scan_bc" [s, g, k] t)
def unit (f : ℕ) : ℚ := 2 ^ f / 2 ^ 133
/-- The least unit that leaves the row low. -/
def floor (s g t : ℕ) : ℕ := (List.range 253).findIdx fun f => ∀ k < 128, Low (full Z w x s g k t / unit f)
def floored (s g k t : ℕ) : ℚ := ⌊full Z w x s g k t / unit (floor Z w x s g t) + 1 / 2⌋
def paired (g h t j : ℕ) : ℚ := window ((walked Z w x g h t).2 - (walked Z w x g h j).2) * (2 ^ (height Z w x g h j / 2 ^ 20) * unit (floor Z w x 0 g j)) * ∑ k ∈ range 128, floored Z w x 1 g k t * floored Z w x 0 g k j
def scanned (g c t : ℕ) : ℚ := let h := c / 64
  asked Z w x g h t / 2 ^ 19 * unit (floor Z w x 1 g t) * ∑ j ∈ range (t + 1), paired Z w x g h t j * entry Z w x g c j + w "scan_skip" [g, h] * falling.at (height Z w x g h t) / 2 ^ 14 * entry Z w x g c t
def passed (g t c : ℕ) : ℚ := blunt (silu (product Z w x "scan_z" [g, c] t) * scanned Z w x g c t)
def output (t d : ℕ) : ℚ := ∑ g ∈ range K.groups, line K.frame.width (normed K.frame (w "scan_numbers") (w "scan_gain" <| g :: ·) (passed Z w x g t)) (w "scan_out") [d, g]
end Scan
end KL.Bf16.Mix
