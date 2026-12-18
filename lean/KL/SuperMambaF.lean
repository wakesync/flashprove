-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperMambaF.lean: the Mamba block of functions/super as plain integer functions (FUNCTION.md). -/
import KL.SuperBase
namespace KL.Super
open Finset
open Spec (bit weigh)
open Nemotron (Layer near Pieces line)

/-! ## Curves -/
/-- A run of 2^k equal pieces of 2^width, with what each of the k bits adds to the slope and the zero. -/
structure Run where
  (width : ℕ) (start slope zero : ℤ) (more : List (ℤ × ℤ))
structure Silu where
  (total cut slope held shift : ℕ) (runs : List Run)
def Silu.run (S : Silu) (r : ℕ) : Run := S.runs.getD r ⟨0, 0, 0, 0, []⟩
def size (a : ℤ) : ℤ := if a < 0 then -1 - a else a
def Silu.found (S : Silu) (a : ℤ) : ℕ := Nat.findGreatest (fun r => 2 ^ S.cut * (S.run r).start ≤ size a) (S.runs.length - 1)
def Silu.past (S : Silu) (a : ℤ) : ℤ := size a - 2 ^ S.cut * (S.run (S.found a)).start
/-- Half of the bits under u. -/
def Silu.under (S : Silu) (a : ℤ) : ℤ := (size a % 2 ^ S.cut / 2 ^ (S.cut - S.slope) + 1) / 2
/-- silu(u) = u / 2 + slope (|u| - zero), where u is the argument less cut bits and slopes count 2^-slope. -/
def Silu.fine (S : Silu) (a : ℤ) : ℤ :=
  let r := S.run (S.found a); let u := size a / 2 ^ S.cut
  let slope := r.slope + weigh (bit (S.past a)) r.width (r.more.map (·.1)); let zero := r.zero + weigh (bit (S.past a)) r.width (r.more.map (·.2))
  slope * (u - zero) + (if a < 0 then -1 else 1) * (2 ^ (S.slope - 1) * u + S.under a)
/-- Where the curve turns level. -/
def Silu.most (S : Silu) : ℤ := (S.run (S.runs.length - 1)).start + 2 ^ S.held
def Silu.value (S : Silu) (a : ℤ) : ℤ := near (if 2 ^ S.cut * S.most ≤ a then 2 ^ S.slope * S.most + S.under a else S.fine a) S.shift
def plainX : Silu := ⟨38, 21, 7, 14, 2, [⟨25, 0, 1, 2, [(2, 9), (4, 17), (7, 28), (15, 61)]⟩, ⟨27, 256, 35, 142, [(6, 28), (12, 56)]⟩, ⟨28, 512, 59, 256, []⟩, ⟨29, 640, 69, 314, []⟩, ⟨30, 896, 76, 366, []⟩, ⟨30, 1408, 74, 333, [(-4, -90)]⟩, ⟨30, 2432, 67, 147, []⟩, ⟨31, 2944, 65, 62, []⟩, ⟨38, 3968, 64, 0, []⟩]⟩
def finerX : Silu := ⟨38, 21, 7, 15, 2, [⟨25, 0, 1, 3, [(2, 8), (4, 16), (8, 33), (15, 61)]⟩, ⟨27, 256, 34, 138, [(7, 31)]⟩, ⟨27, 384, 47, 197, [(5, 24)]⟩, ⟨27, 512, 57, 246, [(5, 27)]⟩, ⟨28, 640, 66, 296, []⟩, ⟨29, 768, 73, 342, []⟩, ⟨30, 1024, 76, 365, []⟩, ⟨29, 1536, 74, 332, []⟩, ⟨29, 1792, 72, 292, []⟩, ⟨30, 2048, 69, 214, []⟩, ⟨31, 2560, 66, 109, []⟩, ⟨38, 3584, 64, 0, []⟩]⟩
def xSilu (finer : Bool) : Silu := if finer then finerX else plainX
def bcSilu : Silu := ⟨38, 18, 7, 18, 6, [⟨25, 0, 1, 20, [(2, 66), (4, 133), (8, 265), (16, 525)]⟩, ⟨26, 2048, 33, 1078, [(3, 106), (6, 212)]⟩, ⟨26, 3072, 46, 1542, [(2, 77), (5, 192)]⟩, ⟨26, 4096, 56, 1933, [(2, 83)]⟩, ⟨25, 4608, 60, 2102, []⟩, ⟨26, 4736, 61, 2145, []⟩, ⟨26, 4992, 63, 2235, []⟩, ⟨26, 5248, 65, 2327, [(2, 96)]⟩, ⟨26, 5760, 68, 2473, [(1, 51)]⟩, ⟨27, 6272, 71, 2630, [(2, 114)]⟩, ⟨26, 7296, 74, 2805, []⟩, ⟨27, 7552, 75, 2869, []⟩, ⟨25, 8064, 75, 2868, []⟩, ⟨29, 8192, 77, 3015, []⟩, ⟨29, 10240, 76, 2920, [(-2, -259)]⟩, ⟨29, 14336, 72, 2336, []⟩, ⟨29, 16384, 70, 1942, [(-2, -482)]⟩, ⟨28, 20480, 67, 1177, []⟩, ⟨30, 21504, 66, 862, [(-1, -372)]⟩, ⟨29, 29696, 64, 33, [(0, -9), (0, -17)]⟩, ⟨38, 37888, 64, 0, []⟩]⟩
def plainZ : Silu := ⟨29, 10, 6, 16, 2, [⟨16, 0, 2, 12, [(4, 34), (8, 67)]⟩, ⟨16, 256, 17, 137, [(3, 28), (6, 55)]⟩, ⟨17, 512, 30, 262, []⟩, ⟨17, 640, 33, 296, [(3, 39)]⟩, ⟨18, 896, 38, 366, []⟩, ⟨19, 1152, 38, 365, [(-2, -73)]⟩, ⟨19, 2176, 34, 183, []⟩, ⟨19, 2688, 33, 107, [(-1, -99)]⟩, ⟨29, 3712, 32, 0, []⟩]⟩
def finerZ : Silu := ⟨29, 9, 7, 16, 4, [⟨16, 0, 4, 25, [(8, 67), (15, 126)]⟩, ⟨16, 512, 35, 284, [(6, 56), (12, 111)]⟩, ⟨16, 1024, 57, 493, []⟩, ⟨17, 1152, 63, 557, [(6, 73)]⟩, ⟨17, 1664, 73, 685, [(3, 49)]⟩, ⟨18, 2176, 77, 754, [(-1, -24)]⟩, ⟨18, 3200, 74, 665, [(-3, -128)]⟩, ⟨18, 4224, 69, 428, [(-1, -63)]⟩, ⟨19, 5248, 66, 215, [(-1, -93)]⟩, ⟨18, 7296, 65, 125, [(-1, -119)]⟩, ⟨19, 8320, 64, 3, []⟩, ⟨29, 9344, 64, 0, []⟩]⟩
def zSilu (finer : Bool) : Silu := if finer then finerZ else plainZ
def logStep : Curve := ⟨⟨[-273154048, -4718592, -2621440, -1572864, -1310720, -1048576, -917504, -786432, -655360, -524288, -393216, -327680, -262144, -196608, -131072, -65536, 0, 65536, 131072, 196608, 262144, 327680, 393216, 458752, 524288, 589824, 655360, 786432, 917504, 1048576, 1179648, 1310720, 1441792, 1572864, 1835008, 2097152, 2359296, 2621440, 2883584, 3145728, 3670016, 4194304, 4718592, 5242880, 6291456, 7340032, 8388608, 12582912, 16777216, 25165824, 33554432],
  [28, 21, 20, 18, 18, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 22, 22, 23, 23, 28], 28, 50⟩,
  6, 0, [0, 1477, 1477, 1474, 1469, 1460, 1449, 1432, 1406, 1365, 1323, 1288, 1247, 1201, 1150, 1095, 1036, 975, 913, 852, 793, 737, 684, 635, 590, 549, 494, 433, 383, 342, 308, 280, 256, 227, 197, 174, 156, 141, 128, 114, 99, 87, 78, 67, 57, 49, 37, 26, 19, 13, 0],
  [-108919829, -108913864, -60509428, -36311933, -30272575, -24257122, -21265741, -18296455, -15362546, -12481942, -9693152, -8338456, -7019216, -5741647, -4511246, -3333454, -2212273, -1151517, -153101, 781960, 1654464, 2466291, 3220643, 3920734, 4570557, 5174162, 5744753, 6754687, 7639620, 8422383, 9121593, 9751359, 10324055, 10857187, 11785010, 12590154, 13300641, 13937442, 14514909, 15047910, 15976747, 16784262, 17494855, 18147035, 19242184, 20175122, 21068775, 23485205, 25230302, 27679502, 29360128]⟩
/-- 2^a for a in octaves of 2^22: a factor for the octave, and one that is listed for 2^coarse steps and rises within a step. -/
structure Doubling where
  (coarse read : ℕ) (steps : List ℤ) (octaves : Pieces)
def Doubling.within (D : Doubling) (a : ℤ) : ℤ := D.steps.getD (a / 2 ^ (22 - D.coarse) % 2 ^ D.coarse).toNat 0 + a % 2 ^ (22 - D.coarse) / 2 ^ (22 - D.coarse - D.read)
def Doubling.value (D : Doubling) (a : ℤ) : ℤ := 2 ^ D.octaves.piece (a / 2 ^ 22) / 2 * D.within a
def decaying : Doubling := ⟨5, 4, [510, 521, 533, 545, 557, 569, 582, 595, 608, 621, 635, 649, 664, 678, 693, 709, 724, 740, 757, 774, 791, 808, 826, 844, 863, 882, 901, 921, 942, 963, 984, 1005],
  ⟨-81 :: (List.range 23).map (· - 17), 6 :: List.replicate 22 0 ++ [6], 6, 23⟩⟩
def weighing : Doubling := ⟨6, 5, [2044, 2066, 2089, 2112, 2135, 2158, 2182, 2206, 2230, 2254, 2279, 2304, 2329, 2355, 2381, 2407, 2433, 2460, 2487, 2514, 2542, 2569, 2598, 2626, 2655, 2684, 2713, 2743, 2773, 2803, 2834, 2865, 2897, 2928, 2960, 2993, 3025, 3059, 3092, 3126, 3160, 3195, 3230, 3265, 3301, 3337, 3373, 3410, 3448, 3485, 3523, 3562, 3601, 3640, 3680, 3720, 3761, 3802, 3844, 3886, 3928, 3971, 4014, 4058],
  ⟨-70 :: (List.range 24).map (· - 6), 6 :: List.replicate 24 0, 6, 24⟩⟩
def gaining : Doubling := ⟨7, 5, [4092, 4114, 4136, 4159, 4182, 4204, 4227, 4250, 4273, 4297, 4320, 4344, 4367, 4391, 4415, 4439, 4463, 4488, 4512, 4537, 4561, 4586, 4611, 4636, 4662, 4687, 4713, 4738, 4764, 4790, 4816, 4842, 4869, 4895, 4922, 4949, 4976, 5003, 5030, 5057, 5085, 5113, 5140, 5168, 5197, 5225, 5253, 5282, 5311, 5340, 5369, 5398, 5427, 5457, 5487, 5517, 5547, 5577, 5607, 5638, 5668, 5699, 5730, 5761, 5793, 5824, 5856, 5888, 5920, 5952, 5985, 6017, 6050, 6083, 6116, 6149, 6183, 6216, 6250, 6284, 6319, 6353, 6387, 6422, 6457, 6492, 6528, 6563, 6599, 6635, 6671, 6707, 6744, 6780, 6817, 6854, 6892, 6929, 6967, 7005, 7043, 7081, 7120, 7159, 7198, 7237, 7276, 7316, 7356, 7396, 7436, 7476, 7517, 7558, 7599, 7640, 7682, 7724, 7766, 7808, 7850, 7893, 7936, 7979, 8023, 8066, 8110, 8154],
  ⟨-64 :: (List.range 30).map (↑), 6 :: List.replicate 29 0 ++ [6], 6, 30⟩⟩
/-- The least r with (2^cut r)^2 > a. -/
def root (cut : ℕ) (a : ℤ) : ℤ := Int.sqrt (a / 4 ^ cut) + 1
/-! Factors over 2^15 that shorten a row, the least squares that need them, and the octaves that they take off. -/
namespace Shorter
def factor (i : ℕ) : ℤ := [15, 13, 11, 9].getD (i % 4) 0 * 2 ^ (11 - i / 4)
def floor (i : ℕ) : ℤ := if i = 0 then 0 else (8160 * 2 ^ 15) ^ 2 / factor (i - 1) ^ 2
def exponent (i : ℕ) : ℤ := [390529, 1256447, 2267308, 3481587].getD (i % 4) 0 + 2 ^ 22 * (i / 4 : ℕ)
def choice (squares : ℤ) : ℕ := Nat.findGreatest (floor · ≤ squares) 47
end Shorter

/-! ## The walk -/
/-- After a token. The depth counts 2^-26 octaves and the total 2^-17. -/
structure Words where
  (depth total bucket near far : ℤ)
/-- What a token brings: the height of its weight, its decay, and what lies between the depth and the gain's level. -/
structure Token where
  (height decay lift : ℤ)
def Words.jump (s : Words) (floor : ℤ) (k : Token) : ℤ := let depth := (s.depth - k.decay) / 16
  max ((s.total + 2 ^ 36) / 2 ^ 38) (max (((k.height - depth) / 2 ^ 22 - 18) / 8 + 1) (-(((depth + k.lift) / 2 ^ 22 - floor) / 8)))
def Words.next (s : Words) (floor : ℤ) (k : Token) : Words :=
  let jump := s.jump floor k; let depth := s.depth - k.decay + 2 ^ 29 * jump
  let carried := if jump = 0 then s.total else s.total / 256; let total := carried + weighing.value (k.height - depth / 16)
  ⟨depth, total, s.bucket + jump, total / 2 ^ 17 - carried / 2 ^ 17, total / 2 ^ 25 - carried / 2 ^ 25⟩
def walk (floor : ℤ) (k : ℕ → Token) : ℕ → Words
  | 0 => Words.next ⟨-2 ^ 29, 0, 0, 0, 0⟩ floor (k 0)
  | t + 1 => (walk floor k t).next floor (k (t + 1))
/-- The weight of a key for a token: near in the token's bucket, far in the one before. -/
def Words.reads (own key : Words) : ℤ := if key.bucket = own.bucket then key.near else if key.bucket + 1 = own.bucket then key.far else 0

/-! ## The gate's norm, on a group's products g and gains G by head. A block is wide (finer) or narrow. -/
namespace Gate
variable (finer : Bool) (G : ℕ → ℤ) (g : ℕ → ℕ → ℤ)
def length (h : ℕ) : ℤ := near (root 6 (∑ c ∈ range 64, g h c * g h c) * G h) 35
def whole : ℤ := root 0 (∑ h ∈ range 16, length G g h * length G g h + 2 ^ 42 / 100000)
def unit : ℤ := if finer then 2 ^ 63 else 181 * 2 ^ 55
def multiplier (h : ℕ) : ℤ := if finer then unit finer / whole G g * G h / 2 ^ 45 else unit finer / whole G g * G h / 2 ^ 47 + 1
def cut : ℕ := if finer then 37 else 42
def out (h c : ℕ) : ℤ := near (g h c * multiplier finer G g h) (cut finer)
end Gate

/-! ## The block: the row t, group g, head h, channel c, side s (0 for B, 1 for C) and state k. -/
namespace Mamba
variable (finer : Bool) (w : Layer) (r : ℕ → Row)
def conv (key : String) (l : List ℕ) (t : ℕ) : ℤ :=
  ∑ a ∈ range 4, w (key ++ "_taps") (l ++ [a]) * (if 3 ≤ t + a then onStream (r (t + a - 3)) (w key) l else 0) + 2 ^ 12 * w (key ++ "_bias") l
def x (t g h c : ℕ) : ℤ := (xSilu finer).value (conv w r "x" [g, h, c] t)
def long (t g s k : ℕ) : ℤ := bcSilu.value (conv w r "bc" [g, s, k] t)
def choice (t g s : ℕ) : ℕ := Shorter.choice ((if s = 0 then 16 else 1) * ∑ k ∈ range 128, long w r t g s k * long w r t g s k)
def bc (t g s k : ℕ) : ℤ := near (long w r t g s k * Shorter.factor (choice w r t g s)) 15
def log (g h t : ℕ) : ℤ := logStep.value (w "step_scale" [g, h] * onStream (r t) (w "step") [g, h] + w "step_bias" [g, h])
def token (g h t : ℕ) : Token :=
  ⟨log w r g h t + (Shorter.exponent (choice w r t g 0) + 2 ^ 22 * 44), decaying.value (log w r g h t + 16 * w "rate" [g, h]), Shorter.exponent (choice w r t g 1) - 2 ^ 22 * 22⟩
def words (g h t : ℕ) : Words := walk (w "floor" [g, h]) (token w r g h) t
def gain (t g h : ℕ) : ℤ := gaining.value ((words w r g h t).depth / 16 + (token w r g h t).lift)
def scanned (t g h c : ℕ) : ℤ := ∑ j ∈ range (t + 1), (words w r g h t).reads (words w r g h j) * ((∑ k ∈ range 128, bc w r t g 1 k * bc w r j g 0 k) * x finer w r j g h c)
def y (t g h c : ℕ) : ℤ := near (scanned finer w r t g h c + 2 ^ 41 * w "skip" [g, h] / gain w r t g h * x finer w r t g h c) 30
def gated (t g h c : ℕ) : ℤ := y finer w r t g h c * (zSilu finer).value (w "z_scale" [g, h, c] * onStream (r t) (w "z") [g, h, c])
def out (t g h c : ℕ) : ℤ := Gate.out finer (gain w r t g) (gated finer w r t g) h c
def last : String := if finer then "wide_out" else "out"
def update (t d : ℕ) : ℤ := ∑ g ∈ range 8, ∑ h ∈ range 16, line 64 (out finer w r t g h) (w (last finer)) [d, g, h]
end Mamba
end KL.Super
