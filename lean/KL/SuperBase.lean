-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperBase.lean: the stream and the curves of Nemotron Super's quicker function (functions/super/FUNCTION.md). -/
import KL.SpecKit
import KL.NemF
namespace KL.Super
open Finset
open Spec (bit weigh)
open Nemotron (Layer near Pieces line)

/-! ## Cuts and the stream -/
structure Cut where
  (point grain top shift cap width : ℕ)
/-- The least d with grain d^2 over the mean of the squares and ε. -/
def Cut.step (C : Cut) (ε : ℤ) (V : ℕ → ℤ) : ℤ := Int.sqrt ((∑ c ∈ range C.width, V c * V c + ε) / (C.grain * C.width)) + 1
def Cut.value (C : Cut) (ε : ℤ) (V : ℕ → ℤ) (c : ℕ) : ℤ := near (V c * (2 ^ C.top / C.step ε V)) C.shift
/-- A code of low + held bits. The highest ones are held in range. -/
structure Box where
  (low held excess : ℕ) (middle : ℤ)
def Box.code (X : Box) (a : ℤ) : ℤ := 2 ^ X.low * max 0 (min ((a + X.middle) / 2 ^ X.low) (2 ^ X.held - 1)) + (a + X.middle) % 2 ^ X.low
/-- A row: its codes, its step as it is read, and whether that reached the cap. -/
structure Row where
  (code x : ℕ → ℤ) (step marker : ℤ)
def Cut.row (C : Cut) (X : Box) (ε : ℤ) (V : ℕ → ℤ) : Row := let d := C.step ε V
  ⟨fun c => X.code (C.value ε V c), fun c => X.code (C.value ε V c) - X.middle, min d (2 ^ (C.cap + 1) - 1), if d < 2 ^ C.cap then 0 else 1⟩
/-- An entry's features are forms of the bits of its code, from bit first on: a constant, and the bits' factors. -/
structure Code where
  (first : ℕ) (forms : List (ℤ × List ℤ))
def Code.form (K : Code) (i : ℕ) : ℤ × List ℤ := K.forms.getD i (0, [])
def Row.feature (r : Row) (K : Code) (i c : ℕ) : ℤ := (K.form i).1 + weigh (bit (r.code c)) K.first (K.form i).2
/-- A coded line on k features of n entries. -/
def coded (k n : ℕ) (f : ℕ → ℕ → ℤ) (w : List ℕ → ℤ) (l : List ℕ) : ℤ := ∑ i ∈ range k, line n (f i) w (l ++ [i])
def afterWide : Cut := ⟨54, 2 ^ 45, 25, 37, 18, 4096⟩
def afterNarrow : Cut := ⟨42, 2 ^ 31, 24, 29, 18, 4096⟩
def afterExperts : Cut := ⟨44, 2 ^ 33, 29, 35, 18, 4096⟩
def streamBox : Box := ⟨12, 2, 5, 8194⟩
def streamCode : Code := ⟨2, [(-114, [-1, 0, 1, -1, 1, 1, 5, 7, 14, 28, 58, 116]), (-95, [0, -1, 1, 0, 2, 1, 4, 6, 12, 24, 47, 94]), (-127, [1, 1, -1, 2, 0, 3, 2, 8, 16, 32, 63, 126])]⟩
def firstRow (embedded : ℕ → ℤ) : Row := afterNarrow.row streamBox (2 ^ 80 / 100000) fun c => 2 ^ 12 * embedded c
/-- The block's words: keep for each eighth of the entries, and the parts of ε. -/
def Cut.add (C : Cut) (w : Layer) (key : String) (old : Row) (update : ℕ → ℤ) : Row :=
  C.row streamBox (2 ^ C.point * ∑ k ∈ range 8, w (key ++ "_least") [k]) fun c => w (key ++ "_keep") [c / 512] * (old.step * old.x c) + update c
/-- A coded line on the stream. -/
def onStream (r : Row) (w : List ℕ → ℤ) (l : List ℕ) : ℤ := coded 3 4096 (r.feature streamCode) w l

/-! ## Curves -/
/-- Straight pieces on a grid of 2^cut. Under the grid closer more bits are read, with shorter slopes. -/
structure Curve where
  (knots : Pieces) (cut closer : ℕ) (slopes constants : List ℤ)
def Curve.value (C : Curve) (a : ℤ) : ℤ := let i := C.knots.piece a; let offset := a - C.knots.start i
  C.slopes.getD i 0 * (offset / 2 ^ C.cut) + C.constants.getD i 0 + C.slopes.getD i 0 / 2 ^ C.closer * (offset % 2 ^ C.cut / 2 ^ (C.cut - C.closer))
def sigmoid : Curve := ⟨⟨[-4501125726208, -103079215104, -94489280512, -85899345920, -77309411328, -68719476736, -64424509440, -60129542144, -55834574848, -51539607552, -47244640256, -42949672960, -40802189312, -38654705664, -36507222016, -34359738368, -32212254720, -30064771072, -27917287424, -25769803776, -24696061952, -23622320128, -22548578304, -21474836480, -20401094656, -19327352832, -18253611008, -17179869184, -16106127360, -15032385536, -13958643712, -12884901888, -11811160064, -10737418240, -9663676416, -8589934592, -7516192768, -6442450944, -5368709120, -4294967296, -3221225472, -2147483648, -1073741824, 0, 1073741824, 2147483648, 3221225472, 4294967296, 5368709120, 6442450944, 7516192768, 8589934592, 9663676416, 10737418240, 11811160064, 12884901888, 13958643712, 15032385536, 16106127360, 17179869184, 19327352832, 21474836480, 23622320128, 25769803776, 27917287424, 30064771072, 32212254720, 34359738368, 42949672960, 51539607552, 60129542144, 68719476736, 103079215104],
  [42, 33, 33, 33, 33, 32, 32, 32, 32, 32, 32, 31, 31, 31, 31, 31, 31, 31, 31, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 35, 42], 42, 72⟩,
  21, 8, [0, 3, 7, 20, 54, 113, 187, 307, 506, 832, 1366, 1973, 2522, 3221, 4107, 5226, 6633, 8392, 10576, 12532, 14012, 15640, 17426, 19375, 21492, 23779, 26236, 28855, 31627, 34535, 37556, 40658, 43803, 46946, 50034, 53007, 55804, 58359, 60609, 62492, 63955, 64956, 65465, 65465, 64956, 63955, 62492, 60609, 58359, 55804, 53007, 50034, 46946, 43803, 40658, 37556, 34535, 31627, 28855, 24994, 20419, 16520, 13260, 10576, 8392, 6633, 5226, 2886, 1077, 398, 147, 15, 0],
  [6597, 5189, 16471, 42777, 116995, 351413, 578449, 954442, 1572135, 2589883, 4263855, 7146545, 9159510, 11732726, 15018975, 19209447, 24542465, 31312668, 39879729, 50863989, 57276161, 64446034, 72449254, 81366571, 91281686, 102280831, 114450954, 127879278, 142649112, 158838800, 176517964, 195744686, 216560921, 238988873, 263027526, 288649073, 315794771, 344374365, 374263721, 405306513, 437314973, 470073784, 503345696, 536878304, 570410821, 603682141, 636439651, 668446532, 699487879, 729375623, 757953374, 785097085, 810716783, 834753939, 857180401, 877995335, 897221239, 914899812, 931088899, 946177171, 971732275, 992603569, 1009485065, 1023032312, 1033835780, 1042407193, 1049180974, 1055555823, 1066984785, 1071247522, 1072822366, 1073533934, 1073735227]⟩
/-- [a / 2^cut], whose two highest bits stay at their limit. -/
def clamp (cut bits : ℕ) (a : ℤ) : ℤ := let b := a + 2 ^ cut / 2
  b % 2 ^ (cut + bits - 1) / 2 ^ cut + 2 ^ (bits - 1) * max (-2) (min (b / 2 ^ (cut + bits - 1)) 1)
/-- max(a, 0)^2 on the tangent at the nearest of 256 multiples of 2^low, read at 2^fine points. -/
def rectify (low fine : ℕ) (a : ℤ) : ℤ := let b := a + (2 ^ (low - 1) + 2 ^ (low - fine - 1)); let point := max 0 (min (b / 2 ^ low) 255)
  point * (2 ^ (fine - 1) * (point - 1) + b % 2 ^ low / 2 ^ (low - fine))
end KL.Super
