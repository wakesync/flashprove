-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalTables.lean: the byte codes, the fixed steps, and the exponential and sigmoid curves. -/
import KL.Ints

namespace KL.Eval

/-! **The two-byte code.** The _two-byte code_, code11x2, is the listed byte code (`Ints.Code`) on $11$ bits. -/
def twoByteCode : Ints.Code := [
  (-96, [-1, -2, 1, 2, 4, 3, 6, 12, 24, 48, 96]),
  (-128, [1, 2, 0, 0, 0, 4, 8, 16, 32, 64, 128])]

/-! **The three-byte code.** The _three-byte code_, code11x3, is the listed byte code on $11$ bits. -/
def threeByteCode : Ints.Code := [
  (-96, [1, -1, 1, 2, 1, 1, 6, 12, 24, 48, 96]),
  (-96, [-2, 3, -1, -2, 3, 7, 6, 12, 24, 48, 96]),
  (-112, [1, -1, 1, 2, 1, 2, 7, 14, 28, 56, 112])]

/-! **The fixed steps.** The _fixed steps_ are the listed pairs (`takeSteps`). -/
def fixedSteps : List (ℕ × ℕ) := [(3, 15), (1, 16), (1, 16), (1, 16), (1, 17),
  (1, 17), (1, 18), (1, 18), (1, 18), (1, 18), (1, 19), (1, 19)]

/-! **The exponential curve.** The _exponential curve_ is the listed bit curve (`Ints.Curve`). -/
def expCurve : Ints.Curve where
  low := 22
  offset := -1
  gates := [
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
    (0, [(.low 14, 1), (.low 16, 2), (.low 18, 1), (.gate 8, -1),
      (.gate 10, -1)]),
    (0, [(.low 15, 1), (.low 16, 1), (.low 18, 2), (.gate 7, -1),
      (.gate 8, -1)]),
    (0, [(.low 13, 1), (.low 15, 2), (.low 18, 1), (.gate 9, -2)]),
    (0, [(.low 14, 1), (.low 16, 2), (.low 17, 1), (.low 18, 2),
      (.gate 7, -2), (.gate 8, -1), (.gate 10, -1), (.gate 12, -2)]),
    (0, [(.low 13, 1), (.low 15, 1), (.low 16, 2), (.low 17, 1),
      (.gate 7, -1), (.gate 8, 1), (.gate 10, -2), (.gate 14, -1)]),
    (0, [(.low 14, 1), (.low 16, 1), (.low 17, 1), (.low 18, 1),
      (.gate 7, -1), (.gate 8, -1)]),
    (0, [(.low 12, 1), (.low 18, 1)])]

/-! **The coarse output form.** The _coarse output form_ is listed. -/
def expCoarse : Ints.Form :=
  (16384, [(.above, -1), (.gate 0, -192), (.gate 1, -3072), (.gate 2, -12),
   (.gate 3, -12288), (.gate 4, -768), (.gate 5, -48), (.gate 6, -3)])

/-! **The fine output form.** The _fine output form_ is listed. -/
def expFine : Ints.Form :=
  (500, [(.low 11, -1), (.low 12, -4), (.low 13, -9), (.low 14, -20),
   (.low 15, -45), (.low 16, -91), (.low 17, -145), (.low 18, -259),
   (.gate 7, 81), (.gate 8, 24), (.gate 9, 26), (.gate 10, 29),
   (.gate 11, 11), (.gate 12, 11), (.gate 13, 5), (.gate 14, 5),
   (.gate 15, 3), (.gate 16, 2), (.gate 17, 3), (.gate 18, 2),
   (.below, 379)])

/-! **The sigmoid curve.** The _sigmoid curve_ is the listed bit curve (`Ints.Curve`). -/
def sigmoidCurve : Ints.Curve where
  low := 32
  offset := 2 ^ 31
  gates := [
    (0, [(.low 31, 1), (.above, 1), (.below, 1)]),
    (0, [(.low 30, 1), (.above, 1), (.below, 1)]),
    (0, [(.low 29, 1), (.low 30, 1), (.low 31, 1), (.above, 2), (.below, 2),
      (.gate 0, -1), (.gate 1, -1)]),
    (0, [(.low 28, 1), (.low 31, 1), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -2), (.gate 2, 1)]),
    (0, [(.low 27, 1), (.low 31, 1), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -2), (.gate 2, 1)]),
    (0, [(.low 26, 1), (.low 29, 2), (.low 30, 2), (.low 31, 1),
      (.above, 3), (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3)]),
    (0, [(.low 28, 1), (.low 30, 1), (.low 31, 1), (.gate 0, 1),
      (.gate 1, -2), (.gate 2, 1), (.gate 4, -1)]),
    (0, [(.low 25, 1), (.low 26, 2), (.low 29, 2), (.low 30, 2),
      (.low 31, 1), (.above, 3), (.below, 3), (.gate 0, -1), (.gate 1, -2),
      (.gate 2, -3), (.gate 5, -2)]),
    (0, [(.low 26, 1), (.low 30, 1), (.low 31, 1), (.below, 2),
      (.gate 0, -1), (.gate 2, -1), (.gate 3, 1)]),
    (0, [(.low 27, 1), (.low 28, 2), (.low 31, 2), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -3), (.gate 2, 2), (.gate 4, -3),
      (.gate 6, -1)]),
    (0, [(.low 24, 1), (.low 29, 2), (.low 30, 2), (.low 31, 1),
      (.above, 3), (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3)]),
    (0, [(.low 26, 1), (.low 28, 3), (.low 29, 2), (.low 30, 3),
      (.low 31, 3), (.above, 3), (.below, 3), (.gate 1, -5), (.gate 2, -1),
      (.gate 4, -2), (.gate 5, -2), (.gate 6, -3), (.gate 9, -1)]),
    (0, [(.low 25, 1), (.low 26, 2), (.low 29, 2), (.low 30, 3),
      (.low 31, 3), (.above, 4), (.below, 6), (.gate 0, -3), (.gate 1, -4),
      (.gate 2, -3), (.gate 3, -1), (.gate 5, -2), (.gate 7, -2)]),
    (0, [(.low 27, 1), (.low 28, 1), (.low 30, 1), (.low 31, 2),
      (.gate 0, -1), (.gate 1, -4), (.gate 2, 3), (.gate 4, -3),
      (.gate 6, -1), (.gate 9, -1)]),
    (0, [(.low 23, 1), (.low 27, 2), (.low 31, 1), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -2), (.gate 2, 1), (.gate 4, -2)]),
    (0, [(.low 30, 1), (.low 31, 3), (.above, 2), (.below, 3),
      (.gate 0, -3), (.gate 1, -3), (.gate 2, 1), (.gate 3, -1),
      (.gate 4, -1), (.gate 9, 1), (.gate 12, -1)]),
    (0, [(.low 29, 2), (.low 30, 2), (.low 31, 2), (.above, 4), (.below, 4),
      (.gate 0, -3), (.gate 1, -3), (.gate 2, -2), (.gate 3, -1),
      (.gate 6, 1), (.gate 10, -1)]),
    (0, [(.low 26, 3), (.low 29, 2), (.low 30, 4), (.low 31, 3),
      (.above, 5), (.below, 6), (.gate 0, -3), (.gate 1, -5), (.gate 2, -3),
      (.gate 4, -1), (.gate 5, -2), (.gate 6, -1), (.gate 7, -1),
      (.gate 8, -1)]),
    (0, [(.low 24, 1), (.low 31, 1), (.gate 0, -2), (.gate 6, 1)]),
    (0, [(.low 22, 1), (.low 28, 2), (.low 31, 1), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -2), (.gate 2, 1), (.gate 3, -2)]),
    (0, [(.low 27, 1), (.low 29, 2), (.low 30, 3), (.low 31, 3),
      (.above, 5), (.below, 6), (.gate 0, -3), (.gate 1, -3), (.gate 2, -3),
      (.gate 8, -1), (.gate 10, -1), (.gate 16, -1)]),
    (0, [(.low 23, 1), (.low 27, 2), (.low 30, 1), (.low 31, 3),
      (.above, 4), (.below, 2), (.gate 0, -3), (.gate 1, -4), (.gate 2, 1),
      (.gate 3, -1), (.gate 4, -2), (.gate 14, -2)]),
    (0, [(.low 29, 1), (.low 30, 1), (.low 31, 1), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -1), (.gate 3, 1), (.gate 4, -1), (.gate 9, 1),
      (.gate 15, -1)]),
    (0, [(.low 28, 2), (.low 29, 1), (.low 30, 1), (.low 31, 2),
      (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -1), (.gate 2, 1),
      (.gate 4, -2), (.gate 6, -1), (.gate 15, -1), (.gate 18, 1),
      (.gate 22, -1)]),
    (0, [(.low 25, 1), (.low 26, 4), (.low 29, 4), (.low 30, 6),
      (.low 31, 4), (.above, 6), (.below, 7), (.gate 0, -1), (.gate 1, -6),
      (.gate 2, -6), (.gate 3, 1), (.gate 4, -1), (.gate 5, -4),
      (.gate 6, -1), (.gate 7, -3), (.gate 8, -1), (.gate 17, -1)]),
    (0, [(.low 24, 1), (.low 29, 3), (.low 30, 2), (.low 31, 1),
      (.above, 3), (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3),
      (.gate 5, 1), (.gate 10, -2)]),
    (0, [(.low 27, 2), (.low 30, 2), (.low 31, 4), (.above, 4), (.below, 5),
      (.gate 0, -3), (.gate 1, -6), (.gate 2, 2), (.gate 3, -1),
      (.gate 4, -3), (.gate 6, -1), (.gate 9, 1), (.gate 12, -1),
      (.gate 14, -1), (.gate 15, -1)]),
    (0, [(.low 22, 1), (.low 28, 2), (.low 30, 1), (.low 31, 1),
      (.gate 0, -1), (.gate 2, 1), (.gate 3, -1), (.gate 19, -2)]),
    (0, [(.below, -1), (.gate 2, 1), (.gate 12, 1), (.gate 17, 1)]),
    (0, [(.low 26, 1), (.above, -1), (.below, -1), (.gate 0, -1),
      (.gate 2, 1), (.gate 24, 1)]),
    (0, [(.above, -2), (.below, -2), (.gate 0, 2), (.gate 1, 1),
      (.gate 2, 1), (.gate 4, 1), (.gate 17, 1), (.gate 22, 1),
      (.gate 28, -1)]),
    (0, [(.low 27, 3), (.low 30, 2), (.low 31, 4), (.above, 4), (.below, 5),
      (.gate 0, -3), (.gate 1, -6), (.gate 2, 2), (.gate 3, -1),
      (.gate 4, -3), (.gate 6, -1), (.gate 9, 2), (.gate 12, -1),
      (.gate 14, -1), (.gate 15, -1), (.gate 26, -2)]),
    (0, [(.low 28, 1), (.above, -1), (.gate 1, 1), (.gate 5, 1),
      (.gate 21, 1)]),
    (0, [(.low 31, 1), (.above, 1), (.gate 0, -1), (.gate 17, 1),
      (.gate 25, 1)]),
    (0, [(.low 28, 1), (.low 30, 1), (.above, -1), (.gate 5, 1),
      (.gate 21, 1), (.gate 26, 1), (.gate 32, -2)]),
    (0, [(.low 25, 1), (.low 26, 2), (.low 29, 2), (.low 30, 2),
      (.low 31, 1), (.above, 1), (.below, 1), (.gate 0, -1), (.gate 1, -1),
      (.gate 2, -1), (.gate 4, 1), (.gate 5, -2), (.gate 7, -2),
      (.gate 17, 1), (.gate 24, 1), (.gate 28, -1), (.gate 29, -1),
      (.gate 30, -1)]),
    (0, [(.low 31, 1), (.above, 2), (.below, 1), (.gate 0, -1),
      (.gate 17, 1), (.gate 33, -1)]),
    (0, [(.low 27, 1), (.above, 1), (.below, 1), (.gate 1, -1),
      (.gate 13, 1), (.gate 27, 1)]),
    (0, [(.low 27, 1), (.low 31, 1), (.gate 0, -1), (.gate 1, 1),
      (.gate 19, 1), (.gate 27, 1), (.gate 37, -1)]),
    (0, [(.low 27, 2), (.low 30, 2), (.low 31, 4), (.above, 3), (.below, 4),
      (.gate 0, -2), (.gate 1, -5), (.gate 2, 3), (.gate 3, -1),
      (.gate 4, -2), (.gate 6, -1), (.gate 9, 1), (.gate 12, -1),
      (.gate 14, -1), (.gate 15, -1), (.gate 17, 2), (.gate 26, -2),
      (.gate 28, -1), (.gate 30, -1), (.gate 36, -1)]),
    (0, [(.low 24, 1), (.low 26, 3), (.low 29, 2), (.low 30, 4),
      (.low 31, 3), (.above, 5), (.below, 5), (.gate 0, -2), (.gate 1, -5),
      (.gate 2, -3), (.gate 4, -1), (.gate 5, -2), (.gate 6, -1),
      (.gate 7, -1), (.gate 17, -2)]),
    (0, [(.low 24, 1), (.low 30, 1), (.above, -1), (.below, -1),
      (.gate 0, 1), (.gate 1, -1), (.gate 2, 1), (.gate 8, 1), (.gate 24, 1),
      (.gate 29, -1), (.gate 40, -1)]),
    (0, [(.low 27, 2), (.low 29, 1), (.low 30, 2), (.low 31, 4),
      (.above, 5), (.below, 5), (.gate 0, -3), (.gate 1, -6), (.gate 2, 2),
      (.gate 3, -1), (.gate 4, -3), (.gate 6, -1), (.gate 9, 1),
      (.gate 12, -1), (.gate 13, 1), (.gate 14, -1), (.gate 15, -1),
      (.gate 26, -2)]),
    (0, [(.low 29, 1), (.low 31, 1), (.above, 2), (.below, -1),
      (.gate 1, 1), (.gate 4, 1), (.gate 13, 1), (.gate 17, 1), (.gate 22, 1),
      (.gate 30, -1), (.gate 33, -1), (.gate 36, -1), (.gate 42, -1)]),
    (0, [(.low 25, 1), (.low 26, 2), (.low 29, 2), (.low 30, 3),
      (.low 31, 1), (.above, 2), (.below, 2), (.gate 0, -2), (.gate 1, -3),
      (.gate 2, -2), (.gate 5, -2), (.gate 7, -2), (.gate 22, 1),
      (.gate 24, 1), (.gate 29, -1), (.gate 35, -1)]),
    (0, [(.low 26, 1), (.low 29, 1), (.low 31, 2), (.above, 2),
      (.gate 0, -1), (.gate 1, 1), (.gate 13, 1), (.gate 17, 1),
      (.gate 19, 1), (.gate 33, -1), (.gate 36, -1), (.gate 38, -1),
      (.gate 42, -1), (.gate 43, -1)]),
    (0, [(.low 24, 1), (.below, -1), (.gate 2, 1), (.gate 8, 1),
      (.gate 13, 1), (.gate 24, 1), (.gate 29, -1), (.gate 32, 1),
      (.gate 40, -1), (.gate 41, -1)]),
    (0, [(.low 27, 1), (.low 28, 1), (.low 29, 2), (.low 30, 3),
      (.low 31, 3), (.above, 4), (.below, 6), (.gate 0, -3), (.gate 1, -2),
      (.gate 2, -3), (.gate 5, 1), (.gate 8, -1), (.gate 10, -1),
      (.gate 13, 1), (.gate 16, -1), (.gate 20, -2), (.gate 21, 1),
      (.gate 26, 1), (.gate 32, -1), (.gate 34, -1), (.gate 46, -1)])]

/-! **The sigmoid output form.** The _sigmoid output form_ is listed. -/
def sigmoidOutput : Ints.Form :=
  (1, [(.low 20, 1), (.low 21, 2), (.low 25, 1), (.low 26, -62),
  (.low 27, -20), (.low 28, -33), (.low 29, -130), (.low 30, -116),
  (.low 31, 979), (.above, 1080), (.below, -1022), (.gate 0, -1097),
  (.gate 1, 747), (.gate 2, 311), (.gate 3, 333), (.gate 4, 301),
  (.gate 5, 125), (.gate 6, 120), (.gate 7, 56), (.gate 8, 47),
  (.gate 9, 44), (.gate 10, 8), (.gate 11, -23), (.gate 12, 17),
  (.gate 13, 25), (.gate 14, 17), (.gate 15, 7), (.gate 16, -15),
  (.gate 17, 6), (.gate 18, 6), (.gate 19, 7), (.gate 20, 6), (.gate 21, 6),
  (.gate 22, 14), (.gate 23, 3), (.gate 24, -6), (.gate 25, 1),
  (.gate 26, 6), (.gate 27, 1), (.gate 28, -2), (.gate 29, 1),
  (.gate 30, 3), (.gate 31, 2), (.gate 32, -4), (.gate 33, 2),
  (.gate 34, -2), (.gate 35, -1), (.gate 36, 2), (.gate 37, 2),
  (.gate 38, 1), (.gate 41, 1), (.gate 42, -1), (.gate 43, -1),
  (.gate 44, 1), (.gate 47, -1)])

end KL.Eval
