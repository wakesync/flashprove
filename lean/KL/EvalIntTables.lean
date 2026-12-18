-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalIntTables.lean: the fixed curves exp16, exp18 and sigmoid10. -/
import KL.EvalTables

namespace KL.Eval.Int

/-! **Cell curves.** A _cell curve_ consists of a list of _units_ $(\kappa, a) \in \mathbb{N}^2$, a list of _gates_, each with a constant and a list of factors, a list of _coarse_ factors, a constant, and lists of _low_ and _high_ factors. -/
structure CellCurve where
  units : List (ℕ × ℕ)
  gates : List (ℤ × List ℤ)
  coarse : List ℤ
  constant : ℤ
  (low high : List ℤ)

/-! **The cell curve of exp16.** The cell curve (`Int.CellCurve`) of exp16 is as listed. -/
def exp16Cells : CellCurve where
  units := [(3983, 29), (3039, 29), (1652, 21), (1184, 21), (860, 14),
    (651, 14), (441, 19), (298, 13), (220, 21), (125, 19), (129, 29), (64, 21),
    (33, 4), (33, 5), (21, 4), (21, 5), (13, 4), (13, 5), (5, 28), (5, 29),
    (2, 12), (2, 13), (2, 14), (2, 15), (1, 16), (1, 17), (1, 18), (1, 19),
    (1, 20), (1, 21), (1, 22), (1, 23)]
  gates := [(0, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])]
  coarse := [2, 14, 37, 40, 121, 322, 557, 763, 1810, 3554, 7658, 10550]
  constant := 756
  low := [-1, -3, -6, -12, -26, -50, -96, -166, -279, 49, -37]
  high := [-81, -37, -19, 9, 4, -17, -24, 16, -60, 58, -18, 67, 98, 4]

/-! **The cell curve of exp18.** The cell curve of exp18 is as listed. -/
def exp18Cells : CellCurve where
  units := [(3506, 26), (2135, 20), (2029, 26), (1364, 13), (882, 11),
    (627, 28), (456, 17), (270, 5), (248, 25), (126, 21), (149, 1), (65, 19),
    (35, 20), (35, 21), (18, 12), (18, 13), (10, 20), (10, 21), (7, 4), (7, 5),
    (3, 28), (3, 29), (3, 30), (3, 31), (1, 24), (1, 25), (1, 26), (1, 27),
    (1, 28), (1, 29), (1, 30), (1, 31)]
  gates := [(0, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])]
  coarse := [1, 10, 17, 51, 126, 277, 507, 563, 2172, 3917, 7615, 21538]
  constant := 355
  low := [-1, -2, -5, -9, -20, -38, -69, -104, -197, 30, 62]
  high := [-2, 48, 58, -5, 19, -10, -22, -131, 38, -55, 15, -92, 75, 3]

/-! **The bit curve of sigmoid10.** The bit curve (`Ints.Curve`) of sigmoid10 is as listed. -/
def sigmoid10Curve : Ints.Curve where
  low := 33
  offset := 2 ^ 32
  gates := [
    (0, [(.low 32, 1), (.above, 1), (.below, 1)]),
    (0, [(.low 31, 1), (.above, 1), (.below, 1)]),
    (0, [(.low 30, 1), (.low 31, 1), (.low 32, 1), (.above, 2), (.below, 2),
      (.gate 0, -1), (.gate 1, -1)]),
    (0, [(.low 29, 1), (.low 32, 1), (.above, 1), (.below, 1), (.gate 0, -1),
      (.gate 1, -2), (.gate 2, 1)]),
    (0, [(.low 28, 1), (.low 32, 1), (.above, 1), (.below, 1), (.gate 0, -1),
      (.gate 1, -2), (.gate 2, 1)]),
    (0, [(.low 27, 1), (.low 30, 2), (.low 31, 2), (.low 32, 1), (.above, 3),
      (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3)]),
    (0, [(.low 29, 1), (.low 31, 1), (.low 32, 1), (.gate 0, 1), (.gate 1, -2),
      (.gate 2, 1), (.gate 4, -1)]),
    (0, [(.low 26, 1), (.low 27, 2), (.low 30, 2), (.low 31, 2), (.low 32, 1),
      (.above, 3), (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3),
      (.gate 5, -2)]),
    (0, [(.low 27, 1), (.low 31, 1), (.low 32, 1), (.below, 2), (.gate 0, -1),
      (.gate 2, -1), (.gate 3, 1)]),
    (0, [(.low 28, 1), (.low 29, 2), (.low 32, 2), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -3), (.gate 2, 2), (.gate 4, -3),
      (.gate 6, -1)]),
    (0, [(.low 25, 1), (.low 30, 2), (.low 31, 2), (.low 32, 1), (.above, 3),
      (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3)]),
    (0, [(.low 27, 1), (.low 29, 3), (.low 30, 2), (.low 31, 3), (.low 32, 3),
      (.above, 3), (.below, 3), (.gate 1, -5), (.gate 2, -1), (.gate 4, -2),
      (.gate 5, -2), (.gate 6, -3), (.gate 9, -1)]),
    (0, [(.low 26, 1), (.low 27, 2), (.low 30, 2), (.low 31, 3), (.low 32, 3),
      (.above, 4), (.below, 6), (.gate 0, -3), (.gate 1, -4), (.gate 2, -3),
      (.gate 3, -1), (.gate 5, -2), (.gate 7, -2)]),
    (0, [(.low 28, 1), (.low 29, 1), (.low 31, 1), (.low 32, 2), (.gate 0, -1),
      (.gate 1, -4), (.gate 2, 3), (.gate 4, -3), (.gate 6, -1),
      (.gate 9, -1)]),
    (0, [(.low 24, 1), (.low 28, 2), (.low 32, 1), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -2), (.gate 2, 1), (.gate 4, -2)]),
    (0, [(.low 31, 1), (.low 32, 3), (.above, 2), (.below, 3), (.gate 0, -3),
      (.gate 1, -3), (.gate 2, 1), (.gate 3, -1), (.gate 4, -1), (.gate 9, 1),
      (.gate 12, -1)]),
    (0, [(.low 30, 2), (.low 31, 2), (.low 32, 2), (.above, 4), (.below, 4),
      (.gate 0, -3), (.gate 1, -3), (.gate 2, -2), (.gate 3, -1), (.gate 6, 1),
      (.gate 10, -1)]),
    (0, [(.low 27, 3), (.low 30, 2), (.low 31, 4), (.low 32, 3), (.above, 5),
      (.below, 6), (.gate 0, -3), (.gate 1, -5), (.gate 2, -3), (.gate 4, -1),
      (.gate 5, -2), (.gate 6, -1), (.gate 7, -1), (.gate 8, -1)]),
    (0, [(.low 25, 1), (.low 32, 1), (.gate 0, -2), (.gate 6, 1)]),
    (0, [(.low 23, 1), (.low 29, 2), (.low 32, 1), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -2), (.gate 2, 1), (.gate 3, -2)]),
    (0, [(.low 28, 1), (.low 30, 2), (.low 31, 3), (.low 32, 3), (.above, 5),
      (.below, 6), (.gate 0, -3), (.gate 1, -3), (.gate 2, -3), (.gate 8, -1),
      (.gate 10, -1), (.gate 16, -1)]),
    (0, [(.low 24, 1), (.low 28, 2), (.low 31, 1), (.low 32, 3), (.above, 4),
      (.below, 2), (.gate 0, -3), (.gate 1, -4), (.gate 2, 1), (.gate 3, -1),
      (.gate 4, -2), (.gate 14, -2)]),
    (0, [(.low 30, 1), (.low 31, 1), (.low 32, 1), (.above, 1), (.below, 1),
      (.gate 0, -1), (.gate 1, -1), (.gate 3, 1), (.gate 4, -1), (.gate 9, 1),
      (.gate 15, -1)]),
    (0, [(.low 29, 2), (.low 30, 1), (.low 31, 1), (.low 32, 2), (.above, 1),
      (.below, 1), (.gate 0, -1), (.gate 1, -1), (.gate 2, 1), (.gate 4, -2),
      (.gate 6, -1), (.gate 15, -1), (.gate 18, 1), (.gate 22, -1)]),
    (0, [(.low 26, 1), (.low 27, 4), (.low 30, 4), (.low 31, 6), (.low 32, 4),
      (.above, 6), (.below, 7), (.gate 0, -1), (.gate 1, -6), (.gate 2, -6),
      (.gate 3, 1), (.gate 4, -1), (.gate 5, -4), (.gate 6, -1), (.gate 7, -3),
      (.gate 8, -1), (.gate 17, -1)]),
    (0, [(.low 25, 1), (.low 30, 3), (.low 31, 2), (.low 32, 1), (.above, 3),
      (.below, 3), (.gate 0, -1), (.gate 1, -2), (.gate 2, -3), (.gate 5, 1),
      (.gate 10, -2)]),
    (0, [(.low 28, 2), (.low 31, 2), (.low 32, 4), (.above, 4), (.below, 5),
      (.gate 0, -3), (.gate 1, -6), (.gate 2, 2), (.gate 3, -1), (.gate 4, -3),
      (.gate 6, -1), (.gate 9, 1), (.gate 12, -1), (.gate 14, -1),
      (.gate 15, -1)]),
    (0, [(.low 23, 1), (.low 29, 2), (.low 31, 1), (.low 32, 1), (.gate 0, -1),
      (.gate 2, 1), (.gate 3, -1), (.gate 19, -2)])]

/-! **The output of sigmoid10.** The output form (`curveAt`) of sigmoid10 is as listed. -/
def sigmoid10Output : Ints.Form :=
  (0, [(.low 22, 1), (.low 27, -30), (.low 28, -8), (.low 29, -18),
    (.low 30, -62), (.low 31, -53), (.low 32, 494), (.above, 547),
    (.below, -506), (.gate 0, -550), (.gate 1, 364), (.gate 2, 155),
    (.gate 3, 167), (.gate 4, 147), (.gate 5, 60), (.gate 6, 59),
    (.gate 7, 28), (.gate 8, 24), (.gate 9, 25), (.gate 10, 3),
    (.gate 11, -12), (.gate 12, 8), (.gate 13, 12), (.gate 14, 8),
    (.gate 15, 1), (.gate 16, -8), (.gate 17, 2), (.gate 18, 3), (.gate 19, 4),
    (.gate 20, 4), (.gate 21, 2), (.gate 22, 6), (.gate 23, 2), (.gate 24, -3),
    (.gate 25, 1), (.gate 26, 1), (.gate 27, 1)])

/-! **Shifted bit curves.** Take a bit curve with $k$ low bits and an output form (`curveAt`). _At shift_ $s$, the curve has $s$ low bits and the offset $2^{s - 1}$, and each plane low $i$ in the gates and the output form is replaced by low $\max(i + s - k, 0)$. -/
def atShift (C : Ints.Curve) (output : Ints.Form) (s : ℕ) :
    Ints.Curve × Ints.Form :=
  let move : Ints.Form → Ints.Form := fun (constant, terms) =>
    (constant, terms.map fun (plane, factor) =>
      (match plane with | .low i => .low (i + s - C.low) | v => v, factor))
  ({ low := s, offset := 2 ^ (s - 1), gates := C.gates.map move },
    move output)

end KL.Eval.Int
