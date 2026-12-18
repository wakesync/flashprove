-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The forms that stand for the rows of a coded table. -/
import Direct.World
import Protocol.BinaryLayout
noncomputable section
namespace Readable.Direct
open Finset
def Form.of (f : Form) (width : ℕ) (x : ℕ → F) : F := ∑ p ∈ range width, ((f.coef p).num : F) * x p
/-- A column of forms, from the column x of planes. -/
def formsAt (forms : List Form) (slots width : ℕ) (x : ℕ → F) (row : ℕ) : F := if forms = [] then x row else
  if row < slots * forms.length then Form.of forms[row % forms.length]! width fun p => x (width * (row / forms.length) + p) else 0
/-- A table of forms with so many rows, from the table v of planes. -/
def coding (forms : List Form) (slots width planeRows rows : ℕ) (v : Values) : Values := if forms = [] then v else fun l =>
  formsAt forms slots width (fun r => v [l[0]!, l[1]!, l[2]!, planeRows * (l[3]! / rows) + r, l[4]!]) (l[3]! % rows)
theorem coding_at {forms slots width planeRows rows v card j1 a j2 row lane} (lt : row < rows) (e : forms = [] → planeRows = rows) :
    coding forms slots width planeRows rows v [card, j1, a, rows * j2 + row, lane] =
      formsAt forms slots width (v [card, j1, a, planeRows * j2 + ·, lane]) row := by
  unfold coding; split
  · simp [formsAt, *]
  · simp [Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
def _root_.Readable.Hashed.of (t : Hashed) : Values → Values := coding t.coded t.slots t.width t.planeRows t.rows
end Readable.Direct
