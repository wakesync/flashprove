-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SoftRules.lean: attention's rules under settings (functions/ints/rules.py, weigh and average). -/
import KL.Soft
import KL.CellsRules
namespace KL.Ten.Soft
open Finset Spec Ints
open Nemotron (tok each earlier Axis.tile Axis.key Axis.keyspan)
variable (B : Batch) (i : ℕ) (S : Soft) (H C : List Var) (t : Cell)
def placed : Placed := ⟨S.exp, 0, S.far, 0⟩
def width : ℕ := S.cells.elim S.placed.last (·.width S.far)
/-- The planes that mark the top and later keys. -/
def mark : ℕ := S.cells.elim (S.exp.low + 1) (S.far + ·.size)
def late : ℕ := S.cells.elim (S.exp.low + 2 + S.mask) fun _ => S.far - 1
def argument : Ex := S.cells.elim (S.placed.argument t) (·.argument S.far t)
def stepOf : Ex := S.cells.elim (S.placed.form t S.coarse) (·.stepOf S.far t)
def factorOf : Ex := S.cells.elim (S.placed.form t S.fine) (·.factorOf S.far t)
def entry : List Ex := S.cells.elim (t.plane (S.exp.low + 1) * (pow2 S.exp.low - 1 - t.number 0 S.exp.low) :: S.placed.rules t) (·.rules S.far t)
def direct : Bool := S.cells.any (·.direct)
def half : ℕ := if S.bits = 0 then 15 else S.bits - 1
def signedOf : Ex := if S.bits = 0 then t.number 0 16 - pow2 15 else beyond t 0 S.half
variable [Reach] [Fold]
def scores (score : Ex) : Tab :=
  let t := cell i "scores" (tiled B H)
  let top := Ex.sum B.span (inRow B * ((heads B i H).number 0 S.top - .num S.bound - .num S.ceiling))
  tab t S.width [] ((.num S.ceiling + top - later B * top - score - S.argument t) :: (t.plane S.late - later B) :: S.entry t)
def output : Tab :=
  let t := cell i "o/rest" (tok B (H ++ C))
  tab t S.shift [] [(heads B i H).number (S.top + tieBits B) S.m * held i "mix" t.ixs + pow2 (S.shift - 1) - t.number 0 S.shift - pow2 S.shift * (held i "o/value" t.ixs + 128)]
def marked : Ex := if S.direct then (cell i "scores" (tiled B H)).plane S.mark else held i "at_top" (tiled B H)
/-- H are a head's axes, C those within it, and K those of v. -/
def attention (K : List Var) (score scale : Ex) : Rules :=
  let t := cell i "scores" (tiled B H); let w := heads B i H; let n := S.top + tieBits B; let on key := held i key (tiled B H)
  let total := w.number (n + S.m) S.rest + w.number (n + S.m + S.rest) S.rest + 1; let seen := [Axis.tile B, Axis.keyspan B, Axis.key]
  let o := cell i "o" (tok B (H ++ C))
  .all [(S.scores B i H score).own, (S.output B i H C).own, {
    bits := [(w, n + S.m + S.rest + S.rest), (o, S.half + 1)]
    zero := [on "coarse" - S.stepOf t, on "fine" - S.factorOf t, S.marked B i H - t.plane S.mark, on "P" - on "coarse" * on "fine",
      (inRow B * S.marked B i H).sums [Axis.tile B, Axis.key] - 1 - w.number S.top (tieBits B),
      2 * (triangle B * on "P").sums seen - total,
      (2 * w.number n S.m - .num S.near) * total + 2 * w.number (n + S.m) S.rest - 4 * scale,
      held i "mix" o.ixs - (triangle B * on "P" * held i "v" (earlier B K)).sums seen,
      held i "o/value" o.ixs - (S.signedOf o - 128)] }]
end KL.Ten.Soft
