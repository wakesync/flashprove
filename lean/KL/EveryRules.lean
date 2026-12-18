-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryRules.lean: the rules of attention by chunks, as functions/planes/whole.py builds them. -/
import KL.EveryTiles
namespace KL.Every
open Finset Spec Ints
open Nemotron (tok each earlier Axis.key Axis.keyspan)
open Llama (pA cA)
open Ten (Dims gA hA)
open Ten (Soft Join)

/-- A layer's attention in a room. A row reads the segments of its run, or without a join its own; the segments that the site skips are read as one. seam is far for pairs of segments; past and ties are widths. -/
structure Device where
  soft : Soft
  boost : ℤ
  join : Option Join
  (run seam past ties : ℕ)
namespace Device
variable (D : Device)
def curve (own : Bool) : Soft := if own then D.soft else { D.soft with far := D.seam }
/-- The first segment of the row's run. -/
def opening (n t : ℕ) : ℕ := D.run * (t / n / D.run)
def attend (skip n t : ℕ) : ℤ → (ℕ → ℤ) → (ℕ → ℤ) → ℤ := if t < n * skip then inside D.soft (n * skip) t else D.join.elim (inside D.soft n t) (since D.soft · (n * D.opening n t) n t)
/-- The device of the first piece. -/
def plain : Device := { D with join := none, run := 1 }
def live : ℕ := D.join.elim 0 (·.live)
/-- The bits that scale and shift gain. -/
def more : ℕ := D.join.elim 0 fun J => J.live + J.finer
variable [Dims] (Z : Site) (i : ℕ)
abbrev Q : List Ix := tok Z.B [gA, hA, pA, cA]
def words : Cell := heads Z.B i [gA, hA]
def rowTop : Ex := (words Z i).number 0 D.soft.top - .num D.soft.bound

/-! ## Piece k -/
section
variable (k : ℕ) (q : Piece)
abbrev tiled : List Ix := each [Z.B.card, Z.B.slot, q.entry, Z.tile q.own, pos, gA, hA, Axis.key]
abbrev lined (more : List Var := []) : List Ix := each ([Z.B.card, Z.B.slot, q.entry, Z.row, pos, gA, hA] ++ more)
def toRows (x : Ex) : Ex := .sum Z.B.span (Z.rows q * x)
def fromRows (x : Ex) : Ex := (Z.rows q * x).sums [q.entry, Z.row]
def ofKeys (key : String) : Ex := .sum (Axis.keyspan Z.B) (Z.columns q * held i key (earlier Z.B [hA, pA, cA]))
def onTile (key : String) : Ex := held (i.pair k) key (tiled Z q)
def onLine (key : String) : Ex := held (i.pair k) key (lined Z q)
def score : Ex := .num D.boost * (Z.both q.own * toRows Z q (held i "q" (Q Z)) * ofKeys Z i q "k").sums [Z.row, Z.column, pA, cA]
/-- The gaps are counted from it. -/
def level : Ex := if D.join.isSome then onLine Z i k q "piece/top" else toRows Z q (held i "row_top" (words Z i).ixs)
def table : Cell := cell (i.pair k) "piece/scores" (tiled Z q)
def scores : Tab := let A := D.curve q.own; let t := table Z i k q; let top x := Ex.sum Z.row (Z.inRow q.own * x); let under := top (D.level Z i k q - .num A.ceiling)
  tab t A.width [] ((if q.own then [.num A.ceiling + under - Z.later * under - D.score Z i q - A.argument t, t.plane A.late - Z.later] else [top (D.level Z i k q) - D.score Z i q - A.argument t]) ++ A.entry t)
def marked : Ex := let A := D.curve q.own; if A.direct then (table Z i k q).plane A.mark else onTile Z i k q "piece/at_top"
/-- The code's last plane, which is set within an octave. -/
def close : Ex := (table Z i k q).plane ((D.curve q.own).mark - 1)
def laid : Rules := let A := D.curve q.own; let t := table Z i k q; let on := onTile Z i k q
  .all [(D.scores Z i k q).own, {zero := [on "piece/coarse" - A.stepOf t, on "piece/fine" - A.factorOf t, D.marked Z i k q - t.plane A.mark, on "piece/P" - on "piece/coarse" * on "piece/fine"]}]
/-- Sums over the keys of a row in its entry. -/
def count (x : Ex) : Ex := (Z.inRow q.own * x).sums [Z.tile q.own, Axis.key]
def total : Ex := count Z q (onTile Z i k q "piece/P")
def mix : Ex := (Z.both q.own * onTile Z i k q "piece/P" * ofKeys Z i q "v").sums [Z.tile q.own, Z.column, Axis.key]
variable (J : Join)
/-- The fields: the octaves as a one-hot, dead, over, the keys at the level, and one less than those within an octave. -/
def tops : Cell := cell (i.pair k) "piece/tops" (lined Z q)
def atTop : Ex := (tops Z i k q).number (J.weights.length + 1 + D.past) (32 * Z.spans).size
def share : Ex := .upTo J.weights.length fun e => .num (J.weight e) * (tops Z i k q).plane e
/-- The sum of the planes up to n. -/
def oneOf (t : Cell) (n : ℕ) : Ex := .sum ⟨n, 93⟩ (.leaf t.table (.on [⟨n, 93⟩] :: t.ixs))
theorem val_oneOf {W e n} : (oneOf (tops Z i k q) n).val W e = ∑ j ∈ range (n + 1), (tops Z i k q).bits W e j := by simp [oneOf, tops, Cell.bits, cell, planes]
def joining : Rules := let t := tops Z i k q; let n := J.weights.length; let a := (32 * Z.spans).size; let b := a - 1; let past := t.number (n + 1) D.past
  { bits := [(t, n + 1 + D.past + a + b)]
    zero := [count Z q (pow2 a * D.marked Z i k q + D.close Z i k q) - (pow2 a * D.atTop Z i k q J + 1 + t.number (n + 1 + D.past + a) b), D.atTop Z i k q J * (1 - t.plane 0), past * (1 - t.plane n),
      oneOf t n - 1, onLine Z i k q "piece/top" - (toRows Z q (held i "row_top" (words Z i).ixs) - .num D.soft.octave * (.upTo (n + 1) (fun e => .num e * t.plane e) + past)),
      onLine Z i k q "piece/total" - total Z i k q, held (i.pair k) "piece/mix" (lined Z q [pA, cA]) - mix Z i k q] }
end

/-! ## The row -/
def factor : Ex := D.join.elim 1 (Z.coarser D.run ·.finer)
def output : Tab := let t := cell i "o/rest" (Q Z); let n := D.soft.shift + D.more
  tab t n [] [D.factor Z * (words Z i).number (D.soft.top + D.ties) D.soft.m * held i "mix" t.ixs + pow2 (n - 1) - t.number 0 n - pow2 n * (held i "o/value" t.ixs + 128)]
variable (pieces : List Piece)
def gathered (f : ℕ → Piece → Ex) : Ex := .total (pieces.zipIdx.map fun q => fromRows Z q.1 (f q.2 q.1))
/-- The first piece comes last. -/
def leading {α} (f : Device → Site → ℕ → Piece → α) : List α := if Z.skip = 0 then [] else [f D.plain Z.lead pieces.length .lead]
/-- With what it adds, so many times. -/
def plus (x : Ex) (times : ℕ) (f : Device → Site → ℕ → Piece → Ex) : Ex := if Z.skip = 0 then x else x + pow2 times * fromRows Z.lead .lead (f D.plain Z.lead pieces.length .lead)
def data : Data := Z.data pieces ++ (D.leading Z pieces fun _ Z _ q => Z.data [q]).flatten
def tabs : List Tab := D.output Z i :: pieces.zipIdx.map (fun q => D.scores Z i q.2 q.1) ++ D.leading Z pieces (·.scores · i · ·)
/-- From q, k and v to o. The scale has its further bits. -/
def attention (scale : Ex) : Rules :=
  let A := D.soft; let w := words Z i; let n := A.top + D.ties; let whole := w.number (n + A.m) A.rest + w.number (n + A.m + A.rest) A.rest + 1; let o := cell i "o" (Q Z)
  .all ({
    bits := [(w, n + A.m + A.rest + A.rest), (o, A.half + 1)]
    zero := [D.plus Z pieces (gathered Z pieces fun k q => D.join.elim (count Z q (D.marked Z i k q)) (D.atTop Z i k q)) 0 (fun D Z k q => count Z q (D.marked Z i k q)) - 1 - w.number A.top D.ties,
      2 * (D.factor Z * D.plus Z pieces (gathered Z pieces fun k q => D.join.elim (total Z i k q) (share Z i k q · * onLine Z i k q "piece/total")) D.live fun _ Z => total Z i) - whole,
      (2 * w.number n A.m - .num A.near) * whole + 2 * w.number (n + A.m) A.rest - 4 * scale,
      held i "mix" o.ixs - D.plus Z pieces (gathered Z pieces fun k q => D.join.elim (mix Z i k q) (share Z i k q · * held (i.pair k) "piece/mix" (lined Z q [pA, cA]))) D.live fun _ Z => mix Z i,
      held i "o/value" o.ixs - (A.signedOf o - 128), held i "o/back" o.ixs - (A.signedOf o - 128), held i "row_top" w.ixs - D.rowTop Z i] } ::
    (D.output Z i).own :: pieces.zipIdx.map (fun q => .all [D.laid Z i q.2 q.1, D.join.elim {} (D.joining Z i q.2 q.1)]) ++ D.leading Z pieces (·.laid · i · ·))

/-! ## Checks -/
/-- The last plane of the code is set just on the first two units. -/
def _root_.KL.Ints.Cells.marksOctave (c : Cells) : Bool := 0 < c.size ∧ 2 ≤ c.units.length ∧ ∀ u ∈ c.units.zipIdx, u.1.1.testBit (c.size - 1) = decide (u.2 < 2)
/-- No rule wraps. m and rest are checked apart, as they may be wider than in KL/SoftAttend. -/
def ok : Bool := let A := D.soft; ((∀ own, ({ D.curve own with m := 0, rest := 0 } : Soft).ok) ∧ D.ties ≤ 20 ∧ A.m ≤ 40 ∧ A.rest ≤ 80 ∧ (D.join.isSome ∨ D.run = 1)) ∧
  ∀ J ∈ D.join, (J.live ≤ 22 ∧ J.finer ≤ 8 ∧ D.past ≤ 20 ∧ J.weight 0 = 2 ^ J.live ∧ J.weights.length ≤ 32 ∧ ∀ x ∈ J.weights, 0 ≤ x ∧ x ≤ 2 ^ J.live) ∧ A.cells.any fun c => c.marksOctave ∧ 0 ≤ c.step 0 * c.factor 0 ∧ ∀ x ∈ c.weights, 0 ≤ x
/-- The pieces are those of all rows after the first segments, which have a site. -/
structure Covers : Prop where
  cover : Z.Cover D.run pieces
  skip : Z.first = false ∧ (D.join.isSome ∨ Z.skip = 0)
  lead : Z.skip ≠ 0 → Z.lead.Cover 1 [.lead]
  more : Z.skip < Z.chunks
end Device
/-- The world holds what row t of a head reads. -/
structure Rows (W : World) (boost : ℤ) (i a s t g h : ℕ) (S : ℕ → ℤ) (V : ℕ → ℕ → ℕ → ℤ) (last : ℕ := t) : Prop where
  score : ∀ r ≤ last, boost * ∑ p ∈ range 2, ∑ c ∈ range 64, W ⟨.cell, i, "q"⟩ [a, s, t, g, h, p, c] * W ⟨.cell, i, "k"⟩ [a, s, r, h, p, c] = S r ∧ |S r| ≤ 2 ^ 126
  value : ∀ r ≤ last, ∀ p < 2, ∀ c < 64, W ⟨.cell, i, "v"⟩ [a, s, r, h, p, c] = V r p c ∧ |V r p c| ≤ 2 ^ 15
end KL.Every
