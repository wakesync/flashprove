-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachJoin.lean: attention of the integer family on dealt requests, and its rules (functions/menu/far.py). -/
import KL.ReachOwn
namespace KL.Reach.Int
open Finset Spec KL.Ints Nemotron Sized
open Llama (pA cA)
open Ten (Soft Join)
attribute [local instance] Reach.far
variable (c : Cells)
def near : Soft := Llama.soft c 35
/-- Far scores have no plane for later keys. -/
def apart : Soft := { near c with far := 35 }
def halving : Join := ⟨22, 5, (List.range 23).map fun e => 2 ^ (22 - e)⟩
def fall : Fall := ⟨(near c).weight, 2 ^ (c.cell + 1), halving⟩
/-- **A head's output.** A row with several segments joins them: past the first chunk those of its own chunk, and in a far layer all. Any other row has the keys of its chunk as one. -/
def attended (far : Bool) (scale : ℤ) (S V : ℕ → ℤ) (t : ℕ) : ℤ :=
  if several far t then let total := (fall c).merged far t S 1; round ((2 * (scale * 2 ^ 27) + total) / (2 * total) * (fall c).merged far t S V) 70
  else (near c).attend scale (S <| 8192 * (t / 8192) + ·) (V <| 8192 * (t / 8192) + ·) (t % 8192)
def past : ℕ := 34 - c.cell
/-- The cells suit the join. -/
def fair : Bool := Llama.suits c ∧ c.marksOctave ∧ (apart c).ok ∧ c.cell ≤ 30 ∧ 14 ≤ c.cell

variable [Shape] [Deal] (i : ℕ)
def ties : ℕ := (8192 * Deal.n - 1).size
abbrev laced (more : List Var := []) : List Ix := tok room ([gA, hA] ++ more)
abbrev parted (more : List Var := []) : List Ix := tok room ([seg, gA, hA] ++ more)
def words : Cell := Ints.cell i "heads" laced
def rowTop : Ex := held i "row_top" laced
/-- The stores beside a table of scores, and its marks. -/
def beside (A : Soft) (t : Cell) (sto : String → Ex) : List Ex := [sto "coarse" - A.stepOf t, sto "fine" - A.factorOf t, sto "P" - sto "coarse" * sto "fine"]
def marks (A : Soft) (t : Cell) : Ex := pow2 14 * t.plane A.mark + t.plane (A.mark - 1)
def segment (t : Cell) (marks top level : Ex) (more : List Ex) : Rules := ⟨topsZero halving (fall c).step (past c) t marks top level ++ more, [(t, topsWidth halving (past c))], []⟩
section
local instance : Fold := folded room
def nearCell : Cell := Ints.cell i "scores" (tiled room [gA, hA])
def nearTable : Tab := let A := near c; let under := (triangle room * (keyPart * held i "near/top" parted)).sums [room.span, Axis.keyspan room, seg]
  tab (nearCell i) A.width [] ([under - later room * under - scoreOf room i - (A.argument (nearCell i) - .num A.ceiling * (nearCell i).plane A.late), (nearCell i).plane A.late - later room] ++ A.entry (nearCell i))
def nearTops : Cell := Ints.cell i "near/tops" parted
/-- A sum over the keys of a segment. -/
def inPart (x : Ex) : Ex := (triangle room * (keyPart * x)).sums [Axis.tile room, Axis.keyspan room, Axis.key]
def nearRules : Rules := let sto key := held i key (tiled room [gA, hA]); let t := nearTops i
  ⟨topsSeen halving (fall c).step (past c) t (inPart (marks (near c) (nearCell i))) (rowTop i) (held i "near/top" parted) rowSees ++ (beside (near c) (nearCell i) sto ++
    [held i "near/total" parted - inPart (sto "P"), held i "near/mix" (parted [pA, cA]) - inPart (sto "P" * held i "v" (earlier room [hA, pA, cA]))]), [(t, topsWidth halving (past c))], []⟩
end
section
variable (l : ℕ)
/-- In a far piece the slot counts the segment. -/
abbrev square : List Ix := each [room.card, room.slot, room.span, fold, pos, gA, hA, Axis.key]
def copy (key : String) : Ex := held (farLayer i l) ("far/" ++ key) (each [room.card, room.slot, fold, Axis.key, hA, pA, cA])
def farCell : Cell := Ints.cell (farLayer i l) "far/scores" square
def farScore : Ex := wordOf i "words/boost" * (asked l (held i "q" (laced [pA, cA])) * copy i l "k").sums [pA, cA]
def farTable : Tab := let A := apart c; tab (farCell i l) A.width [] ((held (farLayer i l) "far/top" laced - farScore i l - A.argument (farCell i l)) :: A.entry (farCell i l))
def farTops : Cell := Ints.cell (farLayer i l) "far/tops" laced
def farRules : Rules := let j := farLayer i l; let sto key := held j ("far/" ++ key) square
  .all [(farTable c i l).own, segment c (farTops i l) ((marks (apart c) (farCell i l)).sums [fold, Axis.key]) (asked l (rowTop i)) (held j "far/top" laced) (beside (apart c) (farCell i l) sto ++
    [held j "far/total" laced - (sto "P").sums [fold, Axis.key], held j "far/mix" (laced [pA, cA]) - (sto "P" * copy i l "v").sums [fold, Axis.key]] ++
    ["k", "v"].map fun key => copy i l key - fetched l ⟨.cell, i, key⟩ [hA, pA, cA])]
end
def factor : Ex := pow2 5 - 31 * (switch i "far" * late + (1 - switch i "far") * rowBeyond)
def joinedOf (key : String) (more : List Var) : Ex :=
  gathered (switch i "far") (.sum seg (weighed halving (nearTops i) * held i ("near/" ++ key) (parted more))) fun l => weighed halving (farTops i l) * held (farLayer i l) ("far/" ++ key) (laced more)
def outputTable : Tab := let t := Ints.cell i "o/rest" (laced [pA, cA])
  tab t 70 [] [factor i * (words i).number (35 + ties) 27 * held i "mix" t.ixs + pow2 69 - t.number 0 70 - pow2 70 * (held i "o/value" t.ixs + 128)]
def rowRules : Rules := let w := words i; let n := 35 + ties; let whole := w.number (n + 27) 64 + w.number (n + 27 + 64) 64 + 1; let o := Ints.cell i "o" (laced [pA, cA])
  { bits := [(w, n + 27 + 64 + 64), (o, 16)]
    zero := [gathered (switch i "far") (.sum seg (atTop halving (past c) (nearTops i))) (fun l => atTop halving (past c) (farTops i l)) - 1 - w.number 35 ties, 2 * (factor i * joinedOf i "total" []) - whole,
      (2 * w.number n 27 - 1) * whole + 2 * w.number (n + 27) 64 - 4 * (pow2 27 * weight i "words/o" (each [gA, hA])), held i "mix" o.ixs - joinedOf i "mix" [pA, cA],
      held i "o/value" o.ixs - (o.number 0 16 - pow2 15 - 128), rowTop i - (w.number 0 35 - .num (near c).bound)] }
def attends : Rules := .all [(nearTable c i).own, (outputTable i).own, nearRules c i, rowRules c i]
def farAll : Rules := .all ((List.range Deal.pieces).map (farRules c i))
/-- The world holds what the row (a, s, r) of a head reads, up to the row last of its request. -/
def Rows (W : World) (a s r g h p d last : ℕ) (S V : ℕ → ℤ) : Prop := Each (Deal.request a) (last + 1) fun b x k t =>
  (word (W.weights i) "words/boost" * ∑ p ∈ range 2, ∑ d ∈ range 64, W ⟨.cell, i, "q"⟩ [a, s, r, g, h, p, d] * W ⟨.cell, i, "k"⟩ [b, x, k, h, p, d] = S t ∧ |S t| ≤ 2 ^ 126) ∧ W ⟨.cell, i, "v"⟩ [b, x, k, h, p, d] = V t ∧ |V t| ≤ 2 ^ 15

variable {c}
omit [Shape] [Deal]
theorem fair_ok (f : fair c) : ((near c).ok ∧ (near c).full c.most) ∧ (fall c).Ok (near c).least c.most ∧ c.most ≤ 8355711 ∧ past c ≤ 20 := by
  obtain ⟨s, -, -, k, k'⟩ := of_decide_eq_true f; obtain ⟨a, b, -⟩ := of_decide_eq_true s
  have o := a 35 (.head _); have u := (of_decide_eq_true o.2).2
  exact ⟨o, ⟨⟨two_pow_pos _, two_pow_le (by omega)⟩, fun x h => (Soft.weight_range o.1 o.2 h).1, (Soft.weight_range o.1 o.2 le_rfl).2 rfl, ⟨u.2.2.1, u.2.2.2.2.1⟩, by show 22 ≤ 22 ∧ 5 ≤ 8 ∧ halving.weight 0 = 2 ^ 22 ∧ halving.weights.length ≤ 32 ∧ ∀ x ∈ halving.weights, 0 ≤ x ∧ x ≤ 2 ^ 22; decide⟩, b, by unfold past; omega⟩
/-- One form for all rows. -/
theorem attended_eq (f : fair c) (far σ S V t) : let x : ℤ := if several far t then 1 else 32; let total := x * (fall c).merged far t S 1
    attended c far σ S V t = round ((2 * (σ * 2 ^ 27) + 1 * total) / (2 * total) * (x * (fall c).merged far t S V)) 70 := by
  intro x total
  by_cases h : several far t
  · simp only [attended, total, x, if_pos h, one_mul]
  have a (V) := Fall.merged_alone (S := S) (V := V) (fair_ok f).2.1 h
  simp only [attended, total, x, if_neg h, a, show (fall c).join.live = 22 from rfl, ← mul_assoc, show (32 : ℤ) * 2 ^ 22 = 2 ^ 27 by norm_num, Pi.one_apply, mul_one]
  rw [mul_assoc 1, mul_assoc 2, mul_assoc 2, mul_assoc]
  exact (Every.finer_out (k := 43) (E := 27) (by omega)).symm
end KL.Reach.Int
