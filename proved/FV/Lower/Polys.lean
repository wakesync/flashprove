-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The single entries among the jobs' factors are multiplied by one instruction, and jobs that differ only in these become one. -/
import FV.Lower.Contract
namespace FV.Low
namespace Polys

/-- A register and a place. -/
abbrev Cell := Reg × ℕ
/-- Cells, and perhaps the place of an earlier entry of the table that is being made. -/
abbrev Product := List Cell × Option ℕ
def words (args : List Reg) (m : Product) : List ℕ := m.1.map (fun c => args.idxOf c.1 + 16384 * c.2) ++ m.2.toList.map (16383 + 16384 * ·)
/-- All cells of a product whose earlier entries have these. -/
def cells (earlier : Array (List Cell)) (m : Product) : Option (List Cell) := m.2.elim m.1 (earlier[·]?.map (m.1 ++ ·))

/-- Only a choice. The ends that products have in common become entries. -/
def shared (all : List (List Cell)) : List Product × (List Cell → Product) := Id.run do
  let mut (met, places, ends) := (({} : Std.HashMap (List Cell) ℕ), ({} : Std.HashMap (List Cell) ℕ), (#[] : Array Product))
  for m in all do
    for l in m.tails do met := met.alter l fun n => some (n.getD 0 + 1)
  let parted (places : Std.HashMap (List Cell) ℕ) (m : List Cell) : Product := (m.tails.zipIdx.findSome? fun q => places[q.1]?.map fun k => (m.take q.2, some k)).getD (m, none)
  for m in all do
    for (l, longer) in (m.tails.zip (0 :: m.tails.map (met.getD · 0))).reverse do
      if 1 < l.length ∧ max 1 longer < met.getD l 0 ∧ l ∉ places then (ends, places) := (ends.push (parted places l), places.insert l ends.size)
  return (ends.toList, parted places)

/-- A register and a place, from which on entry i is the sum of the products in list i. The commonest cells go last. -/
def table (R : Base) (sums : List (List (List Cell))) : M Cell := do
  let met := sums.flatten.flatten.foldl (fun (m : Std.HashMap Cell ℕ) c => m.insert c (m.getD c 0 + 1)) {}
  let key (c : Cell) := [met.getD c 0, c.1, c.2]
  let sums := sums.map (·.map (·.mergeSort (key · ≤ key ·)))
  let parts := shared sums.flatten
  let earlier ← found (parts.1.foldlM (fun a m => (cells a m).map a.push) #[]) "an entry is read too early"
  let all := parts.1.map ([·]) ++ sums.map (·.map parts.2)
  let args := ((all.flatten.flatMap (·.1)).map (·.1)).eraseDups
  need (args.length < 16384 ∧ ∀ m ∈ sums.flatten, cells earlier (parts.2 m) = some m) "too many single entries"
  (·, earlier.size) <$> emitIn R .sum 4 9 args (all.flatMap fun sum => sum.flatMap (fun m => (words args m).map (· + 2) ++ [0]) ++ [1])

def factor (c : Cell) : Fac := .table c.1 ⟨c.2, []⟩
/-- The single entries, and the other factors. -/
def parted : List Fac → List Cell × List Fac
  | [] => ([], [])
  | f :: fs => let q := parted fs; match f with | ⟨.table r _, [⟨c, []⟩]⟩ => ((r, c.toNat) :: q.1, q.2) | _ => (q.1, f :: q.2)
def sameKind : Kind → Kind → Bool
  | .table r a, .table s b => r = s ∧ a = b
  | .eq a, .eq b => a = b
  | .power r m, .power s n => r = s ∧ m = n
  | _, _ => false
def sameFactors : List Fac → List Fac → Bool
  | [], [] => true
  | f :: fs, g :: gs => sameKind f.kind g.kind && f.args = g.args && sameFactors fs gs
  | _, _ => false
def same (j k : Job) : Bool := j.out = k.out && sameFactors j.fs k.fs && j.vars = k.vars && j.coef = k.coef

/-- A job, times a sum of products with coefficients. -/
abbrev Group := Job × List (ℤ × List Cell)
/-- It looks at the newest groups only. -/
def enter (j : Job) (m : ℤ × List Cell) : (fuel : ℕ) → List Group → Option (List Group)
  | fuel + 1, g :: gs => if same j g.1 then some ((g.1, m :: g.2) :: gs) else (enter j m fuel gs).map (g :: ·)
  | _, _ => none
def add (j : Job) (gs : List Group) : List Group :=
  let q := parted j.fs; let rest : Job := ⟨1, j.vars, j.out, q.2⟩
  (enter rest (j.coef, q.1) 200 gs).getD ((rest, [(j.coef, q.1)]) :: gs)

def times (j : Job) (c : ℤ) (cells : List Cell) : Job := ⟨c * j.coef, j.vars, j.out, cells.map factor ++ j.fs⟩
def cellsOf (R : Base) (m : ℤ × List Cell) : M (List Cell) :=
  if Contract.word R m.1 = 1 then pure m.2 else (fun r => (r, 0) :: m.2) <$> Contract.constant m.1 R
/-- Only a choice. -/
def worth (R : Base) (g : Group) : Bool := match g.2 with
  | [m] => Contract.word R m.1 ≠ 0 && 2 ≤ m.2.length + if Contract.word R m.1 = 1 then 0 else 1
  | _ => true
end Polys

open Polys in
def gathered (R : Base) (js : List Job) : M (List Job) :=
  let groups := js.foldr add []; let heavy := groups.filter (worth R)
  if heavy.isEmpty then pure js else tryCatch (do
    let r ← table R (← heavy.mapM (·.2.mapM (cellsOf R)))
    pure (heavy.zipIdx.map (fun q => times q.1.1 1 [(r.1, r.2 + q.2)]) ++ (groups.filter (!worth R ·)).flatMap fun g => g.2.map fun m => times g.1 m.1 m.2))
    fun _ => pure js
end FV.Low
