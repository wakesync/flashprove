-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The order of a nest's loops. These are only choices, which Lower/Sum.lean checks. -/
import FV.Op.Sum
namespace FV.Low.Sums
open Op.Sum (At)

abbrev Loop := ℕ × At

/-- Cycles of the Rust's loops: for a term of an inner product, for its reduction, for a term with a prepared factor, for preparing
it, and for any other term. -/
structure Prices where
  (dot reduce scaled prepare plain : Float)
def prices : Base → Prices | .F => ⟨8, 18, 13, 0, 14⟩ | .E => ⟨4.2, 12, 7, 14, 10⟩ | .G => ⟨4.2, 10, 10, 0, 8⟩ | .late _ => ⟨10, 8, 17, 6, 20⟩ | .L => ⟨9, 22, 14, 0, 22⟩

def strides (d : At) : List ℕ := [d.1, d.2.1, d.2.2.1]
/-- What a term loses to the cache in an innermost loop: each far step takes a line of its own, and round strides crowd a few sets.
Past the second cache, each term waits for the memory. -/
def missed (l : Loop) : Float := (strides l.2).foldl (init := 0) fun s d =>
  s + if d < 4 then 0 else if l.1 * (d / 4).gcd 64 ≤ 512 then 0.4 else if l.1 * (d / 4).gcd 1024 ≤ 8192 then 3 else 30

/-- Far steps go outside. The rows are the nearest, or the longest if a block of so many terms to the row would be short. -/
def around (terms : ℕ) (ls : List Loop) : List Loop :=
  let ls := ls.mergeSort fun l m => (strides m.2).foldl max 0 ≤ (strides l.2).foldl max 0
  match ls.getLast? with
  | none => []
  | some last => if 64 ≤ terms * last.1 then ls else let row := ls.foldr (fun l best => if best.1 < l.1 then l else best) last; ls.erase row ++ [row]

structure Order where
  /-- Cycles for a term. -/
  cost : Float
  loops : List Loop
  /-- So many of the last loops are summed over from a list. -/
  inner : ℕ := 0
deriving Inhabited

def order (R : Base) (width : ℕ) (ls : List Loop) : Order :=
  let c := prices R
  let cost (l : Loop) := let n := l.1.toFloat
    missed l + if width = 2 then (if l.2.1 = 0 then 8 else 3) + 8 / n
      else if l.2.1 = 0 then c.dot + (c.reduce + 8) / n else if l.2.2.1 = 0 then c.scaled + (c.prepare + 8) / n else c.plain + 8 / n
  match ls with
  | [] => ⟨0, [], 0⟩
  | l :: rest =>
    let col := rest.foldl (fun best l => if cost l < cost best then l else best) l
    let (summed, kept) := ls.partition (·.2.1 = 0)
    let terms := (summed.map (·.1)).prod; let all := (ls.map (·.1)).prod
    let listed := c.dot + 1 + (c.reduce + 8) / terms.toFloat + (10 * terms + 150 * summed.length + 200).toFloat / all.toFloat
    if 2 < width ∧ 2 ≤ summed.length ∧ ls.any (·.2.2.1 ≠ 0) ∧ terms ≤ 512 ∧ listed < cost col then
      ⟨listed, .replicate (2 - kept.length) (1, 0) ++ around terms kept ++ around 64 summed, summed.length⟩
    else ⟨cost col, around col.1 (ls.erase col) ++ [col], 0⟩
end FV.Low.Sums
