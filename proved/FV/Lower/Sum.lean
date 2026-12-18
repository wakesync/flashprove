-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Constants, and jobs that are ready to be nested loops. -/
import FV.Lower.Job
import FV.Lower.SumOrder
namespace FV.Low
open KL (Var)

/-- Op.Late.limbs of a table modulo p. -/
def limbs (q table : Reg) (rows stride n : ℕ) : M Reg := emit .late 5 [q, table] [rows, stride, n]
/-- A table of words under 2 ^ 128. -/
def const (R : Base) (words : List ℕ) : M Reg :=
  emitIn R .sum 0 0 [] (words.flatMap fun n => [n % 2 ^ 64, n / 2 ^ 64])

namespace Sums
open Op.Sum (At Nest)

/-- Places and strides that may be negative. -/
abbrev Signed := ℤ × ℤ × ℤ × ℤ
def Signed.natural (p : Signed) : Bool := 0 ≤ p.1 && 0 ≤ p.2.1 && 0 ≤ p.2.2.1 && 0 ≤ p.2.2.2
def Signed.toAt (p : Signed) : At := (p.1.toNat, p.2.1.toNat, p.2.2.1.toNat, p.2.2.2.toNat)

/-- A job's factors, as a nest reads them. -/
structure Reads where
  (args : List Reg) (step mask : ℕ) (a b g : Lin)
def reads : List Fac → Option Reads
  | [⟨.table r _, [a]⟩] => some ⟨[r], 0, 0, a, ⟨0, []⟩, ⟨0, []⟩⟩
  | [⟨.table r _, [a]⟩, ⟨.table s _, [b]⟩] => some ⟨[r, s], 0, 0, a, b, ⟨0, []⟩⟩
  | [⟨.table r _, [a]⟩, ⟨.gather s bytes step size, [b, g]⟩] => if size = 2 ^ size.log2 then some ⟨[r, s, bytes], step, size - 1, a, b, g⟩ else none
  | _ => none

/-- Nests without negative strides: a loop is reversed if that will do, and otherwise unrolled. -/
def forwards : List (ℕ × Signed) → Signed → List (Signed × List (ℕ × Signed))
  | [], p => [(p, [])]
  | l :: ls, p =>
    if l.2.natural then (forwards ls p).map fun q => (q.1, l :: q.2)
    else if (-l.2).natural then (forwards ls (p + (l.1 - 1) • l.2)).map fun q => (q.1, (l.1, -l.2) :: q.2)
    else (List.range l.1).flatMap fun i => forwards ls (p + i • l.2)

/-- Makes l one loop with another that it goes on from, if there is one. -/
def fuse (l : Loop) : List Loop → List Loop
  | [] => [l]
  | m :: ms => if l.2 = m.1 • m.2 then (l.1 * m.1, m.2) :: ms else m :: fuse l ms
def fused (ls : List Loop) : List Loop := let far (l : Loop) := l.2.1 + l.2.2.1 + l.2.2.2.1 + l.2.2.2.2
  let key (l : Loop) := [far l, l.2.1, l.2.2.1, l.2.2.2.1, l.1]
  ((ls.filter (·.1 ≠ 1)).mergeSort fun l m => (compare (key m) (key l)).isLE).foldr fuse []

/-- A nest with its arguments. -/
structure Ready where
  (args : List Reg) (nest : Nest) (inner : ℕ) (cost : Float)

def arranged (R : Base) (x : Reads) (q : Signed × List (ℕ × Signed)) : M Ready := do
  need (q.1.natural ∧ ∀ l ∈ q.2, l.2.natural) "nests: a negative index"
  let ls := fused (q.2.map fun l => (l.1, l.2.toAt))
  let o := order R (x.args.length + 1) ls
  need ((o.loops.filter (·.1 ≠ 1)).isPerm ls) "nests: not the same loops"
  pure ⟨x.args, ⟨x.args.length + 1, x.step, x.mask, q.1.toAt, o.loops⟩, o.inner, o.cost⟩

def inOrder (R : Base) (j : Job) : M (List Ready) := do
  let x ← found (reads j.fs) s!"nests: not one or two tables: {j}"
  let out := j.out.headD default
  need (j.coef = 1 ∧ j.out = [out] ∧ j.vars.Nodup) s!"nests: not ready: {j}"
  let loops : List (ℕ × Signed) := j.vars.map fun v => (v.top + 1, out.weight v, x.a.weight v, x.b.weight v, x.g.weight v)
  need (((loops.filter fun l => !l.2.natural && !(-l.2).natural).map (·.1)).prod ≤ 65536) s!"nests: strides of both signs: {j}"
  let zero : KL.Env := fun _ => 0
  (forwards loops (out.val zero, x.a.val zero, x.b.val zero, x.g.val zero)).mapM (arranged R x)

def isGather (f : Fac) : Bool := f.kind matches .gather ..
/-- A gather comes second. Of two tables, the one that stays along the innermost loop should be the first. -/
def ready (R : Base) (j : Job) : M (List Ready) := match j.fs with
  | [f] => if isGather f then const R [1] >>= fun one => inOrder R { j with fs := [.table one ⟨0, []⟩, f] } else inOrder R j
  | [f, g] =>
    if isGather f then inOrder R { j with fs := [g, f] } else if isGather g ∨ j.vars = [] then inOrder R j else do
      let x ← inOrder R j
      let y ← inOrder R { j with fs := [g, f] }
      let cost (l : List Ready) : Float := l.head?.elim 0 (·.cost)
      pure (if cost y < cost x then y else x)
  | _ => inOrder R j

/-- The nest so many times, each a step further. -/
def Ready.times (x : Ready) (l : Loop) : Ready := if l.1 = 1 then x else { x with nest := { x.nest with loops := l :: x.nest.loops } }
def roll (x : Ready) : List (Ready × Loop) → List (Ready × Loop)
  | [] => [(x, 1, 0)]
  | (y, n, d) :: l => let e := y.nest.first - x.nest.first
    if y.args = x.args ∧ (n = 1 ∨ d = e) ∧ y.nest = { x.nest with first := x.nest.first + e } then (x, n + 1, e) :: l else (x, 1, 0) :: (y, n, d) :: l
/-- Nests that differ by equal steps become one. -/
def rolled (l : List Ready) : List Ready :=
  let key (x : Ready) := x.args ++ x.nest.loops.map (·.1) ++ [x.nest.first.1, x.nest.first.2.1]
  ((l.mergeSort (key · ≤ key ·)).foldr roll []).map fun q => q.1.times q.2

def Ready.words (x : Ready) : List ℕ :=
  let n := x.nest; let put (p : At) := [p.1, p.2.1, p.2.2.1, p.2.2.2].take n.width
  (n.width - 2 + 4 * n.loops.length + 256 * x.inner) :: (if 3 < n.width then [n.step, n.mask] else []) ++ put n.first ++ n.loops.flatMap fun l => l.1 :: put l.2
end Sums

/-- One instruction, with a nest for each job. A job has the coefficient 1, one index, and one or two factors, of which one may be a
gather whose size is a power of two, and the others are tables. With no jobs it gives zeros. The names and the order of a job's
variables make no difference to the instruction. -/
def nests (R : Base) (size : ℕ) (js : List Job) : M Reg := do
  let all := Sums.rolled (Sums.rolled (← js.mapM (Sums.ready R)).flatten)
  let words := size :: all.length :: all.flatMap (·.words)
  need (Op.Sum.nestsOf words = all.map (·.nest)) s!"nests: too many loops, or too large a step or size: {js.take 3}"
  emitIn R .sum 2 1 (all.flatMap (·.args)) words
end FV.Low
