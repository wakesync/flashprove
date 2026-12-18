-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Bits and one-hots of bytes. A one-hot becomes a gather, and a sum of gathers along a row of bytes becomes picks.
   A sum along a row of bits becomes weigh, and other bits are spread into a table. -/
import FV.Lower.Contract
import FV.Lower.Solve
namespace FV.Low
open KL (Var)
namespace Bits

/-- The entries that the mask takes, and the others. -/
def divide {α : Type} : List Bool → List α → List α × List α
  | b :: mask, a :: l => let q := divide mask l; if b then (a :: q.1, q.2) else (q.1, a :: q.2)
  | _, l => ([], l)
/-- They have the same values. -/
abbrev Same (a b : Lin) : Prop := (a.add b (-1)).lo = 0 ∧ (a.add b (-1)).hi = 0

/-- Rows of bytes, of which a factor reads the one with the number index. -/
structure Rows where
  (first stride count : ℕ) (index : Lin)
/-- The row's first byte. -/
def Rows.start (r : Rows) : Lin := Lin.add ⟨r.first, []⟩ r.index r.stride
abbrev Rows.Fit (r : Rows) (gone : List Var) : Prop := 0 ≤ r.index.lo ∧ r.index.hi < r.count ∧ ∀ v ∈ r.index.vars, v ∉ gone

/-! ## The rules. In each, the job's factors are the one in question, then on and off. -/

/-- The sum over y of [y = digit] * table[a] is one entry of the table. -/
def lookup (j : Job) (bytes size : ℕ) (row value : Lin) (y : Var) (r : Reg) (a : Lin) (off : List Fac) : M Job := do
  need (Same value (.var y) ∧ y.top + 1 = size ∧ y ∉ row.vars ∧ 0 ≤ a.weight y ∧ 0 ≤ (a.without y).lo) s!"lookup: {j}"
  j.summed [y] [⟨.gather r bytes (a.weight y).toNat size, [a.without y, row]⟩] off

/-- The same for any value and factors, whose product is first laid as a table [others, value]. -/
def gathered (R : Base) (j : Job) (bytes size : ℕ) (row value : Lin) (gone others : List Var) (on off : List Fac) : M Job := do
  need (0 < size ∧ 0 ≤ value.lo ∧ ∀ v ∈ row.vars, v ∉ gone) s!"gathered: {j}"
  let r ← scattered R on gone others value size
  j.summed gone [⟨.gather r bytes 1 size, [Lin.add ⟨0, []⟩ (.radix others) size, row]⟩] off

/-- A gather, summed over the bytes v of a row. -/
def picked (R : Base) (j : Job) (r bytes step size : ℕ) (x row : Lin) (v : Var) (start : ℕ) (rows : Rows) (off : List Fac) : M Job := do
  need ((R matches .F | .late _) ∧ step = 1 ∧ Same x (.var v size start) ∧ Same row (rows.start.add (.var v)) ∧ rows.Fit [v]) s!"picked: {j}"
  let sums ← emitIn R .bits 1 10 [bytes, r] [rows.first, rows.stride, rows.count, v.top + 1, size, start]
  j.summed [v] [.table sums rows.index] off

/-- Bit low of a row of len bytes, times the factors on, summed over gone. -/
def weigh (j : Job) (bytes : Reg) (a low : Lin) (len : ℕ) (gone : List Var) (rows : Rows) (on off : List Fac) : M Job := do
  need (Same a (low.add rows.start 8) ∧ 0 ≤ low.lo ∧ low.hi < (8 * len : ℕ) ∧ rows.Fit gone) s!"weigh: {j}"
  let weights ← scattered .F on gone [] low (8 * len)
  let sums ← emit .bits 0 [bytes, weights] [rows.first, rows.stride, rows.count, len]
  j.summed gone [.table sums rows.index] off

/-- The bits that a reaches, as a table. -/
def spread (R : Base) (j : Job) (bytes : Reg) (a : Lin) (off : List Fac) : M Job := do
  need (0 ≤ a.lo) s!"spread: {j}"
  let r ← emitIn R .bits 2 4 [bytes] [a.lo.toNat, (a.hi - a.lo).toNat + 1]
  j.summed [] [.table r (a.add ⟨a.lo, []⟩ (-1))] off

/-! ## Choices, about which nothing is proved -/

def isTable (f : Fac) : Bool := f.kind matches .table ..
def varsOf (fs : List Fac) : List Var := (fs.flatMap Fac.vars).eraseDups
def meets (vs : List Var) (f : Fac) : Bool := f.vars.any (· ∈ vs)
/-- Evenly spaced rows that include all those that begin at a value of a. -/
def rowsAt (a : Lin) : Rows :=
  let stride : ℕ := max 1 (a.ms.foldl (fun (g : ℕ) m => g.gcd m.1.natAbs) 0)
  let index : Lin := ⟨(a.c - a.lo) / stride, a.ms.map fun m => (m.1 / (stride : ℤ), m.2)⟩
  ⟨a.lo.toNat, stride, index.hi.toNat + 1, index⟩

/-- The factors that go into a one-hot's table, the variables that are summed, and those that index the table.
Beside the factors on the value it takes small tables on the rows, since each saves a product for every row.
Those of the pass tables are often shared by many jobs; their bound was tuned on one plan. -/
def tableFor (j : Job) (size : ℕ) (row value : Lin) (rest : List Fac) : List Bool × List Var × List Var := Id.run do
  let fixed := j.out.flatMap Lin.vars ++ row.vars ++ varsOf (rest.filter (!isTable ·))
  let ys := value.vars.filter (· ∉ fixed)
  let mut mask := rest.map (meets ys)
  let nearest (f : Fac) := (f.vars.map fun v => (row.weight v).natAbs).foldl min (2 ^ 60)
  let free := rest.zipIdx.filter fun q => isTable q.1 && !q.1.vars.isEmpty && q.1.vars.all (· ∈ row.vars)
  for (f, k) in free.mergeSort fun a b => nearest a.1 ≤ nearest b.1 do
    let n := size * vol ((varsOf (f :: (divide mask rest).1)).filter (· ∉ ys))
    if f.kind matches .table _ true && n ≤ 1024 && value.ms.length == 1 && vol ys == size || n ≤ 32768 && 8 * n ≤ vol row.vars then mask := mask.set k true
  let (on, off) := divide mask rest
  let outer := fixed ++ varsOf off
  let (others, gone) := (value.vars ++ varsOf on).eraseDups.partition (· ∈ outer)
  return (mask, gone, others.mergeSort fun u v => (row.weight u).natAbs ≥ (row.weight v).natAbs)

def picksFor (j : Job) (step size : ℕ) (x row : Lin) (rest : List Fac) : Option (Var × Rows) := do
  let [(m, v)] := x.ms | none
  let rows := rowsAt (row.without v)
  guard (step = 1 ∧ m = size ∧ 0 ≤ x.c ∧ row.weight v = 1 ∧ 15 ≤ v.top ∧ v ∉ j.out.flatMap Lin.vars ++ varsOf rest)
  guard (size ≤ 2 * rows.count ∧ rows.count ≤ 2 * vol rows.index.vars)
  pure (v, rows)

structure Weighing where
  (low : Lin) (len : ℕ) (gone : List Var) (rows : Rows)
/-- The cheapest run of lowest variables that can be summed by itself, unless spreading is cheaper still. -/
def weighingFor (j : Job) (a : Lin) (rest : List Fac) : Option Weighing := Id.run do
  let ms := a.ms.mergeSort fun m n => m.1.natAbs ≤ n.1.natAbs
  let fixed := j.out.flatMap Lin.vars ++ varsOf (rest.filter (!isTable ·))
  let mut best := (200 * ((a.hi - a.lo).toNat + 1), none)
  for k in List.range' 1 ms.length do
    let run := Lin.of 0 (ms.take k); let gone := run.vars; let high := Lin.of 0 ((ms.drop k).map fun m => (m.1 / 8, m.2))
    if gone.any (· ∈ fixed) || (ms.drop k).any (·.1 % 8 ≠ 0) || rest.any fun f => meets gone f && f.vars.any (· ∉ gone) then continue
    let first := a.c + run.lo
    let low := { run with c := first % 8 - run.lo }; let rows := rowsAt { high with c := first / 8 }; let len := low.hi.toNat / 8 + 1
    let cost := (2000 + 6 * rows.count) * len + 100 * rows.count
    if cost < best.1 then best := (cost, some ⟨low, len, gone, rows⟩)
  return best.2

inductive Cut | none | each (v : Var) | split (v : Var) (K : ℕ)
/-- Weights that depend on a few further values are weighed once for each, and a long run of bytes is split into rows. -/
def cutFor (j : Job) : Cut := Id.run do
  for f in j.fs do
    match f.kind, f.args with
    | .bit _, [a] => if vol a.vars > 8192 then
      let some (_, low) := (a.ms.mergeSort fun m n => m.1.natAbs ≤ n.1.natAbs).head? | continue
      let more := (varsOf (j.fs.filter fun g => isTable g && meets [low] g)).filter (· ∉ a.vars)
      if let v :: _ := more then if vol more ≤ 8 then return .each v
    | .byte .., [⟨_, [(_, v)]⟩, _] => if v.top + 1 ≥ 32768 then return .split v 256
    -- Some bits of the row go into the one-hot's table.
    | .eq _, [⟨0, [(1, y), (_, v)]⟩] => if 31 ≤ v.top ∧ j.fs.any fun g => g.kind matches .byte .. && y ∈ g.vars && v ∈ g.vars then return .split v (512 / (y.top + 1))
    | _, _ => pure ()
  return .none

/-! ## The passes -/

/-- Makes picks of the first factor, if that pays. -/
def tryPicks (R : Base) (j : Job) : M Job := match (R matches .F | .late _), j.fs with
  | true, ⟨.gather r bytes step size, [x, row]⟩ :: off => match picksFor j step size x row off with
    | some (v, rows) => picked R j r bytes step size x row v x.c.toNat rows off
    | none => pure j
  | _, _ => pure j

def oneByte (R : Base) (j : Job) (bytes size : ℕ) (row value : Lin) (rest : List Fac) : M Job :=
  let choice := tableFor j size row value rest
  let parts := divide choice.1 rest
  let general := fun _ : Unit => gathered R j bytes size row value choice.2.1 choice.2.2 parts.1 parts.2
  match parts.1, choice.2.1 with
  | [⟨.table r _, [a]⟩], [y] =>
    if value = .var y ∧ y.top + 1 = size ∧ 0 ≤ a.weight y then lookup j bytes size row value y r a parts.2 else general ()
  | _, _ => general ()

def oneBit (R : Base) (j : Job) (bytes : Reg) (a : Lin) (rest : List Fac) : M Job := match R, weighingFor j a rest with
  | .F, some w => let parts := divide (rest.map (meets w.gone)) rest; weigh j bytes a w.low w.len w.gone w.rows parts.1 parts.2
  | _, _ => spread R j bytes a rest

/-- The first one-hot, or else the first bit. -/
def next (fs : List Fac) : List Bool :=
  match fs.findIdx? (·.kind matches .byte ..) <|> fs.findIdx? (·.kind matches .bit _) with
  | some k => List.replicate k false ++ [true]
  | none => []

def removeAll (R : Base) : (fuel : ℕ) → Job → M Job
  | 0, j => pure j
  | fuel + 1, j => match divide (next j.fs) j.fs with
    | ([⟨.byte bytes size, [row, value]⟩], rest) => oneByte R j bytes size row value rest >>= tryPicks R >>= removeAll R fuel
    | ([⟨.bit bytes, [a]⟩], rest) => oneBit R j bytes a rest >>= removeAll R fuel
    | _ => pure j

def cutAll : (fuel : ℕ) → Pass
  | 0, j => pure [j]
  | fuel + 1, j => match cutFor j with
    | .none => pure [j]
    | .each v => cutAt v (List.range' 1 v.top) j >>= Pass.all (cutAll fuel)
    | .split v K => splitBy v K 0 j
end Bits

/-- Cuts and splits that come before the pass tables. -/
def beforeBits : Pass := Bits.cutAll 4
/-- Leaves no factor of the kinds bit and byte. -/
def weighed (R : Base) : Pass := fun j => do pure [← Bits.removeAll R j.fs.length j]
end FV.Low
