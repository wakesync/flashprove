-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How a function declares weights, tables and constraints (spec/PROTOCOL.md, section 2). -/
import Protocol.Shape
namespace Readable
open List Model

/-- Tables that a stage closes, and weights that no later constraint reads. -/
structure Closing where
  (tables : List Grid := []) (weights : List Atom := [])
deriving Inhabited
instance : Append Closing := ⟨fun a b => ⟨a.tables ++ b.tables, a.weights ++ b.weights⟩⟩
/-- Both, stage by stage. -/
def beside (a b : List Closing) : List Closing := a.zipWithAll (·.getD {} ++ ·.getD {}) b
structure Relation where
  /-- The tables that are still open, and the constraints that aren't batched in yet. -/
  (tables : List Ruled := []) (rules : Array (Tensor × List ℕ) := #[])
  /-- The hashed tables that the next binary root takes, and the weights that may still be read. -/
  (unhashed : List Grid := []) (weights : List Atom := [])
  /-- By table: the planes of a clamp's excess that tell whether it halves a number, less their usual value. -/
  clamps : List (ℕ × List Tensor) := []
abbrev R := StateT Relation P

instance : CoeFun Grid fun _ => String → Tensor := ⟨Grid.field⟩
def added (xs : List Tensor) : Tensor := xs.foldl (· + ·) 0
def Tensor.bits (a : Tensor) : List Tensor := (range a.form?.get!.2.coefs.length).map a.plane
def Tensor.from (a : Tensor) (low : ℕ) : Tensor := a.slice low a.bits.length
/-- The sum of c_i x_i. -/
def weighed (cs : List ℤ) (xs : List Tensor) : Tensor := added (cs.zipWith (fun c x => (c : Tensor) * x) xs)
def indicator (n : ℕ) (f : ℕ → Bool) : List ℤ := (range n).map fun i => if f i then 1 else 0
/-- 1 where the index on these axes has the property. -/
def marking (axes : Axes) (f : ℕ → Bool) : P Atom := numbers axes (indicator (volume axes) f)
def counting (axes : Axes) : P Atom := numbers axes ((range (volume axes)).map (↑))

def proper (axes : Axes) : Bool := axes.Nodup ∧ axes.all fun a => a.size > 0 ∧ a.copy = 0
/-- Masks tell chunks apart, or switch whole chunks. -/
def pageable (j1 along j2 others : Axes) : Bool := others.all (·.masks = []) ∧ along.all (·.masks.all (·.switch.isSome)) ∧
  (j1 ++ along ++ j2).all fun a => a.masks = [] ∨ 1 < a.size
/-- An oracle of a commitment. -/
def declare (shapes : List Shape) (width := 512) : R ℕ := do
  let oracle ← fresh
  for (x, part) in shapes.zipIdx do
    let kind := .weight oracle part x.rows.length (x.line width)
    let w := Atom.laid { id := ← fresh, name := x.name, axes := x.rows ++ x.columns, kind, reads := [oracle], bits := x.bits }
    require (proper w.axes ∧ (← get).weights.all (·.name ≠ x.name)) s!"the weights {x.name}"
    modify fun s => { s with weights := s.weights ++ [w] }
  pure oracle
def weight (name : String) : R Atom := do ((← get).weights.find? (·.name = name)).getDM (throw s!"no weights named {name}")

variable [M : Outline]
def store (name : String) (a : Tensor) (axes : Axes) : R Atom := stored name a (tokens ++ axes)
/-- A table on (card, j1, along, j2, slots, lane). Without entry constraints, j2 and slots may be cut anew to fill rows. -/
def table (name : String) (j1 along j2 slots : Axes) (lane : Axis) (fields : List (String × ℕ))
    (hashed := false) (align := 4) (fill := 0) (lanes := [lane]) : R Grid := do
  let width := (fields.map (·.2)).sum; let inner := volume (j2 ++ slots)
  let fits := (range' 1 (fill / width)).filter fun k =>
    (width = 1 → 4 ∣ k) ∧ k ∣ inner ∧ k ∣ volume (j1 ++ along) * inner / M.cards
  let abreast := max (volume slots) (fits.getLastD 0)
  require (M.cards ∣ volume (j1 ++ along ++ j2) ∧ volume lanes = 32 ∧ abreast * width ≤ 384 ∧ 0 < align) s!"the places of {name}"
  let bits : Table :=
    { id := ← fresh, name, J1 := volume j1, A := volume along, J2 := inner / abreast, slots := abreast, width, align, hashed
      paged := chunksOf j1 along j2 }
  let t : Grid := ⟨bits, card, bare j1, bare along, bare j2, bare slots, lanes,
    fields.mapIdx fun i (key, n) => (key, ((fields.take i).map (·.2)).sum, n), (card :: j1 ++ along ++ j2 ++ slots).map (·.masks)⟩
  require (proper t.axes ∧ pageable j1 along j2 (slots ++ lanes) ∧ (bits.paged.isSome → abreast = volume slots))
    s!"the axes of {name}"
  modify fun s => { s with tables := s.tables ++ [{ t with }], unhashed := s.unhashed ++ if hashed then [t] else [] }; pure t
/-- These go behind the others under their root. -/
def hashLast (ts : List Grid) : R Unit :=
  modify fun s => { s with unhashed := s.unhashed.filter (·.table.id ∉ ts.map (·.table.id)) ++ ts }
/-- The tables for a new root. -/
def takeUnhashed (among : Grid → Bool := fun _ => true) : R (List Table) := modifyGet fun s =>
  let (taken, unhashed) := s.unhashed.partition among
  (taken.filterMap fun t => (s.tables.find? (·.table.id = t.table.id)).map (·.table), { s with unhashed })
def Grid.frame (t : Grid) : List ℕ × List Axes := let x := t.table
  ([x.id, x.J1, x.A, x.J2, x.slots, x.width, x.align], [[t.card], t.j1, t.along, t.j2, t.slots, t.lanes, t.sized])
def Grid.change (t : Grid) (f : Ruled → Ruled) : R Unit := do
  require ((← get).tables.any (·.frame = t.frame)) s!"{t.table.name} has closed"
  modify fun s => { s with tables := s.tables.map fun x => if x.table.id = t.table.id then f x else x }
/-- **An entry constraint**: these products of two forms add up to 0. -/
def Grid.zeroProducts (t : Grid) (products : List (Tensor × Tensor)) : R Unit := do
  let form (a : Tensor) : R Form := do
    let some (_, f) := (t.form 0 + a).form? | throw s!"no form of {t.table.name}"
    require (f.const.den = 1 ∧ f.coefs.all (·.2.den = 1)) "a fraction"; pure f
  let rule ← products.mapM fun (a, b) => return (← form a, ← form b)
  t.change fun x => { x with table.rules := (x.table.rules ++ [rule]).sortBy (·.length ≤ ·.length) }
def Grid.zeroProduct (t : Grid) (a b : Tensor) : R Unit := t.zeroProducts [(a, b)]
def Grid.bit (t : Grid) (a : Tensor) : R Unit := t.zeroProduct a (a - 1)
/-- These axes have all masks of the table. -/
def Grid.covered (t : Grid) (axes : Axes) : Bool :=
  t.sized.all fun a => a.masks = [] ∨ a.size > 1 ∧ axes.any fun b => bare [a] = bare [b] ∧ a.masks ⊆ b.masks
/-- **An own constraint** of a prescribed table: a is 0 at each place. -/
def Grid.rule (t : Grid) (a : Tensor) : R Unit := do
  require (t.covered (among t.sized a.axes)) "a constraint lacks a bound"; t.change fun x => { x with rules := x.rules ++ [a] }
def Grid.whole (t : Grid) (a : Atom) (bits : ℕ) : R Unit := do
  require (t.covered a.sized ∧ a.kind matches .named _) "whole"; t.change fun x => { x with wholes := x.wholes ++ [(a, bits)] }
/-- Forms whose constant and coefficients are public numbers or words on (form, j1, plane), or on (form, plane). -/
def Grid.varying (t : Grid) (coefs : Tensor) (form plane : Axis) : R (ℕ → Tensor) := do
  let chunk := if meets t.j1 coefs.axes then t.sized.extract 1 (1 + t.j1.length) else []; let axes := form :: chunk ++ [plane]
  evaluable ((coefs.terms.flatMap (·.expanded (bare axes))).flatMap (·.factors))
  require (within coefs.axes (bare axes) ∧ plane.size ≤ t.table.width + 1) "the axes of coefficients"
  let own ← define "coefficients" (coefs.array axes)
  let c ← define "coefficients" (arr f < form.size, j < volume chunk, p < plane.size;
    .overAll (sizes chunk) fun js => same j (flat chunk js) * own (f :: js ++ [p]))
  t.change fun x => { x with table.keepsChunks := chunk ≠ [] }
  let beside := if ← inClass then [coefs.named "coefficients" axes] else []
  let a ← Atom.tagged { t.table with axes := t.axes, kind := .varying t 0 c, reads := [t.table.id], masks := t.masks, beside }
  pure fun i => ({ a with kind := .varying t i c } : Atom)
/-- **A constraint**: a is 0 where these axes are live, by default where all its terms are. It is batched in by the first stage
that closes something that it reads, or one of the tables in latest. -/
def rule (a : Tensor) (on := a.sized true) (latest : List Grid := []) : R Unit :=
  modify fun s => { s with rules := s.rules.push (a.on on, a.reads ++ latest.map (·.table.id)) }
/-- The oracles of which nothing is left to read once these weights are spent. -/
def spend (weights : List Atom) : R (List ℕ) := do
  modify fun s => { s with weights := s.weights.filter (·.name ∉ weights.map (·.name)) }
  pure ((weights.flatMap (·.reads)).eraseDups.removeAll ((← get).weights.flatMap (·.reads)))
/-- Takes these tables, and the constraints that read them or these oracles. -/
def take (tables : List Grid) (oracles : List ℕ) : R (List Ruled × List Tensor) := do
  let ids := tables.map (·.table.id)
  let (closing, others) := (← get).tables.partition (·.table.id ∈ ids)
  let (due, waiting) := (← get).rules.toList.partition (·.2.any (· ∈ ids ++ oracles))
  modify fun s => { s with tables := others, rules := waiting.toArray }
  let taken := ids.filterMap fun id => closing.find? (·.table.id = id)
  require (taken.length = ids.length ∧ ids.Nodup) "a table closes twice"
  pure (taken, due.map (·.1))
end Readable
