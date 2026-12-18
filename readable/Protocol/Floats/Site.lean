-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Roundings without their sums, and long numbers (functions/exact/FUNCTION.md, section 2; the planes are KL.Bf16.Entry's). -/
import Protocol.Floats.Shape
import Protocol.Floats.Field
import Protocol.Relation
import Protocol.Copies
namespace Readable.Bfloat
open List Model
open KL.Bf16 (Entry)
open KL.Spec (Lin)

def two (e : ℤ) : Tensor := .number (2 ^ e)
/-- An entry in each slot and lane of a table, on the planes from first on. They name a cell, its end nearest to the sum S,
a power of two B and an integer D. psi is (S - boundary) B - D - 1/2. Other constraints read value, highest, masked and zero.
The entries along the axes of block make a block; without such axes, 4096 entries in a row do. -/
structure Site where
  (table : Grid) (entry : Entry) (first : ℕ) (block : Axes)
  (value highest masked : Atom) (boundary B D : Tensor) (S psi : Tensor := 0)
  /-- What masked has to be. -/
  mask : Option Tensor := none
structure Sites where
  /-- The exact constraints that aren't batched in yet, and the sites with their sums. -/
  (exact : Array Tensor := #[]) (all : List Site := [])
  /-- Hashed tables whose blocks aren't checked yet, and what the next stages close. -/
  (unchecked : List Grid := []) (waiting : List Closing := [{}, {}, {}])
  /-- Stored sums, of which a copy has its own: read through the link if they are kept, else defined alike. -/
  sums : List (ℕ × Bool) := []
  numbers : List ((Axes × List ℚ) × Atom) := []
  /-- The copies that the next stage closes; carried tensors and links, which a late claim hands on. -/
  (copies : List Ruled := []) (named : List Atom := [])
abbrev X := StateT Sites R
/-- **An exact constraint**: a is 0 in the rationals. -/
def exact (a : Tensor) : X Unit := modify fun s => { s with exact := s.exact.push a }
def closeAfter (stages : ℕ) (x : Closing) : X Unit := modify fun s => { s with waiting := s.waiting.modify stages (· ++ x) }
/-- These values from the index first on, and else 0. -/
def placed (axes : Axes) (first : ℕ) (values : List ℚ) : X Tensor := do
  let all := (replicate first 0 ++ values).rightpad (volume axes) 0
  if let some a := (← get).numbers.lookup (axes, all) then return a
  let a ← exactNumbers axes all
  modify fun s => { s with numbers := ((axes, all), a) :: s.numbers }; pure a
def powers (count step : ℕ) : List ℚ := (range count).map fun i => 2 ^ (step * i)
/-- The number that the bits spell along these axes. -/
def spelled (bits : Tensor) (axes : Axes) : X Tensor := do
  let weights ← axes.mapIdxM fun i x => placed [x] 0 (powers x.size (volume (axes.drop (i + 1))))
  pure ((weights.foldl (· * ·) bits).summed axes)
def sums (name : String) (S : Tensor) (axes : Axes) (kept := false) : X Tensor := do
  let a ← stored name S axes; modify fun s => { s with sums := (a.id, kept) :: s.sums }; pure a

/-! ## Sites -/
def formAt (t : Grid) (first : ℕ) (f : Lin) : Tensor := t.form (fun p => ((f.ks.filter (first + ·.1 = p)).map (·.2)).sum) f.c
def Site.form (x : Site) : Lin → Tensor := formAt x.table x.first
def sitesOn (t : Grid) (entries : List Entry) (block : Axes) : P (List Site) :=
  (entries.zip (starts (entries.map (·.width)))).mapM fun (entry, first) => do
    let c := entry.cell; let named (role : String) (a : Tensor) := stored s!"{t.table.name}/{role}" a t.axes
    let part (role : String) (f : Lin) (unit : ℤ := 0) : P Tensor := return ← named role (formAt t first f * two unit)
    let square := entry.shape = .square; let E2 ← part "E2" c.E2; let size ← part "size" c.size
    let E : Tensor ← if square then pure (E2 * two (-c.point)) else do pure ↑(← named "E" ((← part "E1" c.E1 (-c.point)) * E2))
    let mantissa : Tensor ← if c.rate.ks = [] then pure size else do pure ↑(← named "mantissa" (size * (← part "rate" c.rate)))
    let value ← if entry.shape = .whole then pure (formAt t first c.size) else if !square then pure (E * mantissa) else
      pure ((← part "F2" c.F2) * (← named "mantissa" (size * size)) * two (-c.valuePoint))
    let line ← if c.line.ks = [] then pure 0 else do pure ((← part "line" c.line) * two (-c.lineUnit))
    let edge ← if c.edge.ks = [] then pure 0 else do pure (E * (← part "edge" c.edge) * two c.edgeUnit)
    pure { table := t, entry, first, block, value := ← named "value" value, boundary := line + edge, D := ← part "D" entry.D
           highest := ← named "highest" (formAt t first c.highest), masked := ← named "masked" (formAt t first c.masked)
           B := ← named "B" ((← part "B1" entry.B1 entry.first) * (← part "B2" entry.B2)) }
def Site.summing (x : Site) (S : Tensor) : P Site := do
  let distance : Tensor ← stored "distance" (S - x.boundary) x.table.axes
  pure { x with S, psi := ← stored "psi" (distance * x.B - x.D - two (-1)) x.table.axes }
def Site.equals (x : Site) (S : Tensor) (mask : Option Tensor := none) : X Unit := do
  let x ← x.summing S; modify fun s => { s with all := { x with mask } :: s.all }
def Site.masking (x : Site) : List Tensor := x.mask.toList.map (x.masked - ·)
def Site.id (x : Site) : ℕ := x.table.table.id
/-- The terms read prescribed tables only by what all loose settings share (spec/SECURITY.md, section 4.5). -/
def blind (all : List Site) : (fuel : ℕ := 8) → List Term → Bool
  | 0, _ => false
  | fuel + 1, terms => terms.all (·.factors.all fun (a, _) => all.all (fun x => x.table.table.hashed ∨ x.id ∉ a.reads) ||
    all.any (fun x => [x.value, x.highest, x.masked].any (· == a)) || a.kind matches .named _ && blind all fuel a.parts)
/-- So do sum and mask. On a prescribed table they read no later one. Of their own they read only values ahead, in place. -/
def Site.inOrder (all : List Site) (x : Site) : Bool := (x.mask.isSome ↔ x.entry.shape = .decay ∧ !x.table.table.hashed) ∧
  (x.S :: x.mask.toList).all fun a => blind all 8 a.terms ∧ within a.axes x.table.axes ∧
    all.all (fun y => x.table.table.hashed ∨ y.table.table.hashed ∨ y.id ≤ x.id ∨ y.id ∉ a.reads) ∧
    a.terms.all (·.factors.all fun (b, vs) =>
      x.id ∉ b.reads ∨ vs = x.table.axes ∧ within vs a.axes ∧ all.any fun y => y.id = x.id ∧ y.first < x.first ∧ y.value == b)
/-- The table has the site's entry constraints. If it is coded, then by the forms that fix the planes. -/
def Site.liesIn (x : Site) (t : Ruled) : Bool := let form (f : Lin) := (x.form f).form?.get!.2
  x.table.frame = t.frame ∧ x.table.table.hashed = t.table.hashed ∧
  x.entry.rules.all (t.table.rules.contains <| ·.map (.map form form)) ∧
  (t.table.coded.isEmpty ∨ t.table.hashed ∧
  x.entry.width = t.table.width ∧ t.table.coded == x.entry.hashed.map form) ∧
  t.table.align = 4
def Site.on (all : List Site) (t : Grid) : List Site := (all.filter (·.table.table.id = t.table.id)).sortBy (·.first ≤ ·.first)
def sitesOf (t : Grid) : X (List Site) := return Site.on (← get).all t

variable [M : Bfloat]
/-- A table of these entries with their entry constraints. -/
def entryTable (name : String) (entries : List Entry) (j1 along j2 slots lanes block : Axes) (hashed : Bool) (fill := 0) :
    X (List Site) := do
  let t ← table name j1 along j2 slots default [("planes", (entries.map (·.width)).sum)] hashed (fill := fill) (lanes := lanes)
  let sites ← sitesOn t entries block
  for x in sites do
    let n := x.entry.cell.rules.length
    let rules := x.entry.rules.toArray.swapIfInBounds n (n + 1)
    for r in if x.entry.shape = .floor then (rules.swapIfInBounds 4 5).swapIfInBounds 5 6 else rules do
      t.zeroProducts (r.map fun (a, b) => (x.form a, x.form b))
  if hashed then modify fun s => { s with unchecked := s.unchecked ++ [t] }
  pure sites
/-- On rows and features, of which the last 32 are lanes. A single short entry has the axis before these as slots.
A block has 32 rows and 128 features. Of a hashed table only the bits that fix the planes are committed. -/
def siteTable (name : String) (entries : List Entry) (features : Axes) (hashed := false) (j1 : Axes := []) (rows := tokens.tail)
    (fill := if hashed then 256 else 0) (slots := if entries.length = 1 ∧ entries.all (·.width ≤ 192) then 1 else 0) :
    X (List Site) := do
  let last (n : ℕ) := (features.tails.reverse.find? (volume · = n)).get!
  let (j2, slots) := (features.diff (last 32)).splitAt (features.length - (last 32).length - slots)
  let sites ← entryTable name entries j1 rows j2 slots (last 32) (pos :: last 128) hashed fill
  for x in sites do if hashed then x.table.change ({ · with table.coded := x.entry.hashed.map fun f => (x.form f).form?.get!.2 })
  pure sites

/-! ## Long numbers -/
def bitLane := axis "bit" 32
/-- A hashed table whose lanes are the bits of so many words. -/
def wordTable (name : String) (count : ℕ) (features : Axes := []) (rows := tokens.tail) : X Grid := let n := roundUp count 4
  table name [] rows features [axis s!"word{n}" n] bitLane [("on", 1)] (hashed := true) (fill := 256)
def numberIn (t : Grid) (first count : ℕ) : X Tensor := do
  let weights := (← placed t.slots first (powers count 32)) * (← placed t.lanes 0 (powers 32 1))
  stored t.table.name ((t "on" * weights).summed (t.slots ++ t.lanes))
/-- Numbers that aren't negative, each in so many words. -/
def words (name : String) (fields : List ℕ) (features : Axes := []) : X (Grid × List Tensor) := do
  let t ← wordTable name fields.sum features; pure (t, ← ((starts fields).zip fields).mapM fun (first, n) => numberIn t first n)
/-- A multiple of 2 ^ grid, which the words hold raised by half of their range. It is rounded down to the word first. -/
def signedIn (t : Grid) (grid : ℤ) (first := 0) : X Tensor := do
  let n := volume t.slots; pure (((← numberIn t first (n - first)) * two (32 * first) - two (32 * n - 1)) * two grid)

/-- **The one constraint on sums**: no block's sum of 1/4 - psi ^ 2 is negative. The numbers have so many words. -/
def squares (name : String) (count : ℕ) (sites : List Site) : X Grid := do
  let counts := sites.map fun x => ceilDiv (volume x.table.axes.tail) 4096; let rows := roundUp (ceilDiv counts.sum 64) M.cards
  let blocks := [axis s!"blocks{rows}" rows, axis "block" 64]
  let t ← wordTable name count blocks.tail blocks.dropLast
  t.change ({ · with table.aside := true })
  let parts ← (sites.zip ((starts counts).zip counts)).mapM fun (x, (first : ℕ), n) => do
    let t := x.table
    let (source, per) := if x.block = [] then (t.place, 128 / volume t.slots) else ((t.place ++ t.slots).diff x.block, 1)
    let kind := .map source.length fun is =>
      sum i < per; same (flat source is + ↑(per * first)) (per * flat blocks (is.drop source.length) + i)
    require (t.card = card ∧ !meets blocks t.axes ∧ per * volume (t.axes.tail.diff source) ≤ 4096 ∧ volume source ≤ per * n)
      "blocks"
    let blockOf ← Atom.numbered { name := "map", axes := source ++ blocks, kind }
    pure ((blockOf * (x.psi * x.psi - two (-2))).summed t.axes.tail)
  exact ((← numberIn t 0 count) * two (32 - 32 * count) + added parts); pure t
def Site.squareWords (x : Site) : ℕ := if x.entry.point - x.entry.first ≤ 16 * 35 then 36 else 80

/-! ## Copies -/
/-- Atoms of the source with those that take their place in the copy. -/
abbrev Copying := StateT (List (Atom × Atom)) P
section
variable (link : Atom) (t : Grid) (source : ℕ) (kept : List (ℕ × Bool)) (deeper : List Term → Copying Tensor)
def queried : Axes := link.axes.drop (1 + t.place.length)
def restrictFactor (a : Atom) (vs : Axes) : Copying Factor := do
  let head := t.card :: queried link t
  if let (none, some whole) := ((← get).find? (·.1 == a), kept.lookup a.id) then
    require (a.axes = head ++ t.slots ++ t.lanes ∧ !a.parts.isEmpty ∧ source ∉ a.reads) "a sum"
    let S ← if whole then pure ((link * a : Tensor).summed head.tail) else deeper a.parts
    modify ((a, ← stored s!"{a.name}/copy" S t.axes) :: ·)
  let some (_, b) := (← get).find? (·.1 == a) | do require (source ∉ a.reads) "a copy reads its source"; pure (a, vs)
  require (vs.take head.length = head) "not in place"; pure (b, t.card :: t.place ++ vs.drop head.length)
/-- The sum of the terms at the queried places. -/
def restrict (terms : List Term) : Copying Tensor := do
  let place := queried link t; let axes := t.card :: place ++ t.slots ++ t.lanes
  return ⟨t.axes, ← (terms.flatMap (·.expanded axes)).flatMapM fun x => do
    require (x.vars.all fun v => v.copy ≠ 0 ∨ v ∈ axes) "an axis is left"
    let factors ← x.factors.mapM fun (a, vs) => restrictFactor link t source kept deeper a vs
    let y : Tensor := ⟨link.axes ++ t.slots ++ t.lanes, [⟨x.coef, factors⟩]⟩
    pure (if meets place (variablesOf factors) then (y * link).summed place else y).terms⟩
/-- The copy's site with its sum, and the constraint on its mask. -/
def copySite (x copy : Site) : Copying (Site × List Tensor) := do
  let S ← deeper x.S.terms
  modify ([(x.value, copy.value), (x.masked, copy.masked)] ++ ·)
  pure (← copy.summing S, ← x.masking.mapM (deeper ·.terms))
end
/-- A copy's sites have the sums of the queried places. A hashed table of second entries holds each psi + 1/2 to [0, 1), and its
planes 0 and 1 hold D to [-512, 512). Then each sum has just one setting. -/
def copySites (source : Ruled) (t : Grid) (link : Atom) : X Ruled := do
  let sites ← sitesOf source.toGrid; let entries := sites.map (·.entry); let step := restrict link t source.table.id (← get).sums
  let seconds@({ table := beside, .. } :: _) ←
    entryTable s!"{source.table.name}/copy/second" (entries.map (·.second)) t.j1 t.along [] t.slots t.lanes [] true | throw "copy"
  beside.change ({ · with table.aside := true })
  let copies ← ((sites.zip (← sitesOn t entries [])).mapM fun (x, copy) =>
    copySite (step (step fun _ => throw "depth")) x copy).run' []
  let short := copies.zipWith (fun (x, _) y => x.form x.entry.short - y.form (.number 0 2)) seconds
  let seen := t.table.id :: sites.flatMap fun x => (x.S :: x.mask.toList).flatMap (·.reads)
  require (copies.all (fun (x, masking) => ((x.psi + two (-1)) :: masking).all (·.reads ⊆ seen)) ∧
    short.all (·.reads ⊆ beside.table.id :: seen)) "a copy reads other tables"
  (copies.zip seconds).forM fun ((x, _), second) => second.equals (x.psi + two (-1))
  pure { t with exact := short ++ copies.flatMap (·.2) }
end Readable.Bfloat
