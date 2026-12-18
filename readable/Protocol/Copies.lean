-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A copy meets its source's own constraints at the queried places (spec/PROTOCOL.md, section 7, step 2). -/
import Protocol.Hiding.Bounds
import Protocol.Queries
namespace Readable
open List

/-- The axes of a place's number a, as the first ones and the fewest last ones that hold whole groups of g. -/
def Grid.parted (t : Grid) (g : ℕ) : Axes × Axes :=
  t.along.splitAt (((range (t.along.length + 1)).filter fun k => volume (t.along.drop k) % g = 0).getLast?.getD 0)
/-- A table in pages and its copy share the axes of chunks. -/
def Grid.shared (t : Grid) : Axes := if t.table.paged.isSome then t.j1 ++ t.j2 else []
def Grid.drawn (t : Grid) : Axes := t.place.diff t.shared
/-- The **link** is 1 at (card, place of the copy, place of the source) if the first is the copy of the second.
The copy's places are (run, chunk in a run, the source's first axes, group), or (chunk, first axes, group) in pages.
If the source's rows are cut anew (Protocol/Floats), each of its slots counts as a place. -/
def linkOf (source : Grid) (c : Copy) : D (Grid × Atom) := do
  let [d] := c.queried | throw "link"
  let q ← queriesOf d.stage; let (upper, lower) := source.parted q.g; let groups := volume lower / q.g
  require (q.sides = 2 ∧ source.table.A % q.g = 0) "a prescribed table has short groups"
  let sized (axes : Axes) := axes.filterMap ((source.axes.zip source.sized).lookup ·)
  let drawn (a : Axis) : Axis := { a with name := s!"drawn_{a.name}_{a.size}" }
  let n := source.table.slots; let (apart, slots) := source.slots.partition fun _ => n ≠ volume source.slots
  let j1 := if source.table.paged.isSome then sized source.shared else
    [{ name := s!"abreast{n}", size := n }, { name := s!"run{c.whole.J1}", size := c.whole.J1 }].drop
      (n == volume source.slots).toNat
  let switches ← ((sized lower).flatMap (·.masks)).mapM fun m => classOnly (switchedBy m.switch.get! groups s!"{m.name}/{groups}")
  let along := (live ({ name := "chunk", size := source.table.chunks / c.whole.J1 } :: sized upper) ++
    [{ name := "groups", size := groups, masks := switches : Axis }]).map drawn
  let t := { source with table := c.whole, j1 := bare j1, along := bare along, j2 := [], slots,
                         masks := (source.card :: j1 ++ along ++ sized (slots ++ source.lanes)).map (·.masks) }
  let axes := t.card :: j1 ++ along ++ sized (source.drawn ++ apart)
  let (k, abreast) := if n = volume source.slots then (0, 1) else (1, n); let x := d.table; let front := source.j1 ++ source.along
  require (t.axes.Nodup ∧ t.card.size = (← cards) ∧ axes.all fun a => a.masks = [] ∨ 1 < a.size) "the axes of a copy"
  let picks := (q.picks.lookup x.id).get!
  let entry (i : List Ix) := let place := i.drop (1 + t.place.length); sum side < 2, card < t.card.size / 2, j2 < x.J2;
    same i.head! (t.card.size / 2 * side + card) *
    same (abreast * j2 + flat (j1.take k) i.tail) (flat (source.j2 ++ apart) (place.drop front.length)) *
    picks [d.count * side + flat (t.place.drop k) (i.drop (1 + k)), x.places * side + x.J2 * flat front place + j2]
  -- In pages the entry is the one at the chunk's page, which comes first.
  let entry (i : List Ix) := if c.page.isNone then entry i else sum side < 2, card < t.card.size / 2;
    same i[1]! (t.card.size / 2 * side + card) * picks [d.count * side + c.whole.A * i[0]! + flat along (i.drop (2 + j1.length)),
      x.places * side + x.A * i[0]! + flat source.along (i.drop (2 + t.place.length))]
  let link ← (Atom.laid { name := "map", axes, hasLink := true, kind := .link (1 + t.place.length) c t source entry }).numbered
  modify fun s => { s with links := link :: s.links }; pure (t, link)

section
variable (link : Atom) (t source : Grid)
/-- The copy's axes in the stead of place. -/
def copiedAxes (axes place : Axes) : Axes :=
  t.sized.take (1 + t.place.length) ++ axes.filter fun a => !within (bare [a]) (t.card :: t.shared ++ place)
/-- The term, whose variables 'place' stood for the source's places, read through the link. -/
def linked (place : Axes) (x : Term) : Term :=
  ⟨x.coef, x.factors ++ if meets place x.vars then [(link, t.card :: t.place ++ place)] else []⟩
/-- Stored tensors have one copy each. -/
abbrev Copying := StateT (List ((Atom × Axes) × Atom)) P
/-- The term at the queried places. Factors with all of place give way to their copies if they are named or read the source. -/
def copyTerm (copy : Axes → Atom → Copying Atom) (place : Axes) (x : Term) : Copying Term := do
  require (!meets t.drawn x.vars) "a constraint has an axis of the copy"
  return linked link t place ⟨x.coef, ← x.factors.mapM fun (a, vs) => do
    let here := within (t.card :: t.shared ++ place) vs; let reads := a.reads.contains source.table.id
    require (here || !reads) "a constraint reads its table at other places"
    unless here && (reads || a.kind matches .named _ && a.way = 0) do return (a, vs)
    let its := place.filterMap ((vs.zip a.axes).lookup ·)
    let onVariable (axis : Axis) := ((a.axes.zip vs).lookup axis).getD axis
    require ((t.card :: t.place ++ its).map onVariable = t.card :: t.place ++ place) "a constraint reads its table on other cards"
    let b ← copy its a; pure (b, b.axes.map onVariable)⟩
/-- A form of the source becomes that form of the copy, and in a class so does its name. A stored tensor that doesn't read
the source and isn't brief is read through the link. Any other tensor is defined as its source is. -/
def copyLevel (inClass : Bool) (deeper : Axes → Atom → Copying Atom) (place : Axes) (a : Atom) : Copying Atom := do
  let reads := a.reads.contains source.table.id
  let onCopy (u : Grid) (planes : ℕ) (kind : Kind) : P Atom := do
    require (u.cut = source.cut ∧ [a.sized, u.sized].all (· = source.sized) ∧ place = source.drawn ∧
      planes ≤ source.table.width) s!"another table {a.name}"
    pure { a with id := t.table.id, name := t.table.name, axes := t.axes, masks := t.masks, reads := [t.table.id],
                  kind, parts := [] }
  let form (u : Grid) (f : Form) : P Atom :=
    return { ← onCopy u ((f.coefs.map (·.1 + 1)).foldr max 0) (.form t f) with tag := {} }
  match a.kind with
  | .form u f => form u f
  | .varying u i coefs =>
    require ((coefs.shape[1]! = 1 ∨ t.table.J1 = source.table.J1) ∧ a.beside.all (!meets place ·.axes)) "other chunks"
    onCopy u (coefs.shape[2]! - 1) (.varying t i coefs)
  | .named isStored =>
    if let some (u, f) := (Tensor.mk source.axes a.parts).form?.filter fun _ => reads && inClass then return ← form u f
    if let some known := (← get).find? (isStored && ·.1 == (a, place)) then return known.2
    require (within (t.card :: t.shared ++ place) a.axes) "a tensor lacks the places"
    let parts ← if isStored && !a.brief && !reads then pure [linked link t place ⟨1, [(a, a.axes)]⟩] else do
      let vs := t.card :: t.place ++ place
      require ((among a.sized vs).all fun v => v.masks ⊆ (sizedBy [(link, vs)] { v with masks := [] }).masks) "further masks"
      a.parts.mapM (copyTerm link t source deeper place)
    let b ← Atom.numbered
      { (Tensor.mk [] parts).named (a.name ++ "/copy") (copiedAxes t a.sized place) isStored with reach := a.reach }
    modify (((a, place), b) :: ·); pure b
  | _ => throw "copy"
def copyAtom (inClass : Bool) : ℕ → Axes → Atom → Copying Atom
  | 0 => fun _ _ => throw "depth"
  | fuel + 1 => copyLevel link t source inClass (copyAtom inClass fuel)
end
/-- The table t with the source's constraints and whole tensors. -/
def copyRules (link : Atom) (t : Grid) (source : Ruled) (copy : Axes → Atom → Copying Atom) : Copying Ruled := do
  let s := source.toGrid
  let rules ← source.rules.mapM fun a =>
    return ⟨bare (copiedAxes t a.axes s.drawn), ← a.terms.mapM (copyTerm link t s copy s.drawn)⟩
  pure { t with rules, wholes := ← source.wholes.mapM fun (a, bits) => do
    let b ← copy s.drawn a; require (b.reach = a.reach) "reach"; pure (b, bits) }
/-- The copy as a table on named axes. -/
def copyOf (source : Ruled) (c : Copy) : D Ruled := do
  let s := source.toGrid; require (s.table.slots = volume s.slots) "rows cut anew"
  let (t, link) ← linkOf s c; (copyRules link t source (copyAtom link t s (← inClass) 32)).run' []

/-! ## Terms with no secret but a link -/
/-- The same sum. Public sums give way to their parts if they hold a link or a constant of least entries, or are mere products. -/
def unmade (x : Term) (least : ℕ) : List Term :=
  let opens (a : Atom) := match a.parts with
    | [] => false
    | part :: more => !a.lasting && (a.hasLink || a.bulk ≥ least) || more.isEmpty && within part.vars a.axes
  (TermOf.opened opens [] 64 x).map fun y => TermOf.canonical { y with
    factors := y.factors.map fun (a, vs) => (a, a.axes.zipWith (fun axis v => if a.hasLink ∧ axis.size = 1 then axis else v) vs) }
/-- The groups of factors that the author puts into the table of deferred term n, and the others. -/
def further (n : ℕ) (groups : List (List Factor)) : P (List Factor × List (List Factor)) := do
  let label (fs : List Factor) := "|".intercalate (((fs.filter (·.1.name ≠ "ones")).map (·.1.label)).filter (· ≠ "")).sortBy
  let picked := (← choicesOf s!"further{n}").flatten
  let (more, others) := (groups.sortBy (label · ≥ label ·)).zipIdx.partition (·.2 ∈ picked)
  pure (more.flatMap (·.1), others.map (·.1))
def readBy (axes : Axes) (fs : List Factor) : Bool := meets (live axes) (variablesOf fs)
/-- The product of factors that read, of the kept variables, only those in own. -/
def productOn (kept own : Axes) (fs : List Factor) : P Term := do
  require (!readBy (kept.removeAll own) fs) "a weight ties axes"
  TermOf.again ⟨1, (TermOf.under ⟨1, []⟩ ((kept.filter (·.size > 1)).map (sizedBy fs))).factors ++ fs⟩ "again/draws"
/-- The same as an array, with one index in the stead of axes, and its other axes. -/
def joined (kept axes allowed : Axes) (fs : List Factor) : P (Leaf × Axes) := do
  let rows := allowed.filter (readBy [·] fs); let y ← productOn kept (rows ++ axes) fs
  return (← define "weights on draws" ⟨sizes rows ++ [volume axes], fun r => .overAll (sizes axes) fun i =>
    same r.getLast! (flat axes i) * y.value (rows.zip r ++ axes.zip i)⟩, rows)
/-- The link on card :: vs times the term x. A place and its copy have the same chunk, first axes and group, so the term is
a sum over these and the side. Its table is the product of the factors on the last axes, where the offset picks the place. -/
def throughLink (queries : Array Queries) (count : ℕ) (link : Atom) (card : Axis) (vs : Axes) (x : Term) : P QueryTerm := do
  let .link _ copy@⟨_, _, _, [d], _⟩ t source _ := link.kind | throw "link"
  evaluable x.factors
  let q := queries[d.stage]!; let n := card.size / q.sides; let (upper, lower) := source.parted q.g
  let named (axes : Axes) := axes.filterMap ((link.axes.tail.zip vs).lookup ·)
  let upper := named (live upper); let lower := named lower; let groups := volume lower / q.g
  -- Rows that are cut anew have their own j2 and slot.
  let recut := source.table.slots != volume source.slots; let j2 : Axis := { name := "j2", size := source.table.J2 }
  let inner := source.j2 ++ source.slots; let chunk := named source.j1 ++ if recut then [j2] else named source.j2
  let tie ← knownOn (if recut then j2 :: t.j1.take 1 ++ inner else []) fun i =>
    same (source.table.slots * i[0]! + i[1]!) (flat inner (i.drop 2))
  let (runs, inChunk) := (named t.place).splitAt (t.place.length - upper.length - 1)
  let runs := (runs.drop recut.toNat).diff chunk
  let kept := card :: runs ++ chunk ++ inChunk ++ named source.along
  let others := x.factors ++ if recut then [(tie, j2 :: named tie.axes.tail)] else []
  let (near, far) := (grouped others kept).partition (readBy lower)
  -- If the table depends on the card, it takes the sum over the cards of a side, and all numbers.
  let (more, far) ← further count far
  let paged := source.table.paged.isSome; let byCard := (paged || (← parameters).advice) && readBy [card] near.flatten
  let (cards, far) := if byCard then far.partition fun g => readBy [card] g ∨ !readBy kept g else ([], far)
  let (onRuns, rest) := far.partition (readBy runs); let near := near.flatten ++ more ++ cards.flatten
  require ((card :: vs).Nodup ∧ j2 ∉ card :: vs ++ x.vars ∧ sizes inChunk = sizes upper ++ [groups] ∧
    volume lower = q.g * groups ∧ (paged ∨ volume runs = volume chunk) ∧
    splits others [([], near), ([], onRuns.flatten), ([], rest.flatten)] kept) "link"
  let index (i : List Ix) := (chunk ++ upper).zip i.tail ++ inChunk.zip (i.drop (chunk.length + 1))
  let place := (variablesOf more.reverse).idxOf
  let (table, rows) ← joined kept lower (fs := near) <| [card].take byCard.toNat ++ -- Layout: any order of rows serves.
    if paged then (chunk ++ upper).sortBy (place · ≤ place ·) else chunk ++ upper
  let rows := if byCard then { card with size := q.sides } :: rows.tail else rows
  let turned := recut && byCard && (j2 ∈ rows ∧ j2.size ^ 2 < volume rows)
  let rowOf (r : List Ix) := if turned then flat (j2 :: rows) (r.getLast! :: r.dropLast) else flat rows r
  let (onRuns, beside) ← joined kept runs inChunk onRuns.flatten
  let rest := { ← productOn kept (card :: chunk ++ upper ++ inChunk) rest.flatten with coef := if byCard then 1 else x.coef }
  let at' (axes : Axes) (i : List Ix) := axes.filterMap ((index i).lookup ·)
  -- In pages, offsets count within a page, and the table's switch weighs both parts.
  let number (i : List Ix) := if paged then 0 else flat chunk i.tail
  let switch := (TermOf.under ⟨1, []⟩ (among source.sized source.along)).value (source.along.map (·, 0)) true
  let table (r : List Ix) := if byCard then sum c < n; .rational x.coef * switch * table ((n * r[0]! + c) :: r.tail) else table r
  pure  { stage := d.stage, shape := q.sides :: sizes (chunk ++ inChunk)
          row i := groups * rowOf (i.take byCard.toNat ++ at' (rows.drop byCard.toNat) i) + i.getLast!
          paged := if paged then some (copy, (flat chunk ·.tail)) else none
          offset i := q.offset { d.table with first := if paged then 0 else d.table.first } i[0]! (number i)
            (flat inChunk (at' inChunk i))
          table := arr row < volume rows * groups, offset < q.g; .overAll (sizes rows) fun r => sum group < groups;
            same row (groups * rowOf r + group) * switch * table (r ++ [q.g * group + offset])
          weight i := (if byCard then 1 else switch) * onRuns (at' beside i ++ [number i]) *
            sum c < (if byCard then 1 else n); rest.value ((card, n * i[0]! + c) :: index i) }
/-- Defers a term whose only unknown is one link (section 10). -/
def deferTerm (x : Term) : D Unit := do
  let (again, factors) := x.factors.partition fun (a, _) => a.name = "again" ∧ a.tag.number = none ∧ a.kind matches .known _
  require (again.all fun (a, vs) => (masksOf factors).any fun (m, v) => m ∈ gates factors ∧
    a.id = 2 ^ 63 + m.words.card.pair (m.words.first.pair m.words.step) ∧ vs = v.toList ∧ a.masks = []) "a power without its mask"
  let ([(link, card :: vs)], others) := factors.partition (·.1.hasLink) | throw "two links"
  let s ← modifyGet fun s => (s, { s with terms := s.terms + 1 })
  let some link := s.links.find? (· == link) | throw "link"
  defer (← throughLink s.queries s.terms link card vs ⟨x.coef, others⟩)
end Readable
