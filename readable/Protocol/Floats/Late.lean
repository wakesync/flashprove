-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A stage's late claim (spec/PROTOCOL.md, section 8). -/
import Protocol.Floats.Closing
namespace Readable
open KL List

/-- The number says that the sum of a b x has so many units of 2 ^ -133 on each card. -/
structure Carried where
  (x : Exactly Atom) (a b : Leaf × Axes) (number : Number)
/-- With the tensors that claims may end on, the next new number, and arrays for the caller. -/
structure LateClaim extends LateSum where
  (named : List (Exactly Atom)) (carried : List Carried) (next : Number) (left : List Leaf := [])
def Number.later (x : Number) (n := 1) : Number := { x with place := x.place + n }
/-- **Step 1.** 352 random bits make a mask. -/
def maskTable : P Table := do
  let c ← cards; let J1 := roundUp (2048 / c) c; let id ← fresh
  let t : Table := { id, name := "late masks", J1, A := 1, J2 := 1, slots := 4, width := 11, hashed := true }
  require (id < 2 ^ 24 ∧ c * J1 ≤ 2048) "late masks"; hint "late masks" t; pure t
def weightsOver (axes : Axes) (t : Term) : P (Leaf × Axes) :=
  return (← define "weights" (Tensor.array ⟨live axes, [t]⟩), live axes)
def onNumber (w : Ix → Ex) : P Leaf := do
  let c ← cards
  define "weights on number" (arr _i < 1, j < 8 * c;
    sum card < c, word < 8; same j (8 * card + word) * w card * twoPower (72 * word) * halfPower 133)

/-- The late claim has upper states of its own, and leaves them empty. Only the count of deferred terms goes on. -/
def aloof {α : Type} (x : F α) (d : Descent) (s : QueryState) (pool : Pool) : P (α × ℕ) := do
  let ((((a, d), _), _), s) ← x.run d |>.run { spare := 0 } |>.run {} |>.run s |>.run' {} |>.run' { pool }
  require (d.empty ∧ s.deferred.isEmpty) "the late claim doesn't close"; pure (a, s.terms)
/-- Batches in that the number is the sum. Returns the number's weights by card. -/
def Carried.join (y : Carried) : F (Ix → Ex) := do
  let coin ← coins; let onCard ← coins (← cards); let vector ← vectorOn (y.x.get.axes.take 1) onCard
  let all := [y.x.get, ← vectorOn [] coin, vector, ← knownOn y.a.2 y.a.1, ← knownOn y.b.2 y.b.1]
  addTerms [⟨1, all.map fun a => (a, a.axes)⟩]
  let origin := (← newDraw, 0, 0)
  modifyGet fun s => (fun card => -(coin * onCard card), { s with vectors := s.vectors.push { vector with origin } })
def closeLateDraws : D Unit := do
  let aged ← (← get).deferred.mapM fun x => do let gain ← since x.age; pure { x with table.entry := (gain * x.table ·) }
  modify ({ · with deferred := aged })
  unless aged.isEmpty do discard (closeQueries ((← get).queries.size - 1))
def weightsOnValues (t : Table) (z : Secret) : P (Table × Leaf) := do
  let shape := [← cards, t.J1, t.J2, t.rows]; require (0 ∉ shape) "rows"
  return (t, ← define "weights on z" (← weightsOn z shape))
def onPlaces (A : ℕ) (onPlace onLane : Ix → Ex) : P Leaf :=
  define "on places and lanes" (arr a < A, lane < 32; onPlace a * onLane lane)
/-- The same weights on the same axes, or the same arrays on axes of other names. -/
def sameWeights (s t : Term) (u v : Axes) : Bool :=
  let unnamed (s : Term) (u : Axes) := s.factors.map fun (a, vs) => (a.tag, vs.map (live u).idxOf)
  s.coef = t.coef ∧ (u = v ∧ s.factors.isPerm t.factors ∨ sizes (live u) = sizes (live v) ∧ u.Nodup ∧ v.Nodup ∧
    0 < volume (u ++ v) ∧ s.factors.all (fun (a, vs) => a.tag.number.isSome ∧ within vs (live u)) ∧
    (unnamed s u).isPerm (unnamed t v))
/-- Row values by their weights. -/
def claimsOn (read : List (Grid × Term × Term × Secret)) : P (List (Leaf × List (Table × Leaf))) :=
  let keyed := read.map fun (u, x, y, z) => (read.findIdx fun ((t, a, b, _) : Grid × Term × Term × Secret) =>
    u.table.A = t.table.A ∧ sameWeights x a u.along t.along ∧ sameWeights y b u.lanes t.lanes, u.table, z)
  (read.zipIdx.filter (·.2 ∈ keyed.map (·.1))).mapM fun ((t, a, b, _), i) => return (
    ← onPlaces t.table.A (a.vector t.along) (b.vector t.lanes),
    ← (keyed.filter (·.1 = i)).mapM fun (_, u, z) => weightsOnValues u z)
/-- The masks are numbers of their table's bits. Returns all claims on tables. -/
def claimsOnTables (masks : Table) (pool : Secret) (read : List (Grid × Term × Term × Secret)) :
    S (List (Leaf × List (Table × Leaf))) := do
  let c ← cards; let onMasks ← define "weights on late masks" (← weightsOn pool); let z ← rowValues masks 1 twoPower
  claim z fun z => sum card < c, j1 < masks.J1, slot < 4, plane < 11;
    onMasks [digits [(card, c), (j1, masks.J1), (slot, 4)]] * twoPower (32 * plane) * z [card, j1, 0, 11 * slot + plane]
  return (← claimsOn read) ++ [(← onPlaces 1 1 twoPower, [← weightsOnValues masks z])]
/-- A claim a b x on a matrix whose first k axes are rows. If x is carried, a number for each card takes the claim's place. -/
def LateClaim.addMatrix (s : LateClaim) : Term × ℕ × ℕ → F LateClaim | (t, k, age) => do
  let (x, axes) :: _ := t.factors | throw "matrix"
  let some y := s.named.find? (·.get == x) | throw "no such matrix"
  let x := y.get; require axes.Nodup "matrix"
  let [rows, columns] ← t.parted [axes.take k, axes.drop k] | throw "matrix"
  let gain ← since age; let b ← weightsOver (axes.drop k) columns
  if let .weight commitment part _ line := x.kind then
    require (k + line = axes.length ∧ (← cards) ∣ volume (axes.take k)) "a claim on weights parts at its line"
    let unit := if x.bits = 0 then halfPower 133 else 1; let (a, _) ← weightsOver (axes.take k) rows
    let b ← define "weights" ⟨b.1.shape, (gain * b.1 · * unit)⟩
    return { s with weights := s.weights ++ [(⟨commitment, part, x.bits, x.axes.head!.isCard⟩, a, b)] }
  require (x.carried ∧ axes = x.axes ∧ 0 < k ∧ axes.head!.isCard ∧ axes.head!.size = (← cards) ∧ 1 < (← cards) ∧
    volume axes < 2 ^ 60) "a carried tensor has bf16 numbers"
  let (onCard, rest) := (grouped rows.factors axes).partition fun w => !meets (live axes.tail) (variablesOf w)
  let a ← weightsOver ((axes.take k).filter fun v => !v.isCard ∨ v ∈ variablesOf rest.flatten) ⟨1, rest.flatten⟩
  require (splits rows.factors [([], onCard.flatten), ([], rest.flatten)] (axes.take k)) "a weight ties axes"
  let (onCard, _) ← weightsOver (axes.take 1) ⟨rows.coef, onCard.flatten⟩
  pure { s with carried := s.carried ++ [⟨y, a, b, s.next⟩], next := s.next.later
                numbers := s.numbers ++ [(← onNumber (gain * onCard [·]), s.next)] }
/-- What may add terms first. It returns the step that takes the claims on matrices.
Its own constraints have this size and read these numbers. -/
structure Lead where
  run : F (LateClaim → List (Term × ℕ × ℕ) → F LateClaim)
  (size : ℕ := 0) (returns : List Number := []) (held : List ℕ := [])
def Lead.plain (first : F Unit := pure ()) : Lead := { run := first *> pure fun x l => l.foldlM (·.addMatrix) x }
/-- **Step 3.** Carried numbers return as constraints, all terms descend, and those on the last queries close. -/
def descendLate (masks : Table) (pool : Secret) (rules : List (Exactly Tensor)) (x : LateClaim) (lead : Lead) : F LateClaim := do
  newWork (← parameters).work
  let weights ← x.carried.mapM (·.join)
  let take ← lead.run
  followChosen (rules.map (·.get)) []; closeLateDraws; gatherAges
  let gain ← since 0; let numbers ← (x.returned.zip weights).mapM (m := P) fun (y, w) => return (← onNumber (gain * w ·), y)
  let x ← take { x with numbers, tables := ← claimsOnTables masks pool (← get).shared.reverse, carried := [] }
    (← modifyGet fun s => (s.matrices, { s with matrices := [] }))
  pure { x with phi := ← define "phi" (arr ; -(← takeKnown) []) }
def lateSteps (masks : Table) (rules : List (Exactly Tensor)) (x : LateClaim) (lead : Lead)
    (queries : Array Queries) (terms : ℕ) : P (LateClaim × ℕ) := do
  let pool ← newSecret [(← cards) * masks.J1 * 4]; hint "modulo q" (masks, x)
  let reads := rules.flatMap (·.get.reads) ++ x.named.flatMap (·.get.reads) ++ x.held
  aloof (descendLate masks pool rules x lead) { least := 2 ^ 64, reads }
    { queries, terms, links := (x.named.map (·.get)).filter (·.kind matches .link ..) } { x with masks := pool }
/-- **Steps 2 and 3.** The new numbers get their room afterwards. -/
def lateClaim (masks : Table) (rules : List (Exactly Tensor)) (named : List (Exactly Atom)) (returned : List Carried)
    (lead : Lead) : D LateClaim := do
  let sheet ← newSheet "late numbers"
  let q ← drawPrime (largest (lead.size :: rules.map (·.get.size) ++ returned.map (·.x.get.size 32 + 512)))
  let x := { lead with q, phi := q, sheet, tables := [], weights := [], numbers := [], named, carried := returned
                       returned := returned.map (·.number) ++ lead.returns, next := ⟨sheet, (← sheet.state).all.key, 0⟩ }
  let (x, terms) ← modulo q (lateSteps masks rules x lead (← get).queries (← get).terms)
  modify ({ · with terms }); hint "numbers" (x, ← sheet.add [x.next.place, 8]); pure x
end Readable
