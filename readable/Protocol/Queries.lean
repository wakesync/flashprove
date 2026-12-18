-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The column queries, the copies, and the terms deferred on the queries (spec/PROTOCOL.md, section 7, step 7, and section 10). -/
import Protocol.Tensor
import Protocol.Index
namespace Readable
open KL List

/-- An offset has six bits. -/
def offsets : ℕ := 64
/-- A stage's column queries: n offsets. The first lie on (group, side), and pick one place (j = 1) from each group of g. -/
structure Queries extends Folded where
  (g n : ℕ)
  /-- D(b, d) is 1 if offset b is d. -/
  D : Leaf
  /-- By table: 1 at ((side, chunk, group), (side, place)) if that place is queried. -/
  picks : List (ℕ × Leaf)
  /-- The weights that copies put on u at the queried places, by offset. -/
  onCopies : List (Ix → Ex) := []
  /-- The strings behind D. -/
  drawn : Coin := default
deriving Inhabited
/-- The number of the offset that picks a place of t. -/
def Queries.offset (q : Queries) (t : Placed) (side chunk group : Ix) : Ix :=
  q.sides * (↑(t.first / q.g) + (t.blocks * block / q.g) * chunk + group) + side
/-- **A deferred term**: the sum over all indices x of weight(x) table(row(x), d mod g), where d is offset number offset(x). -/
structure QueryTerm where
  stage : ℕ
  shape : List ℕ
  (offset row : List Ix → Ix)
  weight : List Ix → Ex
  table : Arr
  /-- A further weight, by offset, which stays an operand of its own. -/
  apart : Option Leaf := none
  /-- If the queried table lies in pages: its copy, and the chunk. Then offsets count within a page (Protocol/Hiding). -/
  paged : Option (Copy × (List Ix → Ix)) := none
  /-- In a late claim, the number of sum-checks before it. -/
  age : ℕ := 0
structure QueryState where
  queries : Array Queries := #[]
  (deferred : Array QueryTerm := #[]) (terms : ℕ := 0)
  /-- The links of copies to their sources (Protocol/Copies); terms counts the terms deferred on them. -/
  links : List Atom := []
def QueryState.empty (s : QueryState) : Bool := s.deferred.isEmpty ∧ s.queries.all (·.onCopies.isEmpty)
abbrev D := StateT QueryState I
def defer (x : QueryTerm) : D Unit := do
  let age := (← lateFactors).elim 0 length; modify fun s => { s with deferred := s.deferred.push { x with age } }
def queriesOf (stage : ℕ) : D Queries := return (← get).queries[stage]!
def picks (d : Queried) : D Leaf := return ((← queriesOf d.stage).picks.lookup d.table.id).get!

/-! ## Step 7 -/
def divisors (n : ℕ) : List ℕ := (range' 1 n).filter (n % · = 0)
/-- The copy of these queried places, end to end in J1 runs. A place is cut into pieces. Planes the source lacks are 0. -/
def newCopy (name : String) (queried : List Queried) (J1 pieces slots width : ℕ) (source : Option Table) (like := source) :
    P Copy := do
  let places := (queried.map (·.count)).sum; let A := places / J1; let align := if pieces > 1 then 4 else like.elim 4 (·.align)
  require (J1 ∣ places ∧ 0 < A ∧ pieces ∣ slots ∧ 0 < slots * width ∧ 0 < align ∧
    (pieces = 1 ∨ 4 ∣ slots / pieces * width)) "copy"
  let whole : Table := { id := ← fresh, name := "copy of " ++ name, J1, A, J2 := 1, slots, width, align, hashed := true,
                         rules := like.elim [] (·.rules), zeros := source.elim 0 (width - ·.width) }
  pure ⟨whole, { whole with J2 := pieces, slots := slots / pieces }, source, queried, none⟩
/-- The queried places of these tables, end to end. -/
def queriedOf (g stage : ℕ) (ts : List Placed) : List Queried := let count (t : Placed) := t.chunks * ceilDiv t.A g
  ts.zipWith (fun t first => ⟨t, first, count t, stage⟩) (starts (ts.map count))
/-- A copy for each prescribed table and each kind of coded tables, and one for all others.
Syndromes are as wide as a stage's widest table, so copies go in pieces of at most 'widest' rows, but for the last.
The cost only picks a layout. -/
def copiesOf (tables : List Placed) (g stage widest : ℕ) (last : Bool) : P (List Copy) := do
  let count (t : Placed) := t.chunks * ceilDiv t.A g; let drawsOf := queriedOf g stage
  let (hashed, prescribed) := tables.partition (·.hashed); let (hashed, coded) := hashed.partition (·.coded.isEmpty)
  let width (t : Placed) (pieces : ℕ) := if pieces = 1 then t.width else roundUp t.width (4 / (t.slots / pieces).gcd 4)
  let pieces (t : Placed) := ((divisors t.slots).find? fun k => t.slots / k * width t k ≤ widest).getD t.slots
  require (!last || coded.isEmpty) "plain words have no entry constraints"
  let along := (← parameters).copyAlong
  let own ← prescribed.mapM fun t => do
    let cost (J1 : ℕ) : ℚ := let A := count t / J1
      if 0 < along ∧ 4 * along < count t then max (A / along : ℚ) (along / A) * if A % 64 > 0 then 2.718 else 1
      else (J1 * (400 + roundUp A block - A) + if count t > 2 ^ 15 then A else 0 : ℕ)
    let runs := if t.keepsChunks then t.J1 else ((divisors t.chunks).argmin cost).get!
    newCopy t.name (drawsOf [t]) runs (pieces t) t.slots (width t (pieces t)) t.toTable
  let alike (s t : Placed) := (s.slots, s.width, s.rules, s.coded) == (t.slots, t.width, t.rules, t.coded)
  let own := own ++ (← (coded.eraseDupsBy alike).mapM fun t => newCopy "coded tables" (drawsOf (coded.filter (alike t))) 1
    (if width t (pieces t) = t.width then pieces t else 1) t.slots t.width none t.toTable)
  if hashed.isEmpty then return own
  let rows := (hashed.map (·.rows)).foldl max 0
  let pieces := if last then 1 else ceilDiv rows widest
  pure (own ++ [← newCopy "hashed tables" (drawsOf hashed) 1 pieces pieces (roundUp (ceilDiv rows pieces) 4) none])
/-- After a work, draws the offsets. More errors than the stage allows are all missed with chance at most 2 ^ -113. -/
def drawOffsets (f : Folded) (g : ℕ) : D Queries := do
  require (g ∈ [16, 32, 64]) "groups"
  work (← parameters).queryWork
  let groups := f.numbers / g; let n := roundUp (groups * f.sides) (block * (← cards))
  let k ← rawStrings (3 * n / 128) (risk := 1 / 2 ^ 113)
  let D ← made "bytes of a draw" k (.bytes n offsets true)
  let picks ← (f.tables.sortBy (·.first ≤ ·.first)).mapM fun t => do
    pure (t.id, ← made "draw from" k (.lot ⟨f.sides, t.J1, t.J2, t.A, g, 1, groups, t.first / g, t.blocks * block / g, true⟩))
  let q := { f with g, n, D, picks, drawn := k }; modify fun s => { s with queries := s.queries.push q }; pure q
def queryColumns (f : Folded) (g widest : ℕ) (last : Bool) : D (List Copy) := do
  let stage := (← get).queries.size; let q ← drawOffsets f g
  let copies ← copiesOf f.tables g stage widest last; hint "copies" (q, copies); pure copies

/-! ## Step 2: a copy folds to u -/
/-- Draws a coin for each side, and adds -coin x onPlace x u at the queried places. These weights of u are masked (deferOnU). -/
def minusU (queried : List Queried) (onPlace : Ix → Ex) : D Coin := do
  let stage := queried.head!.stage; let q ← queriesOf stage
  let coin ← coins q.sides
  let weights := queried.map fun ⟨t, first, _, _⟩ b => sum side < q.sides, j1 < t.J1, j2 < t.J2, i < ceilDiv t.A q.g;
    -same b (q.offset t side (t.J2 * j1 + j2) i) * coin side *
      onPlace (first + digits [(j1, t.J1), (j2, t.J2), (i, ceilDiv t.A q.g)])
  modify fun s => { s with queries := s.queries.modify stage fun q => { q with onCopies := q.onCopies ++ weights } }
  pure coin
/-- The fold's weights on rows, on the rows of a copy. -/
def onCopyRows (c : Copy) (lambda : Arr) : W Leaf :=
  let widest := (c.queried.map (·.table.rows)).foldl max 0
  define "on a copy's rows" <| arr row < c.whole.rows; match c.source.filter (·.width < c.whole.width) with
    | some t => sum slot < t.slots, plane < t.width; same row (c.whole.width * slot + plane) * lambda [t.width * slot + plane]
    | none => sum r < min widest c.whole.rows; same row r * lambda [r]
/-- Batches in that each place of the copy folds to u at the place that it copies. Each piece of a run gets a coin, and
only the first is used. Returns the row values that the claim reads. -/
def foldsToU (c : Copy) (before : Folded) : D RowValues := do
  let t := c.whole; let n := (← cards) / before.sides
  let onChunk ← coins c.pieces.chunks; let (onA, _) ← eqCoins t.A 1
  let onRun (j1 : Ix) := onChunk (c.pieces.J2 * j1)
  let onPlace ← define "on a copy's places" (arr x < t.places; sum j1 < t.J1, a < t.A; same x (t.A * j1 + a) * onRun j1 * onA [a])
  let coin ← minusU c.queried (onPlace [·])
  let onRow ← onCopyRows c before.lambda; let x ← t.newRowValues (onA [·]) (before.onLane [·])
  claim x.z fun z => sum side < before.sides, card < n, j1 < t.J1, row < t.rows;
    coin side * before.onCard [card] * onRun j1 * onRow [row] * z [n * side + card, j1, 0, row]
  pure x
/-- The copies' weights on u, at the point x. All groups first count as whole. In a table's last groups, if these have only
m < g places, the offset counts mod m, and a further term mends that. -/
def deferOnU (stage : ℕ) (x : PointOfU) : D Unit := do
  let q ← queriesOf stage; let g := q.g; let shape := [q.numbers / block, block / g, q.sides]
  let onCopies ← define "weights of copies" (arr b < q.n; total (q.onCopies.map (· b)))
  modify fun s => { s with queries := s.queries.modify stage ({ · with onCopies := [] }) }
  defer { stage, shape, offset := fun i => digits (i.zip shape), row := (·[1]!), weight := fun i => x.high [i[2]!, i[0]!],
          table := arr group < block / g, d < g; x.low [g * group + d], apart := onCopies }
  for t in q.tables.filter (·.A % g ≠ 0) do
    let m := t.A % g; let first : Ix := ↑(t.A % block - m)
    let mend ← define "weights on draws" <| arr d < g;
      (sum turns < ceilDiv g m, rest < m; same d (m * turns + rest) * x.low [first + rest]) - x.low [first + d]
    let offset (i : List Ix) := q.offset t i[0]! (t.J2 * i[1]! + i[2]!) ↑(t.A / g)
    defer { stage, shape := [q.sides, t.J1, t.J2], offset, row := fun _ => 0, table := arr _group < 1, d < g; mend [d],
            weight := fun i => x.high [i[0]!, t.blockAt i[1]! i[2]! ↑(t.blocks - 1)] * onCopies [offset i] }

/-! ## The closing -/
def QueryTerm.room (x : QueryTerm) : ℕ := 2 ^ log2 x.table.shape.head!
/-- The terms' tables, each on all offsets, are stacked as T(row, d). Returns each one's first row too. -/
def stackTables (queries : Array Queries) (terms : List QueryTerm) : P (Leaf × List ℕ) := do
  let firsts := (terms.map (·.room)).scanl (· + ·) 0
  let tables ← terms.mapM fun x => let g := queries[x.stage]!.g; define "table of a draw" <|
    arr r < x.table.shape.head!, d < offsets; sum high < offsets / g, low < g; same d (g * high + low) * x.table [r, low]
  return (← define "tables of draws" <| arr row < firsts.getLast!, d < offsets;
    total (tables.zipWith (fun t first => sum r < t.shape.head!; same row (first + r) * t [r, d]) (firsts.map num)), firsts)
/-- A stage's terms, as weights on the offsets' numbers b. -/
def Queries.summands (q : Queries) (terms : List QueryTerm) (paged : Bool) : P (List Summand) := do
  let C ← cards
  let onOffsets (l : List QueryTerm) := define "weights on bytes" <| arr b < q.n;
    total (l.map fun x => .overAll x.shape fun i => same b (x.offset i) * x.weight i)
  let summand (weights : List Leaf) : Summand := { dims := stacked [C, q.n / C], byCard := true, unknown := [([0, 1], 1)],
                                                   known := weights.map fun w => ([0, 1], fun i => w [C * i[1]! + i[0]!]) }
  let (onU, others) := terms.partition (·.apart.isSome)
  pure (summand [← onOffsets others] :: (← onU.mapM fun x => return summand [x.apart.get!, ← onOffsets [x]]) ++
    if paged then [{ summand [] with unknown := replicate 2 ([0, 1], 1) }] else [])
/-- Each stage's D at its point on b and the point on d. -/
def drawsAt (stages : List (Queries × List Reduced)) (onOffset : List Coin) : P Leaf := do
  let values ← stages.mapM fun (q, left) => define "a draw at the point" <| arr ;
    sum b < q.n, d < offsets; eqAt left.head!.points.flatten b * eqAt onOffset d * q.D [b, d]
  feed (← define "draws at the point" (arr i < values.length; total (values.mapIdx fun j x => same i j * x [])))
/-- One sum-check over (row, d) leaves weights on b, and one over b leaves each stage's D at one point, which the verifier
computes. No term is on a stage before the first. The weights of terms on pages are masked. Returns these terms, each with the
point on b at which its weights are owed. -/
def closeTerms (queries : Array Queries) (deferred : List QueryTerm) (firstStage : ℕ) : O (List (QueryTerm × List Coin)) := do
  require (deferred.all (firstStage ≤ ·.stage)) "a term on early queries"
  let terms := deferred.sortBy (·.room ≥ ·.room); let stages := queries.toList.zipIdx.drop firstStage
  let (T, firsts) ← stackTables queries terms
  -- T x M, where M(row, d) adds weight(x) D(offset(x), d) over the x of that row. Then weights(b) x D(b, the point on d).
  hint "on tables" (queries, terms.zip firsts)
  let first := (← move [{ dims := stacked T.shape, known := [([0, 1], T)], unknown := [([0, 1], 1)] }]).left.head!
  let onRows ← define "on rows" (arr row < firsts.getLast!; first.coef * first.eq 0 row)
  let (paged, terms) := (terms.zipWith (fun x (first : ℕ) => { x with weight := fun i => x.weight i * onRows [first + x.row i] })
    firsts).partition (·.paged.isSome)
  let summands ← stages.mapM (m := P) fun (q, stage) => q.summands (terms.filter (·.stage = stage)) (paged.any (·.stage = stage))
  hint "on offsets" ((stages.map fun (q, stage) => (q, paged.filter (QueryTerm.stage · = stage))).zip summands, first.points[1]!)
  let second := (summands.map length).splitLengths (← move summands.flatten).left
  let values ← drawsAt ((stages.map (·.1)).zip second) first.points[1]!
  addKnown (total (second.mapIdx fun i left => total (left.map (·.coef * values [i]))))
  pure (paged.map fun x =>
    let r := second[x.stage - firstStage]!.getLast!; ({ x with weight := (r.coef 1 * x.weight ·) }, r.points.flatten))
def closeQueries (firstStage := 0) : D (List (QueryTerm × List Coin)) := do
  let s ← modifyGet fun s => (s, { s with deferred := #[] }); closeTerms s.queries s.deferred.toList firstStage
end Readable
