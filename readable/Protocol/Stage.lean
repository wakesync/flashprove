-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A stage (spec/PROTOCOL.md, section 7). Its caller batches in the function's constraints, and moves terms down to row values.
Pages, regions and addresses serve Protocol/Hiding; beside, more, hurried and beforeBinaryEnd serve Floats, Mixed and Chain. -/
import Protocol.Hiding.Pages
import Protocol.Hiding.PagedQueries
import Protocol.BinaryEnd
import Protocol.Syndromes
namespace Readable
open List

/-- What waits for the point at which u's masked weights are wanted: the terms of chain, parity-check matrix and pages. -/
structure OnU where
  (stage : ℕ) (chain : Reduced → PointOfU → W Unit) (syndromes : Owed) (pages : List OnPages)
structure Stages where
  /-- The masks that private outputs will take. The first root C has so many spare ones beyond a pool. -/
  spare : ℕ
  /-- By table, the row values that claims read. -/
  rowValues : Assoc ℕ (List RowValues) := {}
  /-- The fold of the stage before, and its riders: the copies and the syndromes. -/
  (before : Folded := default) (copies : List Copy := []) (syndromes : List Table := [])
  onU : Option OnU := none
  begun : ℕ := 0
  /-- Only in a class: by A, the pages of a region for prescribed and for hashed tables; all regions; terms on their labels. -/
  (pages : List (ℕ × ℕ × ℕ) := []) (regions regionCopies : List Region := []) (addressed : List Addressed := [])
  /-- The most rows of a rider, and the further masks of the last root C. -/
  (widest : ℕ := 256) (lastMasks : ℕ := 2048)
def Stages.empty (s : Stages) : Bool :=
  s.rowValues.isEmpty ∧ s.copies.isEmpty ∧ s.syndromes.isEmpty ∧ s.onU.isNone ∧ s.addressed.isEmpty
abbrev S := StateT Stages B
def keep (t : Table) (x : RowValues) : S Unit := modify fun s => { s with rowValues := s.rowValues.alter t.id (·.getD [] ++ [x]) }
/-- The row values of an open table under these weights. -/
def rowValues (t : Table) (onPlace onLane : Ix → Ex) : S Secret := do
  let x ← t.newRowValues onPlace onLane; keep t x; pure x.z
/-- The first step of an opening, which also reaches the sheet of the last u. Returns what is left of the summands beside. -/
def reduceAll (sheet : Sheet) (beside : List Summand := []) : S (List Reduced) := do
  hint "masked weights" ((← getThe QueryState).queries, (← get).onU.elim [] (·.pages))
  let all ← reduce sheet (beside := beside) (masked := (← get).before.u)
  let (masked, rode) := all.splitAt (all.length - beside.length)
  for left in masked do
    let r := left.head!
    let some x ← modifyGet fun s => (s.onU, { s with onU := none }) | throw "no u"
    require (x.stage < (← getThe QueryState).queries.size) "u isn't queried yet"
    let f := (← get).before; let point ← f.pointOf r
    x.chain r point; deferOnIndex x.syndromes point; deferOnU x.stage point
    let addressed ← x.pages.mapM (·.toAddresses f r left[1]!); modify fun s => { s with addressed := s.addressed ++ addressed }
  pure rode.flatten
/-- Paged tables give way to their regions. Those without one get one for each A. -/
def inRegions (tables : List Table) (hashed : Bool) : S (List Table) := do
  let s ← get; let ids := tables.map (·.id)
  if s.regions.isEmpty ∧ tables.all (·.paged.isNone) then return tables
  require (ids.Nodup ∧ s.regions.all fun R => R.members.all (·.id ∉ ids) ∨ R.hashed ∧ R.members.all (·.cut ∈ tables.map (·.cut)))
    "a region's tables close together"
  let tables := tables.map fun t => (s.regions.find? (·.members.any (·.id = t.id))).elim t (·.toTable)
  let (paged, plain) := tables.partition (·.paged.isSome)
  require ((← getThe Binary).hashed.all (·.id ∉ paged.map (·.id))) "a table has a root of its own"
  let new ← (paged.map (·.A)).eraseDups.mapM fun A => do
    let some (prescribed, forHashed) := s.pages.lookup A | throw "no pages"
    newRegion (paged.filter (·.A = A)) (if hashed then forHashed else prescribed) hashed
  hint "pages" new; modify fun s => { s with regions := new ++ s.regions }
  pure (plain.eraseDupsBy (·.id = ·.id) ++ new.map (·.toTable))
def takeRowValues (t : Table) : S (List RowValues) := do
  require (((← get).rowValues.getD t.id []).all fun ⟨x, _, _, _⟩ =>
    [x.J1, x.A, x.J2 * x.rows] = [t.J1, t.A, t.J2 * t.rows] ∧ x.J2 ∈ [1, t.J2]) "row values of another table"
  modifyGet fun s => ((s.rowValues.getD t.id []).sortBy (·.late ≤ ·.late), { s with rowValues := s.rowValues.erase t.id })

structure Stage where
  tables : List Placed
  (sides numbers rows : ℕ)
  A : Matrix
  /-- The committed syndromes: a table of bits, or in the last stage plain words. -/
  (Y : Table) (plain : Option Words)
  (chain : Chain) (fingerprint : Option Fingerprint) (regions : List Region)
def Stage.region (x : Stage) (t : Table) : Option Region := x.regions.find? (·.id = t.id)
/-- The widest tables get the first numbers. -/
def numbered (tables : List Table) : List Placed :=
  let sorted := tables.sortBy (·.rows ≥ ·.rows)
  let firsts := (sorted.map (·.id)).zip (starts (sorted.map fun t => t.chunks * t.blocks * block))
  tables.map fun t => ⟨t, (firsts.lookup t.id).get!⟩
/-- Layout: the syndromes' bits on (row, bit) are cut into J2 places. In wide stages and the last, a place has whole numbers. -/
def syndromeTable (A : Matrix) (sides rows most : ℕ) (last : Bool) : P Table := do
  let c ← cards; let step := 4 / Nat.gcd 4 A.width; let fit := max 1 (min rows most / A.width / step)
  let best := ((range ((fit + 1) / 2)).map fun i => step * (fit - i)).argmin fun n => ceilDiv (roundUp rows n) 32
  let J2 := ceilDiv rows best.get!
  let (J2, slots, width) := if rows ≤ most ∧ !last then (A.width, rows, 1) else (J2, roundUp (ceilDiv rows J2) step, A.width)
  pure { id := ← fresh, name := "check sums", J1 := 1, A := roundUp (A.syndromes / 16 * A.committed / sides) (c / c.gcd J2), J2,
         slots, width, hashed := true }

/-- **Step 1**, root A, which also takes the tables laid since; the challenges of chain and fingerprint; and of step 2,
that the copies fold to u. The last stage has one side. -/
def beginStage (tables laid : List Table) (last := false) : S Stage := do
  commitSigns
  require (laid.all fun t => t.paged.isNone ∨ t.id ∉ tables.map (·.id)) "laid too late"
  let c ← cards
  let (before, copies, riders, most) ← modifyGet fun s =>
    ((s.before, s.copies, s.copies.map (·.pieces) ++ s.syndromes, s.widest), { s with begun := s.begun + 1 })
  let tables ← inRegions tables false; let s ← get
  let among (all : List Region) := filterMap fun t : Table => all.find? (·.id = t.id)
  let regions := among s.regions tables ++ among s.regionCopies riders
  let tables := numbered (tables ++ riders); let sides := if last then 1 else 2
  let numbers := roundUp (tables.map fun t => t.chunks * t.blocks * block).sum (c * 2 * block)
  let A ← pickMatrix numbers
  let Y ← syndromeTable A sides (largest (tables.map (·.rows))) (min most 256) last; let rows := Y.J2 * Y.rows / A.width
  require (wellLaid tables A Y c sides rows) "layout"; require (Y.slots * Y.width = Y.rows) "Y has unused rows"
  hint "syndromes" ((tables, sides, numbers, rows), A, Y)
  let plain ← if last then commitWords "last stage" [(Y.A, rows * 32)] else pure []
  hashTables (copies.map (·.pieces) ++ (if last then [] else [Y]) ++ (← inRegions laid true)) (rootA := true)
  let chain ← drawChain tables
  let fingerprint ← drawFingerprint tables copies
  for copy in copies do keep copy.whole (← foldsToU copy before)
  pure { tables, sides, numbers, rows, A, Y, plain := plain.head?, chain, fingerprint, regions }

/-- By table, G and the chain's row values; and the weights on the chain's second sums. -/
structure AfterRootC where
  (grams : List (List Secret)) (chained : List Secret) (onSums : Ix → Ix → Ex) (more : List Secret)
/-- The sheet of root C first takes the rows' values of openings. -/
def beginRootC (beside : List Summand := []) : S (Sheet × List Reduced) := do
  let sheet ← newSheet "subset sums"; pure (sheet, ← reduceAll sheet beside)
/-- Names values for the prover, as hint does. -/
structure Unseen
def unseen {α : Type} (_name : String) (_values : α) : Unseen := {}
/-- **Step 4**, root C, and the tests of chain, fingerprint and entry constraints. The caller may still claim on row values. -/
def Stage.rootC (x : Stage) (sheet : Sheet) (more : List (ℕ × Unseen) := []) : S AfterRootC := do
  require (← get).onU.isNone "the last u is open"
  sheet.addPool ((← parameters).pool + x.plain.isSome.toNat * (← get).lastMasks)
  let fingerprint ← layRootC x.fingerprint sheet x.plain.isSome
  if (← get).begun = 1 then sheet.addSpare ((← get).spare + (← parameters).pool)
  let more ← more.mapM fun (n, values) => do hint "more" values; sheet.addShared n
  hint "chain sums" x; let Z ← sheet.addChain x.tables
  sheet.commit
  let fingerprint ← fingerprint.mapM (·.drawPoint)
  let (chained, onSums) ← x.chain.test Z x.tables
  for f in fingerprint do for (t, z) in ← f.claimOnRows do keep t z
  let grams ← x.tables.mapM fun t => do
    if let some R := x.region t.toTable then R.entryConstraints else return [← entryConstraints t.toTable]
  pure ⟨grams, chained, onSums, more⟩

/-- Weights on the plain words (row, lane) of a place. -/
def onWords (onRow onLane : Arr) : Arr :=
  arr j < onRow.size * 32; sum row < onRow.size, lane < 32; same j (32 * row + lane) * onRow [row] * onLane [lane]
/-- Batches in, under weights ζ, that u A' + (the total weight) d' is the fold of the syndromes, and the same for the samples. -/
def Stage.checkSyndromes (x : Stage) (f : Folded) (y : OneRow) (lanes : Outcome) : S Owed := do
  let (ζ, onSide, owed) ← weighSyndromes x.A x.Y.A f y lanes
  if let some words := x.plain then
    words.claim (arr q < x.Y.A; -ζ [q]) f.onCard (onWords (arr row < x.rows; onSide * f.lambda [row]) f.onLane); words.close
  else minusSpelled x.Y x.A.width f onSide (← rowValues x.Y (ζ [·]) (f.onLane [·]))
  pure owed

/-- Batches in by a sum-check that all words, with the padding, are bits. -/
def Words.closeAsBits (words : Words) : O Unit := do
  let c ← cards
  let weights := [← coinsByCard [], ← coinArray [words.rows], (← eqCoins words.run).1, (← eqCoins words.width).1]
  let squares : Summand := { dims := stacked [c, words.rows, words.run, words.width], byCard := true,
                             known := weights.mapIdx fun i w => ([i], w), unknown := [([0, 1, 2, 3], 2)] }
  hint "bits of words" words
  let [r] := (← move [squares]).left | throw "bits"
  for (coef, w) in [(-1, weights), (r.coef, r.weights)] do
    words.claim (arr q < words.rows * words.run; sum row < words.rows, i < words.run;
      same q (words.run * row + i) * coef * w[1]! [row] * w[2]! [i]) w[0]! w[3]!
  words.close
/-- No stage follows the last, so its copy is committed one bit to a word. Batches in that it folds to u, its fingerprint,
and that it is bits. -/
def lastCopy (copy : Copy) (f : Folded) : S Unit := do
  let t := copy.whole; hint "plain copy" t
  let [words] ← commitWords "last stage" [(t.places, t.rows * 32)] | throw "words"
  let (onPlace, _) ← eqCoins t.places 1
  let coin ← minusU copy.queried (onPlace [·])
  words.claim (arr q < t.places; coin * onPlace [q]) f.onCard (onWords (← onCopyRows copy f.lambda) f.onLane)
  lastFingerprint copy words
  words.closeAsBits

/-- **Steps 5 and 6**, with root E: u, the bits of all ranges and the folded rows of openings. -/
def Stage.fold (x : Stage) (read : AfterRootC) (hurried : List ℕ := []) : S (Folded × List LeftOnU) := do
  let c ← cards; let cardsOfSide := c / x.sides
  let rootE ← newSheet "u" (grain := 2 * block) (maskedWeights := if x.regions.isEmpty then 1 else 2)
  let u ← rootE.add [x.sides, x.numbers / block, block / c]
  addFolds rootE
  let rowValues ← x.tables.mapM (takeRowValues ·.toTable)
  let grams := x.tables.zip (starts (read.grams.map length))
  let paged := grams.filterMap fun y => (x.region y.1.toTable).map (y, ·)
  let onMembers ← paged.mapM (·.2.members.mapM takeRowValues)
  let (claims, products) := (← (paged.zip onMembers).mapM (m := P) fun (y, zs) => y.2.takeClaims zs x.rows).unzip
  let known := (x, read, rowValues, paged.zip claims); hint "grams" known
  let two ← twoRows read.grams.flatten (x.tables.zip (read.chained.zipWith (· :: ·.map (·.z)) rowValues)) x.rows products
  hint "two rows" (known, two); let one ← oneRow two x.A (5 + log2 cardsOfSide)
  hint "one row" (known, two, one); let lanes ← bindLanes one cardsOfSide
  let left := lanes.left.head!; hint "u" (x, u, one.lambda, left)
  rootE.commit
  let [high, low, _] := left.points | throw "lanes"
  let f : Folded := { x with u, lambda := one.lambda, onCard := left.weights[2]!, onLane := ← eqArray (low ++ high) 32 }
  let syndromes ← x.checkSyndromes f one lanes
  hint "weights on u" (known, two, one, left, f, syndromes)
  f.absent
  let onChunks ← f.weighValues rowValues two one left hurried
  let onSquares (gram : ℕ) k := one.ofQ * two.onSquares (gram + k); let onTotals (gram : ℕ) k := one.ofL * two.onTotals (gram + k)
  (grams.filter (x.region ·.1.toTable |>.isNone)).forM (m := P) fun (t, gram) =>
    f.weighGram t (left.coef * onSquares gram 0) (left.coef * onTotals gram 0)
  let pages := ((paged.zip claims).zip (two.onValues.drop x.tables.length)).map fun ((((t, gram), R), claims), r) =>
    ⟨R, t.first, claims, r, left, one.ofL, onSquares gram, onTotals gram⟩
  -- The chain's part of u's masked weights, at a point.
  let chain (r : Reduced) (point : PointOfU) : W Unit := do
    let v ← x.chain.byBlock read.onSums f.onLane r.weights[0]! (r.points[2]!.take (log2 (block / c)))
    for (t, w) in x.tables.zip onChunks do
      addKnown (sum side < x.sides, j1 < t.J1, j2 < t.J2, b < t.blocks;
        r.coef 1 * w.onChunk side j1 j2 * w.onChain * point.high [side, t.blockAt j1 j2 b] * v [b])
  let stage := (← getThe QueryState).queries.size
  modify ({ · with before := f, onU := some ⟨stage, chain, syndromes, pages⟩ })
  pure (f, onChunks)
/-- The copy of a region gives way to those of its members. -/
def Stage.handOn (x : Stage) (copy : Copy) : S (List Copy) := do
  let some R := x.region copy.source.get! | pure [copy]
  let (R, members) ← R.copy copy; modifyGet fun s => (members, { s with regionCopies := R :: s.regionCopies })
/-- **Step 7.** Returns the copies of the prescribed tables, which the next stage closes. -/
def Stage.query (x : Stage) (f : Folded) : S (List Copy) := do
  openColumns
  let copies ← queryColumns f x.A.g (← get).widest x.plain.isSome
  modify fun s => { s with copies, syndromes := [x.Y], regionCopies := [] }
  if x.plain.isSome then copies.forM (lastCopy · f); modify ({ · with copies := [], syndromes := [] })
  openFolded
  let own ← (copies.filter (·.source.isSome)).flatMapM x.handOn
  hint "members" (← get).regionCopies; pure own

/-- Narrow riders make the last stage's plain words fewer. -/
def narrowRiders : S Unit := modify ({ · with widest := 60 })
def ridersAlone (last := false) : S Unit := do
  require ((← get).copies.all (·.source.isNone)) "copies still need their constraints"
  let x ← beginStage [] [] last; discard (x.query (← x.fold (← x.rootC (← beginRootC).1)).1)
/-- Behind a stage of riders alone: the last stage, the binary end, and an opening in which the deferred terms close. -/
def endStages (beforeBinaryEnd : P Unit := pure ()) : S Unit := do
  ridersAlone (last := true)
  endBinary beforeBinaryEnd
  let values ← newSheet "values"
  discard (reduceAll values)
  let onQueries ← offsetsByAddress (← get).regions (← closeQueries)
  closeIndex; closeAddressed ((← get).addressed ++ onQueries) (← get).regions.length; modify ({ · with addressed := [] })
  reducePlain values (wordsOnly := true)
  endOpening values (masks := 1024)
end Readable
