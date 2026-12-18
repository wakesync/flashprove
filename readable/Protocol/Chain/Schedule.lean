-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch of long requests in bf16 (spec/LONG.md, sections 5 and 10). -/
import Protocol.Chain.Layer
import Protocol.Chain.Ends
import Protocol.Chain.Run
import Protocol.Chain.Link
namespace Readable.Chain
open List
open Model hiding probed report judge layer attention
open Bfloat hiding attention stages batchText seating
variable [M : Far]

/-- A stage. So many of its exact constraints are older than the stage before. The tables in early get a root ahead of it.
A layer's stage carries the sums of its pairs, which weigh these values. -/
structure Step extends Plan where
  (older : ℕ) (early : List ℕ := []) (pairs : Option (String × Region × Tensor) := none)
def Step.bare (x : Step) : Plan := { x.toPlan with due := [] }
/-- Exact constraints on held tables are due at once. -/
def step (older : Array Tensor) (more : Closing) (behind : Grid → Bool := fun _ => true) (outputs : List Output := [])
    (held : List ℕ := []) (last := false) : X Step := do
  let x ← plan more behind outputs last held
  pure { x with older := older.countP (·.reads.any (· ∈ x.closing.map (·.table.id) ++ x.opened)) }
/-- **The head**: a stage for each turn. Score words stay open until G and K are told,
so early ones have roots of their own. -/
def head [Seating] (Y : Marked) (x : Tensor) (sums : Option Grid) : X (List Step) := do
  require (M.piece ∣ positions ∧ 32 ∣ M.piece ∧ 0 < M.piece ∧ M.terms.prompted.isNone ∧ M.terms.shut = 0) "pieces"
  let older := (← get).exact; let n ← norm "last" "" x
  let (next, chosen, allClear, bits) ← answers Y n sums (wait := 0)
  let mut earlier := []; let mut scores := []; let mut steps := []
  for turn in range turns do
    let ([margins, noise, ceiling, s], rows) ← judge Y n chosen next allClear turn | throw "judge"
    let left := turns - 1 - turn; scores := scores ++ [s]
    let both ← if left = 0 then ([·]) <$> totals scores else pure []
    let y ← step older { tables := margins :: earlier } (·.table.id = n.words.table.id)
      ((if turn = 0 then [⟨"reveal", 0, slot, [], [("verdict", 0, bits)]⟩] else []) ++ rows :: both)
    steps := steps ++ [{ y with early := if left > 1 then [s.table.id] else [] }]
    earlier := noise :: ceiling :: if left = 1 then [s] else []
  pure steps
def together : ℕ := if isTotal then 6 else 13
/-- **The function.** Layers, head and all other tables close first. Two stages without tables let the last advice close.
Behind the chain the held tables close, some layers a stage. Returns also the marks on the rows. -/
def schedule [Seating] (numbers : List ℕ) : X (List Table × List Step × List Step) := do
  let C ← common; let Y ← markRows; let marks ← takeUnhashed; let embedding ← weight "embedding/lines"
  let mut x : Tensor ← Model.lines "embedded" Y.hot embedding; let mut made : Closing := { weights := [embedding] }
  let mut sums := none; let mut held := []; let mut steps := []
  for (number, i) in numbers.zipIdx do
    let name := s!"layer{i}"; let older := (← get).exact; let n ← norm name "1" x
    closeAfter 2 { tables := [n.words] }; sums ← probed Y n i sums (wait := 0)
    let (o, values, region, tables) ← attention name C n number; let (y, t) ← layer name n o made
    let ids := tables.map (·.table.id)
    steps := steps ++ [{ ← step older {} (·.table.id ∉ ids) (held := ids) with pairs := (name, region, values) }]
    x := y; made := { tables := [t] }; held := held ++ [(region, tables)]
  steps := steps ++ (← head Y x sums)
  modify ({ · with waiting := [{}] }); let left ← getThe Relation; let ids := held.flatMap (·.2.map (·.table.id))
  let others ← step #[] ⟨(left.tables.map (·.toGrid)).filter (·.table.id ∉ ids), left.weights⟩ (last := true)
  steps := steps ++ [others, ← step #[] {}, ← step #[] {}]
  held.forM (·.1.bound)
  let late ← (held.toChunks together).mapM fun group => step #[] { tables := group.flatMap (·.2) }
  let s ← get; let r ← getThe Relation
  require (s.exact.isEmpty ∧ r.rules.isEmpty ∧ r.tables.isEmpty ∧ (r.unhashed ++ s.unchecked).isEmpty)
    "a constraint is never batched in"
  pure (marks, steps, late)
def function (numbers : List ℕ) : X (List Table × List Step × List Step) := do @schedule _ (← seating) numbers

def Region.reads (r : Region) : List ℕ := [r.q, r.k, r.rows].map (·.table.id) ++ [r.picked, r.live, r.far].flatMap (·.reads)
/-- Implicit sums count as weights. But only their layer's stage reads them, which fixes them, and no prescribed table.
Constraints over the prime may also read the prescribed tables that close. -/
def Step.fits (x : Step) (all : List Site) (integers numbers : List ℕ) : Bool :=
  let others := numbers.removeAll (x.pairs.toList.map (·.2.1.number))
  x.due.flatMap (·.reads) ⊆ integers ++ x.closing.map (·.table.id) ++ x.stays ∧ (x.exact.flatMap (·.reads)).all (· ∉ others) ∧
  x.sites.all (fun y => ((y.S :: y.mask.toList).flatMap (·.reads)).all (· ∉ if y.table.table.hashed then others else numbers)) ∧
  x.pairs.all fun (_, r, values) => r.reads ⊆ x.stays ∧ blind all 8 values.terms ∧ values.reads ⊆ x.stays ++ x.loose

variable [Q : Seating] (own : String → Own) (held : List ℕ)
/-- Between stages: what clients were told, the function's open tables, the carried sums with their tables of folded values,
and the newest of these with its constraint. -/
structure Course where
  (told : Told := {}) (stays : List ℕ := []) (carried : List (Region × Fold × Table) := [])
  (newest : List Table := []) (rules : List Tensor := [])
/-- These close behind their layer's codes of k. -/
def Course.keys (a : Course) (beside : List ℕ) : List Table := (a.carried.filter (·.1.k.table.id ∈ beside)).map (·.2.2)
def Course.all (a : Course) (stays := a.stays) : List ℕ := stays ++ (a.keys stays).map (·.id)
def tellWithin (told : Told) (region : Option ℕ) (x : Due) (outputs : List Output) : L (List Copy × Told × Option Fold) :=
  (fun y => (y.1, y.2.1.1, region.elim none fun _ => y.2.1.2.map (foldOf ·.1))) <$>
    exactStageWith x (told.step own outputs) (carrying region held)
def foldKeys (fold : Option Fold) : String × Region × Tensor → X ((Region × Fold × Table) × Tensor) | (name, r, values) => do
  let some fold := fold | throw "no sums are carried"
  let (r, t, rule) ← foldValues name r values (← fold.residues)
  require (rule.reads ⊆ t.id :: values.reads ∧ r.keys.reads ⊆ t.id :: r.reads ∧ r.keys.axes ⊆ tokens ++ Bfloat.heads) "keys"
  pure ((r, fold, t), rule)
def Course.fold (a : Course) (named : List Atom) (fold : Option Fold) (pairs : String × Region × Tensor) : Y Course := do
  let (c, rule) ← foldKeys fold pairs; hint "second tables" ([c.2.2], [rule], named)
  pure { a with carried := a.carried ++ [c], newest := [c.2.2], rules := [rule] }
/-- Held tables get a root of their own. The stage also closes the chain's own tables in first. -/
def Step.run (first : List Table) (a : Course) (x : Step) : Y Course := do
  let n := x.older + ((← get).1.copies.flatMap (·.exact)).length; let region := x.pairs.map (·.2.1.number)
  let (z, copies) ← x.bare.completed; let named := (← get).1.named.filter fun a => a.carried → a.reads ⊆ x.stays ++ x.loose
  let ids := z.closing.map (·.table.id); let closing := first ++ z.closing.flatMap fun t => t.table :: a.keys [t.table.id]
  require (z.exact.flatMap (·.reads) ⊆ named.flatMap (·.reads) ++ ids ++ copies ++ (x.stays ++ region.toList) ∧
    closing.all (·.id ∉ a.all x.stays) ∧ a.carried.all fun (r, _) => r.k.table.id ∈ ids ++ x.stays → r.k.table.id ∈ a.stays)
    "open tables"
  hint "second tables" ((z.closing.drop x.closing.length).map (·.table), z.exact, named)
  let (early, ahead) := x.ahead.partition (·.id ∈ x.early); unless early.isEmpty do hashTables early
  let (hold, laid) := (ahead ++ z.behind).partition (·.id ∈ held)
  let (copies, told, fold) ← tellWithin own (a.all held) a.told region ⟨closing, laid, a.newest ++ hold, x.due,
    (z.exact.take n ++ a.rules ++ z.exact.drop n).map .mk, named.map .mk, z.opened, copies, z.lasting, (· ∈ a.all x.stays)⟩
    x.outputs
  let a : Course := ⟨told, x.stays, a.carried, [], []⟩
  let a ← x.pairs.elim (pure a) (a.fold named fold); takeCopies z.closing copies; pure a
/-- Nothing waits for its root, and these layers' tables are open. -/
def Course.ready (a : Course) (regions : List Region) : Y Unit := do
  require (a.newest.isEmpty ∧ (← get).1.copies.isEmpty ∧ (← get).2.tables.isEmpty ∧ regions.flatMap (·.reads) ⊆ a.stays) "held"
/-- The prime's stage and the run, behind the last copy with constraints. -/
def chain (regions : List Region) (folds : List (Exactly Tensor × Fold)) : L ((List Table × End × OnPairs) × Sheet) := do
  let T ← tiling; let cells ← primeStage T ⟨folds, unseen "lows" regions⟩ held; pure (← run T regions cells, cells.sheet)
/-- The link's terms and row values are on these tables. -/
def joinOn (w : OnPairs) (regions : List (Region × ℕ)) : F Unit := do
  let before := (← getThe Stages).rowValues; joinLayers w regions; let s ← get
  require ((s.waiting ++ s.large).all (·.factors.all (·.1.reads ⊆ held))) "a term reads what has closed"
  openOn fun i => i ∈ held ∨ !(before.getD i []).isEmpty
def joined (w : OnPairs) (first : List Table) (a : Course) (x : Step × List (Region × ℕ)) : Y Course := do
  a.ready (x.2.map (·.1)); joinOn a.stays w x.2; x.1.run own held first a
def wideStart : S Unit := do modifyThe Binary ({ · with closings := 3 }); modify ({ · with widest := 384 })
def finishing (x : End) : L Unit := do narrowRiders; closeLarge; advisedRiders.run' (← get); endStages (endThird x)

def stages : Y (List OwnCheck) := do
  require (supported ∧ M.frame.turns = positions ∧ parts * positions = M.terms.rows ∧ parts ∣ seated.length ∧ parts ≤ 16 ∧
    g ∈ [256, 512] ∧ M.slots = 2 ∧ M.spans = 256 ∧ 8 ∣ M.frame.heads ∧ !M.packed ∧ seated.Nodup ∧ M.terms.question ≠ 0) "frame"
  wideStart; let kept ← declareAll; let numbers ← (range layers).mapM fun _ => fresh; let (marks, steps, late) ← function numbers
  let s := (← get).1; let held := late.flatMap (·.closing.map (·.table.id))
  require (wellPlanned s (kept ++ numbers.map (·, default)) marks ((steps ++ late).map (·.bare)) ∧
    (steps ++ late).all (·.fits s.all ((kept.filter (·.2.1.stack ≠ 0)).map (·.1)) numbers) ∧
    s.named.all (!·.kind matches .link ..)) "the order of stages"
  hint "tables" (Q, kept, steps ++ late, s)
  for (oracle, x) in kept do registerRows oracle (.inl x)
  hashTables marks
  let a ← steps.foldlM (Step.run own held []) {}
  let regions := a.carried.map (·.1); let groups := regions.zipIdx.toChunks together
  a.ready regions; require (groups.length = late.length) "groups"
  let ((tables, endG, weights), sheet) ← chain a.all regions (a.carried.map fun (r, fold, _) => (⟨r.keys⟩, fold))
  let first :: others := late.zip groups | throw "held"
  let a ← joined own held weights tables a first; a.ready []; sheet.letGo
  let a ← others.foldlM (joined own held weights []) a; finishing endG; a.told.all
/-- The total program runs rarely, and has more work so that its errors add little to those of the first. -/
def batchText (queryWork file : ℕ) : Text :=
  let x := batchOf stackFrame 1024 seating (fun own => (stages own).run' ({}, {}) |>.run' {}) queryWork file (limbs := 4)
  let p := { x.parameters with narrow := 3, copyAlong := 2048, advice := true }
  { x with parameters := if isTotal then { p with work := 18, lanesWork := 21, bitsWork := 22, pool := 6144 }
      else { p with work := 11, lanesWork := 19, foldWork := 20 } }
end Readable.Chain
