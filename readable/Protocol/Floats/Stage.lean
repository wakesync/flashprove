-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A stage with exact constraints and advice (spec/PROTOCOL.md, sections 8 and 9). -/
import Protocol.Floats.Late
import Protocol.Mixed.Housed
namespace Readable
open KL List

structure Floats where
  carried : List Carried := []
  /-- The last stage's advice, the pages that wait for terms, and those whose table the next stage closes. -/
  (newest waiting gathered : List Page := [])
  /-- Tables and commitments that earlier stages closed. -/
  closed : List ℕ := []
  /-- Claims that ride the next opening. -/
  riders : List Rider := []
  lodging : Lodging := {}
abbrev L := StateT Floats F
instance (priority := low) : MonadLift H L := ⟨fun x s => do let (a, lodging) ← x.run s.lodging; pure (a, { s with lodging })⟩
/-- Where tables share places (Protocol/Mixed), the second step takes the place of the first. -/
def orHoused {α : Type} (plain : S α) (housed : H α) : L α := do if (← get).lodging.bits.isNone then plain else housed

/-- Pages that have all their terms share a sum-check. A table's last terms come in the next stage, unless it was hurried. -/
def gather (ripe : List Page) (hurried : List ℕ) (riders : List (F Unit)) : L Unit := do
  let pages ← modifyGet fun s =>
    let ready (x : Page) := ripe.any (·.table.id = x.table.id) && x.weighed.all fun t => t ∈ hurried ∨ t ∈ s.closed
    let (pages, waiting) := s.waiting.partition ready
    (pages, { s with waiting, gathered := s.gathered ++ pages })
  joinPages pages riders
def Page.numbered (x : Page) : P Page := return { x with table.id := ← fresh }
/-- Root A also takes the last stage's advice, which is then tested, and the stage closes the gathered pages.
A second page shares a root of its own with the held tables. Returns also the pages that wait for no commitment. -/
def beginAdvised (tables laid held : List Table) : L (Stage × List Page) := do
  let s ← get; let newest ← s.newest.mapM (m := P) (·.numbered)
  hint "advice" newest; let (first, second) := (newest.map (·.table)).splitAt 1
  unless (held ++ second).isEmpty do hashTables (held ++ second)
  let tables := tables ++ s.gathered.map (·.table); let laid := laid ++ first
  require ((tables ++ (newest ++ s.waiting).map (·.table)).map (·.id)).Nodup "a table's number"
  let stage ← orHoused (beginStage tables laid) (Housed.begin tables laid)
  let waiting := s.waiting ++ (← newest.mapM (·.test)).reverse
  modify ({ · with newest := [], waiting, gathered := [] })
  pure (stage, waiting.filter (·.awaited.all (· ∈ s.closed)))
/-- Steps 4 to 7. Row values may be left only on pages and on tables that stay. Returns also the further arrays under root C. -/
def endAdvised (stage : Stage) (ripe : List Page) (opens : List ℕ) (stays : ℕ → Bool) (more : List (ℕ × Unseen)) :
    L (List Copy × Sheet × List Secret) := do
  let riders ← modifyGet fun s => (s.riders, { s with riders := [] }); hint "riders" riders
  let (sheet, left) ← orHoused (beginRootC (riders.map (·.summand))) (Housed.beginRootC (riders.map (·.summand)))
  gather ripe [] [restAll riders left]
  let pages := ((← get).waiting ++ (← get).gathered).map (·.table.id)
  let openOn (more : List ℕ) :=
    orHoused (openOn fun i => stays i ∨ i ∈ pages ++ more) (Housed.openOn fun i => stays i ∨ i ∈ pages ++ more)
  openOn (stage.tables.map (·.id))
  let read ← orHoused (stage.rootC sheet more) (Housed.rootC stage sheet); let begun := (← getThe Stages).begun
  let hurried := (ripe.filter (·.due ≤ begun)).flatMap (·.weighed)
  let (f, onU) ← orHoused (stage.fold read hurried) (Housed.fold stage read hurried)
  for (t, w) in f.tables.zip onU do if t.id ∈ hurried then hurry f t w; gather ripe [t.id] []
  openOn [stage.Y.id]
  modify fun s => { s with closed := opens ++ s.lodging.tenants ++ f.tables.map (·.id) ++ s.closed }
  pure (← orHoused (stage.query f) (Housed.query stage f), sheet, read.more)

/-- The tables that close, those under root A and those held under a root of their own; the constraints; the weights, carried
tensors and links that exact ones end on; the oracles that open, the copies, and the hashed tables that stay open.
Advice doesn't wait for what is lasting. -/
structure Due where
  (closing laid held : List Table := []) (rules : List Tensor := []) (exact : List (Exactly Tensor) := [])
  (named : List (Exactly Atom)) (opens copies lasting : List ℕ := []) (stays : ℕ → Bool := fun _ => true)
/-- Like runStage, with exact constraints and the carried numbers whose tensors close. A late claim reaches only tables of the
stage and those that stay. Returns also what afterRootA gives, the late claim and the spelled weights on cells. -/
def exactStageWith {α : Type} (x : Due) (afterRootA : F α) (lead : Lead) (more : List ℕ := []) :
    L (List Copy × (α × Option (LateClaim × List ((Ix → Ex) × (Ix → Ex)))) × Sheet × List Secret) := do
  let tables := x.closing.map (·.id) ++ x.copies; let closed := x.opens ++ tables
  let (returned, carried) := (← get).carried.partition (·.x.get.reads.any (· ∈ closed))
  let masks ← if x.exact.isEmpty ∧ returned.isEmpty ∧ more.isEmpty then pure none else some <$> maskTable
  let kept := (← get).lodging.kept; orHoused (pure ()) (Housed.await x.opens)
  let (stage, ripe) ← beginAdvised (x.closing ++ masks.toList) (x.laid ++ masks.toList) x.held
  let result ← afterRootA
  let further ← masks.mapM fun masks => do
    let late ← lateClaim masks x.exact x.named returned lead
    require (late.claims.all fun (t, _) => x.stays t.id ∨ t.id ∈ masks.id :: tables) "a late claim on another table"
    let (newest, riders, cells) ← late.close (x.lasting.removeAll closed ++ kept) (descend x.rules [])
    modifyGet fun s => ((late, cells), { s with carried := carried ++ late.carried, newest, riders := s.riders ++ riders })
  if masks.isNone then descend x.rules []
  let s ← getThe Descent
  require (s.constants.isEmpty ∧ (← get).carried.all (·.x.get.reads.all (· ∉ closed)) ∧ (s.waiting ++ s.large).all
    (·.factors.all (·.1.reads.all fun i => i ∉ closed ∧ (x.stays i ∨ s.commitments.contains i)))) "a term reads what has closed"
  (x.opens.removeAll kept).forM (closeRows ·)
  let (copies, rest) ← endAdvised stage ripe x.opens x.stays (more.map (·, unseen "fold of cells" further))
  pure (copies, (result, further), rest)
/-- Stages of riders alone, until no advice is left. -/
def advisedRiders : L Unit := do
  let s ← get; let x ← getThe Stages; let y ← getThe Descent
  let left := ((s.waiting ++ s.gathered).map (·.table) ++ x.syndromes).map (·.id)
  orHoused (openOn (· ∈ left)) (openOn (· ∈ left))
  require (s.carried.isEmpty ∧ (s.lodging.unhoused x.copies).all (·.source.isNone) ∧ (y.waiting ++ y.large).isEmpty ∧
    y.shared.isEmpty) "more is left"
  for n in range 4 do
    let s ← get
    if n = 0 ∨ !(s.newest ++ s.waiting ++ s.gathered).isEmpty then
      let (stage, ripe) ← beginAdvised [] [] []; discard (endAdvised stage ripe [] (fun _ => false) [])
  let s ← get
  require ((s.newest ++ s.waiting ++ s.gathered).isEmpty ∧ s.riders.isEmpty ∧ s.lodging.kept.isEmpty) "advice is left"
end Readable
