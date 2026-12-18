-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch in bf16 (functions/exact/FUNCTION.md, section 3). -/
import Protocol.Floats.Ends
import Protocol.Floats.Seatings
import Protocol.Floats.Stage
import Protocol.Batch
import KL.MixIdle
import KL.FarRules
namespace Readable.Bfloat
open List
open Model hiding probed report judge layer attention
variable [M : Bfloat]
/-- A stage: the tables that close, the sites whose blocks are checked, the constraints that are due and those that are exact,
the tables under root A ahead of and behind the second entries, the oracles that are opened, what outlasts the layers,
the hashed and the prescribed tables that stay open, and the private outputs. -/
structure Plan where
  (closing : List Ruled) (sites : List Site) (due exact : List Tensor) (ahead behind : List Table)
  (opened lasting stays loose : List ℕ) (outputs : List Output) (last : Bool)
def plan (more : Closing) (behind : Grid → Bool := fun _ => true) (outputs : List Output := []) (last := false)
    (held : List ℕ := []) : X Plan := do
  let (now, unchecked) ← modifyGet fun s =>
    ((s.waiting.head! ++ more, s.unchecked), { s with waiting := s.waiting.tail ++ [{}], unchecked := [] })
  let sites ← (unchecked ++ now.tables.filter (!·.table.hashed)).flatMapM sitesOf
  let opened ← spend now.weights; let behind ← takeUnhashed behind; let ahead ← takeUnhashed
  let (closing, due) ← take now.tables opened
  let (exact, later) := (← get).exact.toList.partition (·.reads.any (· ∈ now.tables.map (·.table.id) ++ opened ++ held))
  modify ({ · with exact := later.toArray })
  let left ← getThe Relation; let numbers (p : Table → Bool) := (left.tables.filter (p ·.table)).map (·.table.id)
  pure ⟨closing, sites, due, exact, ahead, behind, opened, numbers (!·.name.startsWith "layer") ++
    left.weights.flatMap (·.reads), numbers (·.hashed), numbers (!·.hashed), outputs, last⟩
/-- It isn't coded, or has the one-hots of long requests (Protocol/Chain). -/
def _root_.Readable.Ruled.decodes (t : Ruled) : Bool := let form (f : KL.Spec.Lin) := (formAt t.toGrid 0 f).form?.get!.2
  t.table.coded.isEmpty ∨ [KL.Far.First.code, KL.Far.Total.code].any fun K => K.width = t.table.width ∧ t.table.align = 4 ∧
    K.rules.all (t.table.rules.contains <| ·.map (.map form form)) ∧ t.table.coded == K.hashed.map form
/-- All that a stage reads is fixed by its root A: weights, hashed tables, and prescribed ones, whose sums read what stays open
for their copies. Constraints over the prime read only hashed tables and integer weights (spec/SECURITY.md, section 4.5). -/
def Plan.follows (x : Plan) (all : List Site) (weights integers rooted loose : List ℕ) : Bool :=
  let (hashed, prescribed) := (x.closing.partition (·.table.hashed)).map (map (·.table.id)) (map (·.table.id))
  let rooted := (x.ahead ++ x.behind).map (·.id) ++ rooted; let left := weights ++ x.stays ++ x.loose
  let here := hashed ++ prescribed ++ left; let sums (y : Site) := (y.S :: y.mask.toList).flatMap (·.reads)
  here.Nodup ∧ rooted.isPerm (hashed ++ x.stays) ∧ loose ⊆ prescribed ++ x.loose ∧
  (x.due ++ x.outputs.flatMap (·.parts.map (·.2.2))).flatMap (·.reads) ⊆ integers ++ rooted ∧
  x.exact.all (fun a => blind all 8 a.terms ∧ a.reads ⊆ here) ∧
  x.sites.all (fun y => y.id ∈ rooted ++ prescribed ∧ sums y ⊆ here) ∧
  all.all (fun y => y.id ∈ prescribed ++ x.loose → sums y ⊆ y.id :: left) ∧
  x.closing.all (fun t => let own := Site.on all t.toGrid; let widths := own.map (·.entry.width)
    t.card = card ∧ t.rules.isEmpty ∧ t.wholes.isEmpty ∧ own.all (·.liesIn t) ∧
    (t.table.hashed ∧ t.decodes ∨ widths ≠ [] ∧ own.map (·.first) = starts widths ∧ widths.sum = t.table.width))
def inOrder (all : List Site) (weights integers rooted loose : List ℕ) : List Plan → Bool
  | [] => rooted ++ loose = []
  | x :: later => x.follows all weights integers rooted loose && inOrder all weights integers x.stays x.loose later
/-- Each table closes once, as it was hashed, and each site is checked once. -/
def wellPlanned (s : Sites) (kept : List (ℕ × Kept × List Shape)) (marks : List Table) (plans : List Plan) : Bool :=
  let tables := plans.flatMap (·.closing.map (·.table)); let place (y : Site) := (y.id, y.first)
  (tables.map (·.id)).Nodup ∧ (marks ++ plans.flatMap fun x => x.ahead ++ x.behind).map (·.asHashed) ⊆ tables.map (·.asHashed) ∧
  (s.all.map place).Nodup ∧ (plans.flatMap (·.sites.map place)).isPerm (s.all.map place) ∧ s.all.all (·.inOrder s.all) ∧
  blind s.all 8 [⟨1, s.named.map (·, [])⟩] ∧
  inOrder s.all (kept.map (·.1)) ((kept.filter (·.2.1.stack ≠ 0)).map (·.1)) (marks.map (·.id)) [] plans
/-- The numbers of the oracles, with their places in the commitments. -/
def declareAll (oracles := oracles) : X (List (ℕ × Kept × List Shape)) := do
  let all := (oracles.map (·.2)).zip (layout oracles); let (trees, words) := (all.drop 2).splitAt (layers + 2)
  let numbers ← (all.take 2 ++ words ++ (guardOracle, guardLayout) :: trees).mapM fun (shapes, kept) =>
    return (← declare shapes (if kept.stack = 0 then 1024 else 512), kept, shapes)
  let named := (← getThe Relation).weights.filter (·.bits = 0)
  modifyGet fun s => (numbers, { s with named })
/-- **The function.** There is a stage for each layer, one for each turn of the head, and a last one for all that is left.
The marks on the rows get a root ahead of all stages. -/
def schedule [Seating] (layer : X Layering) : X (List Table × List Plan) := do
  let layer ← layer; let Y ← markRows; let marks ← takeUnhashed; let embedding ← weight "embedding/lines"
  let mut x : Tensor ← lines "embedded" Y.hot embedding; let mut made : Closing := { weights := [embedding] }
  let mut sums := none; let mut plans := []
  for i in range layers do
    let n ← norm s!"layer{i}" "1" x
    closeAfter 2 { tables := [n.words] }; sums ← probed Y n i sums
    let (y, t) ← layer s!"layer{i}" n made
    plans := plans ++ [← plan {}]; x := y; made := { tables := [t] }
  let n ← norm "last" "" x
  let (next, chosen, allClear, bits) ← answers Y n sums
  let most := max (M.atOnce / positions) 1; let mut earlier := []
  for (first, few) in turns most (most / 4) do
    let (margins, hashed, more) ← judge Y n chosen next allClear first few
    plans := plans ++ [← plan { tables := margins :: earlier } (·.table.id = n.words.table.id)
      (if first = 0 then ⟨"reveal", 0, slot, [], [("verdict", 0, bits)]⟩ :: more else more)]
    earlier := hashed
  modify ({ · with waiting := [{}] }); let left ← getThe Relation
  plans := plans ++ [← plan ⟨left.tables.map (·.toGrid), left.weights⟩ (last := true)]
  let s ← get; let r ← getThe Relation
  require (s.exact.isEmpty ∧ r.rules.isEmpty ∧ r.tables.isEmpty ∧ (r.unhashed ++ s.unchecked).isEmpty)
    "a constraint is never batched in"
  pure (marks, plans)

/-- The numbers of the sites' blocks. -/
def blocks (sites : List Site) : X (List Grid) :=
  (sites.map (·.squareWords)).eraseDups.mapM fun n => squares "squares" n (sites.filter (·.squareWords = n))
/-- The exact constraints of these tables and of the last copies, and the copies' numbers. -/
def ownExact (closing : List Ruled) : X (List Tensor × List ℕ) := modifyGet fun s =>
  ((closing.flatMap (Site.on s.all ·.toGrid |>.flatMap (·.masking)) ++ s.copies.flatMap (·.exact),
    s.copies.map (·.table.id)), { s with copies := [] })
/-- The plan with the second entries of the last copies and all blocks' numbers, and the copies' numbers. -/
def Plan.completed (x : Plan) : X (Plan × List ℕ) := do
  let seconds ← modifyGet fun s => (s.unchecked, { s with unchecked := [] }); let early ← takeUnhashed
  let numbers ← blocks ((← seconds.flatMapM sitesOf) ++ x.sites); let late ← takeUnhashed
  let (more, _) ← take (if x.last then seconds ++ numbers else numbers ++ seconds) []
  let (own, copies) ← ownExact x.closing; let squares ← modifyGet fun s => (s.exact.toList, { s with exact := #[] })
  pure ({ x with closing := x.closing ++ more, exact := own ++ x.exact ++ squares, behind := early ++ x.behind ++ late }, copies)
/-- Copies have tables and constraints of their own, which are declared between stages. -/
abbrev Y := StateT (Sites × Relation) L
instance (priority := low) : MonadLift X Y := ⟨fun x (s, r) => do let ((a, s), r) ← (x.run s).run r; pure (a, s, r)⟩
def takeCopies (closing : List Ruled) (copies : List Copy) : Y Unit := copies.forM fun c => do
  let some source := closing.find? (some ·.table.id = c.source.map (·.id)) | throw "no source"
  let ((t, link), noted) ← orHoused ((·, []) <$> linkOf source.toGrid c) (Housed.link source.toGrid c)
  (do let y ← copySites source t link
      modify fun s => { s with copies := s.copies ++ [y], named := noted ++ link :: s.named } : X _)
/-- The first n tables are the function's. Those with a side are prescribed or coded, and second entries have their side. -/
def Plan.tenancies (x : Plan) (all : List Site) (n : ℕ) : H Unit := do
  let sides := (← get).sides; let (own, more) := (x.closing.map (·.toGrid)).splitAt n
  let side (suffix : String) (t : Grid) := (sides.find? (·.1 ++ suffix = t.table.name)).map (t, ·.2)
  let own := own.filterMap (side ""); let more := (more.filter (Site.on all · ≠ [])).filterMap (side "/copy/second")
  require (own.all fun (t, _) => (!t.table.hashed ∨ !t.table.coded.isEmpty) ∧
    all.all fun y => y.table.table.name = t.table.name ↔ y.id = t.table.id) "sides"
  require ((own ++ more).all fun (t, _) => let sites := Site.on all t; let widths := sites.map (·.entry.width)
    sites.map (·.first) = starts widths ∧ widths.sum = t.table.width ∧ sites.all (·.table.frame = t.frame)) "entries of tenants"
  modify ({ · with tenancies := (own ++ more).map fun (t, bit, side) =>
    (t.table.id, ⟨bit, side, (Site.on all t).flatMap (·.entry.idle)⟩) })
def sendWithin [Seating] (own : String → Own) (lead : Lead) (x : Due) (outputs : List Output) :
    L (List Copy × List OwnCheck) :=
  (fun y => (y.1, y.2.1.1)) <$> exactStageWith x (outputs.mapM (·.send own)) lead
/-- Claims are carried on only to tables that stay open. -/
def Plan.run (stage : Due → List Output → L (List Copy × List OwnCheck)) (x : Plan) : Y (List OwnCheck) := do
  if x.last then narrowRiders
  let n := x.closing.length; let (x, copies) ← x.completed
  orHoused (pure ()) (x.tenancies (← get).1.all n)
  let named := (← get).1.named.filter fun a => a.carried → a.reads ⊆ x.stays ++ x.loose
  require (x.exact.flatMap (·.reads) ⊆ named.flatMap (·.reads) ++ x.closing.map (·.table.id) ++ copies ++ x.stays)
    "an exact rule reads"
  hint "second tables" ((x.closing.drop n).map (·.table), x.exact, named)
  let (copies, checks) ← stage ⟨x.closing.map (·.table), x.ahead ++ x.behind, [], x.due, x.exact.map .mk, named.map .mk,
    x.opened, copies, x.lasting, (· ∈ x.stays)⟩ x.outputs
  takeCopies x.closing copies; pure checks
def seating : P Seating := if M.packed then (·.seating) <$> sharing else pure alone
def function (layer : [Seating] → X Layering) : X (List Table × List Plan) := do
  let (Q, listed) ← seatings; @schedule _ Q (@layer listed)
def stages [Seating] (own : String → Own) (oracles : List (String × List Shape)) (supported : Bool)
    (function : X (List Table × List Plan)) (lead : Lead) (first : Y Unit) : Y (List OwnCheck) := do
  require (supported ∧ M.terms.rows = positions) "the frame"
  let kept ← declareAll oracles; first; let (marks, plans) ← function
  require (wellPlanned (← get).1 kept marks plans ∧ (← get).1.named.all (!·.kind matches .link ..)) "the order of stages"
  hint "tables" (kept, plans, (← get).1)
  for (oracle, x) in kept do registerRows oracle (.inl x)
  hashTables marks; let checks ← plans.flatMapM (·.run (sendWithin own lead))
  endBatch (plans.flatMap (·.outputs)) (riders := advisedRiders.run' (← getThe Floats)); pure checks
def batchText (queryWork file : ℕ) (oracles := oracles) (supported := supported)
    (layer : [Seating] → X Layering := plainLayer) (lead := Lead.plain) (first : Y Unit := pure ()) : Text :=
  let x := batchOf (stackFrame oracles) 1024 seating (queryWork := queryWork) (file := file) (limbs := 4)
    fun own => (stages own oracles supported (function @layer) lead first).run' ({}, {}) |>.run' {}
  { x with parameters.narrow := 3, parameters.advice := true, parameters.copyAlong := 2048 }
end Readable.Bfloat
