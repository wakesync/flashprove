-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The proof of a batch for a class of models (spec/HIDING.md, section 6). -/
import Protocol.Hiding.Far.Ends
import Protocol.Batch
import KL.Menu
namespace Readable.Menu
open List Model

/-- The class's bounds and budgets, the cells of its exp, the terms of its requests, and a batch's size. -/
structure Class where
  (host : KL.Menu.Host) (cells : KL.Ints.Cells) (terms : KL.Ends.Terms) (cards slots spans : ℕ)
  /-- The slots of a request, if it takes several (Protocol/Hiding/Far), else 0. -/
  chunks : ℕ := 0
  /-- By name, tiles and where words lie. Labels add bits and blank, and for each member first, digits, bounds and masks. -/
  file : Choices
def allChannels : Axes := axis "d0" 16 :: (range' 1 4).map (axis s!"d{·}" 2) ++ [axis "d" 32]
variable (K : Class)
@[reducible] def Class.outline (channels : Axes) : Outline :=
  { K with layers := K.host.layers, channels, embeddingLines := cutLines (2 ^ 18) K.cards 11 }
@[reducible] def Class.depth (lines := "") : KL.Menu.Depth := ⟨if K.chunks = 0 then .made K.host lines else .far K.host lines⟩
def Class.share : ℕ := if K.depth.reach.long then 2 ^ 22 else 3 * 2 ^ 20
def Class.with (p : Parameters) : Parameters :=
  let (tiles, runs) := (K.file.toList.sortBy (·.2 ≤ ·.2)).partition fun x => x.1.startsWith "tiles/" ∨ x.1.startsWith "rows/"
  let member (l : List ℕ) := let (bounds, masks) := (l.drop 2).splitAt l[1]!
    (l[0]!, Chunks.mk bounds ((masks.toChunks 4).map fun m => (⟨m[0]!, m[1]!, m[2]!⟩, m[3]!)))
  { p with share := K.share, tiles := tiles.map fun (name, l) => (name, l.flatten)
           words := runs.map fun (name, l) => (name, l.head![0]!, l.head![1]!), forms := runs.filterMap fun
      | (name, [_, n, bits, blank] :: l) => some ⟨name, n / bits / 2, bits, blank, l.map member⟩ | _ => none }
@[reducible] def Class.reach : Reach := { K.depth.reach with }
/-- What the commitment reads of a class. -/
def Class.once : Class :=
  { K with slots := 2, spans := K.reach.spans, chunks := min K.chunks 1, terms.rows := 0, terms.shut := 0 }
abbrev Shapes := List (String × List Shape)
deriving instance DecidableEq for Shape
/-- The bounded axes, and the oracles' tensors. -/
def Class.bounds : P (Axes × Hybrid.Bounds × Shapes) := do
  let H := K.host; let _ := K.depth; let _ := K.reach
  require (H.ints ∧ H.super ∧ H.wide = (K.chunks == 0) ∧ H.kinds = [] ∧ H.blocks = 64 ∧
    K.terms.vocabulary = 2 ^ 18 ∧ !K.terms.clamps) "the class"
  let channels ← streamChannels; let _ := K.outline channels; let B ← Hybrid.bounds
  pure (channels, B, ← oracles.run' {})
def Class.shapes : Except String Shapes := match K.bounds.run { K.with (batchParameters K.cards 0) with choices := {} } with
  | .ok x _ => pure x.2.2 | .error e _ => throw e
variable (Y : Shapes)
/-- The frame of the model commitment, its trees and its words. -/
def Class.laid : Frame × List Tree × Kept := @laidClass (K.outline allChannels) (K.with (batchParameters K.cards 0)) Y
/-- Declares the weights. Returns the oracles' numbers too. -/
def Class.declared : P (Axes × Hybrid.Bounds × List ℕ × Relation) := do
  let (channels, B, all) ← K.bounds; require (all = Y) "other tensors"
  discard (@layClass (K.outline allChannels) Y); pure (channels, B, ← (Y.mapM (declare ·.2)).run {})
/-- By stage, the pages for tables along tokens and along spans, prescribed and hashed. The far stages and those behind the
layers' have fewer. -/
def Class.pages (pieces : List ℕ) : List (List (ℕ × ℕ × ℕ)) :=
  let budget (key : List ℕ) := (K.host.budgets.find? (key <+: ·)).getD []; let own := budget [0, K.spans / 2 + 1, K.chunks]
  let far := pieces.mapIdx fun i n => if i + 1 < pieces.length then (16 * (budget [2])[1]! * n, 8) else (own[9]!, 512)
  let prescribed := (range (K.host.layers + 64)).flatMap fun i => let late := min (i + 1 - K.host.layers) 3
    (own[3 + late]!, [1280, 512, 512, 64][late]!) :: if 4 ∣ i ∧ 0 < i ∧ late < 2 then far else []
  prescribed.map fun (a, b) => [(K.slots * K.spans * 32, a, own[7]!), (K.slots * K.spans, b, own[8]!)]
/-- Requests share slots, or take several. -/
def Class.function [M : Outline] [Reach] [B : Hybrid.Bounds] : P (List Family × Ends × Seating × Hybrid.Bounds) := do
  if K.chunks > 0 then let _ : KL.Reach.Deal := ⟨K.chunks⟩; return ← Far.function K.cells
  let L ← sharing; let C ← common L.seating; let back ← Hybrid.behind L
  let mix kinds m w old := Hybrid.stateSpace back m w (Hybrid.sums back w old.features) kinds old
  let turns := if M.spans ≤ 32 then turns 16 3 else if M.spans ≤ 128 then turns 4 1 else turns 1
  pure ([← Integer.family (Integer.heads K.cells) C, ← Hybrid.family mix (Hybrid.attention C), ← Broad.family C],
    { outline := unbounded, turns }, L.seating, B)

/-- The copy's rows, points and answers, what checks read, the steps over other fields, and points of answers. -/
def read (x : Program) : List ℕ := [13, x.result.1, x.result.2] ++ KL.ids (x.checks.flatMap (·.terms)) ++
  x.steps.filterMap (fun | .ghost id _ => some id | _ => none) ++
  x.covers.toList.filterMap fun | (_, .answers _ points) => some points | _ => none
/-- Each bare message is noted. -/
def noted (x : Record) : Bool :=
  let said := x.vouched.flatMap (·.said.map fun y => (y.id, y.shape))
  let bare := x.covers.filterMap fun | (id, .bare) => some id | _ => none
  x.said.all fun | .send id shape => id ∈ bare → shape.length = 1 ∧ (id, shape.map (· + 1)) ∈ said | _ => true
/-- It follows from arrays that rest on neither words nor messages. -/
def opens (x : Program) : Bool :=
  let read := (reachable x.steps.toArray {} (x.record.vouched.flatMap (·.read.flatten.map (·.id))) []).1
  wordsNumber ∉ read ∧ x.steps.all fun | .send id _ | .query id .. => id ∉ read | _ => true
/-- What is read doesn't rest on the words, which a circuit reads. -/
def blind (x : Program) : P Program := do
  require (x.circuit.isSome ∧ wordsNumber ∉ (reachable x.steps.toArray {} (read x) []).1) "words are read"
  require (opens x) "a bare message rests on secrets"; require (noted x.record) "a bare message isn't noted"; pure x
/-- How tokens lie at the ends. -/
@[reducible] def Class.ends : Outline :=
  let M := K.outline allChannels; let E := if K.chunks > 0 then @Far.spread M ⟨K.chunks⟩ else M
  { M with slots := E.slots, spans := E.spans, spanAxes := E.spanAxes }
/-- The oracles' numbers, the first roots and the stages. -/
structure Plan where
  (oracles : List ℕ) (guard : ℕ) (seating : Seating) (scans : Hybrid.Bounds) (pieces : List ℕ)
  (roots : List (List Table)) (stages : List Planned)
def Class.plan : P Plan := do
  let (channels, B, oracles, weights) ← K.declared Y; let _ := K.outline channels; let _ := K.reach
  let (families, E, seating, scans) ← K.function; let (guard, weights) ← (declare (guardOracle (M := K.ends))).run weights
  let _ := B; let (roots, plans) ← (schedule families E (oracles.insertIdx 2 guard)).run' weights
  pure ⟨oracles, guard, seating, scans, E.pieces, roots, plans⟩
/-- As Readable.stages. -/
def Class.stages [Outline] (x : Plan) [Seating] (own : String → Own) : F (List OwnCheck) := do
  let numbers := x.stages.map (·.numbers); let hashed := x.roots.flatten.map (·.id); let pages := K.pages x.pieces
  require (inOrder (x.guard + 1) hashed numbers) "the order of stages"
  let trees := x.oracles.zip (K.once.laid Y).2.1; hint "tables of a class" (x, trees)
  for (oracle, tree) in trees do tree.register oracle
  registerRows x.guard (.inl (guardLayout, guardOracle))
  modifyThe Stages ({ · with pages := pages.head!, lastMasks := if K.chunks > 0 then 4096 else 2048 })
  for root in x.roots do hashTables (← inRegions root true)
  let checks ← ((x.stages.zip (staying hashed numbers)).zipIdx 1).flatMapM fun ((y, stays), i) => do
    modifyThe Stages ({ · with pages := pages[i - 1]! })
    y.run (i = x.stages.length) (fun n => n < x.guard + 1 ∨ n ∈ stays) own (@Hybrid.scanWays (K.outline allChannels) x.scans)
  endBatch (x.stages.flatMap (·.outputs)); pure checks
def Class.proof [Outline] (first second : P Stack) (index : P (Stack × IndexState)) (file : ℕ) :
    P (List Own × List OwnCheck) := do
  let a ← first; let b ← second; let index ← index; let x ← K.plan Y
  proveBatch (pure a) (pure b) (pure index) (pure x.seating) (K.stages Y x) file (← modelWords, (K.once.laid Y).2.2) 1
/-- More stages take more work. -/
def Class.batch (queryWork file : ℕ) : Text := let _ := K.ends
  .mk (K.with { batchParameters K.cards queryWork (10 + ceilDiv K.chunks 8) with owns := K.terms.keys.length }) <|
    checkedByReaders (K.proof Y ((K.once.laid Y).1.copy.stack 1 512) (guardFrame.copy.stack 8 guardWidth) (startIndex file) file)
      >>= finishBatch >>= blind
end Readable.Menu
