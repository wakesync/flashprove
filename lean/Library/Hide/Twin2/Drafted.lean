-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Drafted.lean: the drafted world. The compiler's simulator makes a draft and then opens it: clients' files and bit check's files are fitted
to what is told, and the seals' inputs are programmed. Here the second half stands alone, over a maker that gives the start and, for each batch, a
draft with what is told, as laws over the table of answers. The simulator's ideal world IS the drafted world of its own maker (simulator_world, an
equality); the service's side is to be compared with the drafted world of another maker. Nothing here bounds a distance.
-/
import Hide.Twin2.SimCons

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference

variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

/-- What a batch tells: for the corrupted requests whether they pass and their slots, and the bit check's reports. -/
abbrev Told (Report : Type) : Type := (List Bool × List ℕ) × List Report

/-- The first half of a side: the start, and for each batch a draft with what is told; both read and extend the table. -/
structure Maker (Mode Published Outcome Report : Type) where
  Kept : Type
  start : Table → PMF ((Commitment × Published × Kept) × Table)
  draft : Kept → Batch Mode → Table → PMF ((Draft Outcome × Told Report) × Table)

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

/-- What the core fits to the corrupted requests: by request the slot and, if it passes, the file with its two points. -/
def fitted (slots : ℕ) (mode : Mode) (requests : List ClientRequest) (now : List Bool × List (Fin slots)) (draft : Draft Outcome) :
    List (ℕ × Option (Bytes × List (Bytes × Digest))) :=
  ((requests.zip now.1).zip now.2).map fun ((request, passes), slot) =>
    (slot.val, if passes then drafter.fit mode draft slot request.prompt request.output else none)

/-- The points that a batch programs. -/
def batchPoints (slots : ℕ) (mode : Mode) (requests : List ClientRequest) (now : List Bool × List (Fin slots)) (draft : Draft Outcome) :
    List (Bytes × Digest) :=
  (List.range slots).flatMap fun slot => (((fitted drafter slots mode requests now draft).lookup slot).join.map (·.2)).getD []

/-- What a batch shows. -/
def batchShown (slots : ℕ) (mode : Mode) (requests : List ClientRequest) (now : List Bool × List (Fin slots)) (draft : Draft Outcome) :
    (ProofFiles × Bytes × (ℕ → Digest × Digest × Digest)) × (ℕ → ℕ × Option Bytes) :=
  ((draft.files, draft.root, fun slot => let leaf := draft.slot slot; (leaf.requestSeal, leaf.nameSeal, leaf.verdictSeal)),
    fun i => ((fitted drafter slots mode requests now draft).getD i default).map id (·.map (·.1)))

/-- The bit check's files of a draft at given salts. -/
def opened (_slots : ℕ) (draft : Draft Outcome) (salt : ℕ → Bytes) (reports : List Report) : List (Bytes × Bytes × Digest) :=
  (List.range (drafter.bitChecked draft.outcome)).map fun slot => drafter.open draft (salt slot) slot (reports[slot]?.bind verdictOf)

/-- The table, what the maker keeps, the drafts with the bit check's files once they are made; and the reports of each batch. -/
abbrev DraftedState (Kept Outcome Report : Type) : Type := (Table × Kept × List (Draft Outcome × Option (List Bytes))) × List (List Report)

/-- A bit check, as the core answers it. -/
def bitCheckStep {Kept : Type} (slots : ℕ) (state : Table × Kept × List (Draft Outcome × Option (List Bytes))) (batch : ℕ) (reports : List Report) :
    PMF (Option (ProofFiles × List Bytes × List Report) × Table × Kept × List (Draft Outcome × Option (List Bytes))) :=
  match state.2.2[batch]? with
  | none => pure (none, state)
  | some (draft, some files) => pure (some (draft.files, files, reports), state)
  | some (draft, none) => do
    let ((salt, points), table) ← (drafter.salts draft).answeredBy Table.answer state.1
    let opened := opened drafter slots draft salt reports
    pure (some (draft.files, opened.map (·.1), reports), programAll table (opened.map (·.2) ++ points), state.2.1,
      state.2.2.set batch (draft, some (opened.map (·.1))))

/-- **The drafted world** of a maker: the second half of the simulator's ideal world. -/
def drafted (maker : Maker Mode Published Outcome Report) (table : Table) (slotsOf : Mode → ℕ) (slots : ℕ) : World PMF (proofsOnly Mode Published Report) where
  State := DraftedState maker.Kept Outcome Report
  start := (maker.start table).map fun made => (made.1.1, made.1.2.1, (made.2, made.1.2.2, []), [])
  draw bound := PMF.uniformOfFintype (Fin (bound + 1))
  query state input := (state.1.1.answer input).map fun answered => (answered.1, (answered.2, state.1.2), state.2)
  batch state batch := (maker.draft state.1.2.1 batch state.1.1).map fun made =>
    let draft := made.1.1
    let now := (made.1.2.1.1, inside (slotsOf batch.mode) made.1.2.1.2)
    let shown := batchShown drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft
    ((batch.mode, shown.1, batch.corrupted.zipIdx.map fun member => (member.1, shown.2 member.2)),
      (programAll made.2 (batchPoints drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft), state.1.2.1, state.1.2.2 ++ [(draft, none)]),
      state.2 ++ [made.1.2.2])
  part state batch _ :=
    match state.2[batch]? with
    | none => pure (none, state)
    | some later => (bitCheckStep drafter slots state.1 batch later).map fun made => (made.1, made.2, state.2)

/-- The simulator's maker: its drafter's programs over the table, and what is told drawn from the leak, before the draft and apart from it. -/
def makerOf (leak : Batch Mode → PMF (Told Report)) : Maker Mode Published Outcome Report where
  Kept := drafter.Kept
  start table := drafter.start.answeredBy Table.answer table
  draft kept batch table := (leak batch).bind fun told =>
    ((drafter.draft kept batch.mode).answeredBy Table.answer table).map fun made => ((made.1, told), made.2)

/-- **The simulator's ideal world is the drafted world of its maker.** -/
theorem simulator_world (table : Table) (slotsOf : Mode → ℕ) (slots : ℕ) (leak : Batch Mode → PMF (Told Report)) (count : ℕ) :
    (simulatorAt drafter table slotsOf slots).world leak count = drafted drafter (makerOf drafter leak) table slotsOf slots := by
  have start : ((simulatorAt drafter table slotsOf slots).world leak count).start = (drafted drafter (makerOf drafter leak) table slotsOf slots).start := by
    show ((drafter.start.answeredBy Table.answer table).bind _).map _ = (drafter.start.answeredBy Table.answer table).map _
    rw [PMF.map_bind]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun made => ?_)) (PMF.bind_pure_comp _ _)
    exact PMF.pure_map _ _
  have batch : ((simulatorAt drafter table slotsOf slots).world leak count).batch = (drafted drafter (makerOf drafter leak) table slotsOf slots).batch := by
    funext state batch
    show (leak batch).bind _ = ((leak batch).bind _).map _
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun told => ?_)
    show (((drafter.draft state.1.2.1 batch.mode).answeredBy Table.answer state.1.1).bind _).bind _ = (((drafter.draft state.1.2.1 batch.mode).answeredBy Table.answer state.1.1).map _).map _
    rw [PMF.bind_bind, PMF.map_comp]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun made => ?_)) (PMF.bind_pure_comp _ _)
    exact PMF.pure_bind _ _
  have part : ((simulatorAt drafter table slotsOf slots).world leak count).part = (drafted drafter (makerOf drafter leak) table slotsOf slots).part := by
    funext state batch ask
    dsimp only [ServiceSimulator.world, drafted]
    cases state.2[batch]? with
    | none => rfl
    | some later =>
      dsimp only
      congr 1
  have query : ((simulatorAt drafter table slotsOf slots).world leak count).query = (drafted drafter (makerOf drafter leak) table slotsOf slots).query := by
    funext state input
    exact PMF.map_comp _ _ _
  let make (a : PMF (Commitment × Published × DraftedState drafter.Kept Outcome Report)) q b c : World PMF (proofsOnly Mode Published Report) :=
    ⟨DraftedState drafter.Kept Outcome Report, a, fun bound => PMF.uniformOfFintype (Fin (bound + 1)), q, b, c⟩
  show make ((simulatorAt drafter table slotsOf slots).world leak count).start ((simulatorAt drafter table slotsOf slots).world leak count).query
    ((simulatorAt drafter table slotsOf slots).world leak count).batch
    ((simulatorAt drafter table slotsOf slots).world leak count).part = make (drafted drafter (makerOf drafter leak) table slotsOf slots).start
      (drafted drafter (makerOf drafter leak) table slotsOf slots).query
      (drafted drafter (makerOf drafter leak) table slotsOf slots).batch (drafted drafter (makerOf drafter leak) table slotsOf slots).part
  rw [start, query, batch, part]

end FlashProve.Compiler.Twin2
