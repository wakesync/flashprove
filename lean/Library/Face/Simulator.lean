-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Simulator.lean: how both simulators are built. A core makes the proofs from a draft that is given no request; extensions
add the other files from what the core has shown.
-/
import Face.Compiler
import Face.Leak

set_option autoImplicit false
noncomputable section

namespace VerifiableInference

/-! ## 1. Simulated hash answers, and extensions -/

/-- An oracle algorithm whose queries are answered by a party with a state. -/
def RandomizedOracleAlgorithm.answeredBy {State α : Type} (answer : State → BitString → PMF (Digest × State)) :
    RandomizedOracleAlgorithm α → State → PMF (α × State)
  | .done result, state => pure (result, state)
  | .query input next, state => do
      let (digest, state) ← answer state input
      (next digest).answeredBy answer state
  | .sample bound next, state => do (next (← PMF.uniformOfFintype (Fin (bound + 1)))).answeredBy answer state

/-- The answers fixed so far. -/
abbrev Table : Type := BitString → Option Digest

/-- Fixes the answer at an input that has none yet. -/
def Table.program (table : Table) (point : BitString × Digest) : Table :=
  fun input => (table input).or (if input = point.1 then some point.2 else none)

def Table.answer (table : Table) (input : BitString) : PMF (Digest × Table) :=
  (PMF.uniformOfFintype Digest).map fun fresh => ((table input).getD fresh, table.program (input, fresh))

/-- An extension turns a view over I into a view over J. It gets what an adversary over I sees and nothing else; its queries go
to the simulator below. -/
structure Extension (I J : Interface) where
  State : Type
  mode : J.Mode → I.Mode
  start : Commitment → I.Published → RandomizedOracleAlgorithm (J.Published × State)
  query : State → BitString → RandomizedOracleAlgorithm (Digest × State)
  batch : State → Shown I → RandomizedOracleAlgorithm (J.BatchFile × (ℕ → J.Package) × State)
  asks : State → ℕ → J.Ask → Option I.Ask
  part : State → ℕ → J.Ask → Option I.Part → RandomizedOracleAlgorithm (Option J.Part × State)

variable {I J : Interface} {AtBatch AtPart : Type}

def ServiceSimulator.extend (below : ServiceSimulator I AtBatch AtPart) (extension : Extension I J) : ServiceSimulator J AtBatch AtPart where
  State := extension.State × below.State
  start batchCount := do
    let (commitment, published, state) ← below.start batchCount
    let ((published, own), state) ← (extension.start commitment published).answeredBy below.query state
    pure (commitment, published, own, state)
  query state input := do
    let ((digest, own), state) ← (extension.query state.1 input).answeredBy below.query state.2
    pure (digest, own, state)
  batch state mode requests leaked := do
    let (file, package, next) ← below.batch state.2 (extension.mode mode) requests leaked
    let shown := (extension.mode mode, file, requests.zipIdx.map fun request => (request.1, package request.2))
    let ((file, package, own), next) ← (extension.batch state.1 shown).answeredBy below.query next
    pure (file, package, own, next)
  part state batch ask leaked := do
    let (part, next) ← (extension.asks state.1 batch ask).elim (pure (none, state.2)) (below.part state.2 batch · leaked)
    let ((part, own), next) ← (extension.part state.1 batch ask part).answeredBy below.query next
    pure (part, own, next)

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference

/-! ## 2. The core -/

/-- A leaf of the tree of slots whose seals are chosen, not hashed, with the salts and the path that an opening will show. -/
structure Slot where
  (requestSeal nameSeal verdictSeal replySeal : Digest)
  (salt replySalt path : Bytes)

/-- The files of a batch but the clients' own, the root of the slots, the outcome of the rounds, and the slots. -/
structure Draft (Outcome : Type) where
  files : ProofFiles
  root : Bytes
  outcome : Outcome
  slot : ℕ → Slot

/-- The programs of the core. The first three get no request and no leaked value. A bit check leaks a report for each slot, which may hold a
verdict; by default both are FlashProve's (Face/Leak). -/
structure Drafter (Mode Published Outcome : Type) (Verdict : Type := Verdict) (Report : Type := SlotReport)
    (verdictOf : Report → Option Verdict := by exact (·.verdict)) where
  Kept : Type
  start : RandomizedOracleAlgorithm (Commitment × Published × Kept)
  draft : Kept → Mode → RandomizedOracleAlgorithm (Draft Outcome)
  /-- The number of slots of a batch with this outcome: a bit check opens them all. -/
  bitChecked : Outcome → ℕ
  /-- Salts for the seals of the verdicts, and points to program with them. -/
  salts : Draft Outcome → RandomizedOracleAlgorithm ((ℕ → Bytes) × List (Bytes × Digest))
  prompts : Mode → PromptForm
  masks : Mode → Outcome → ℕ → List Token → List Token → Option (Bytes × Bytes)
  verdictMasks : Outcome → ℕ → Option Verdict → Bytes

variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
  (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

def programAll (table : Table) (points : List (Bytes × Digest)) : Table :=
  points.foldl (fun table point => table.program (point.1.flatMap fun byte => (List.range 8).map byte.toNat.testBit, point.2)) table

/-- A client's file in the form that Protocol.checkClient reads, and the two inputs that it hashes, each with its seal. -/
def Drafter.fit (mode : Mode) (draft : Draft Outcome) (slot : ℕ) (prompt output : List Token) :
    Option (Bytes × List (Bytes × Digest)) := do
  let (masks, replyMask) ← drafter.masks mode draft.outcome slot prompt output
  let leaf := draft.slot slot
  let head := (drafter.prompts mode).head prompt
  let text := (drafter.prompts mode).text prompt
  pure ([0] ++ littleEndian 4 slot ++ digestBytes leaf.nameSeal ++ digestBytes leaf.verdictSeal ++ leaf.salt ++ masks ++
      leaf.replySalt ++ replyMask ++ leaf.path,
    [(tagged 23 (leaf.replySalt ++ replyMask), leaf.replySeal),
      (tagged 6 (leaf.salt ++ masks ++ head ++ digestBytes leaf.replySeal ++ wordBytes text ++ wordBytes output), leaf.requestSeal)])

/-- A bit check's file in the form that Protocol.bitCheck reads, and the input that it hashes, with its seal. -/
def Drafter.open (draft : Draft Outcome) (salt : Bytes) (slot : ℕ) (verdict : Option Verdict) : Bytes × Bytes × Digest :=
  let masks := drafter.verdictMasks draft.outcome slot verdict
  let leaf := draft.slot slot
  (littleEndian 4 slot ++ digestBytes leaf.requestSeal ++ digestBytes leaf.nameSeal ++ salt ++ masks ++ leaf.path,
    tagged 24 (salt ++ masks), leaf.verdictSeal)

/-- A batch shows its files, the root and the seals in each leaf; a request its slot and, if it passes, its file; a bit check the
bit check's files and the reports. -/
abbrev proofsOnly (Mode Published : Type) (Report : Type := SlotReport) : Interface :=
  ⟨Mode, Published, ProofFiles × Bytes × (ℕ → Digest × Digest × Digest), ℕ × Option Bytes, Unit,
    ProofFiles × List Bytes × List Report⟩

/-- **The core.** It keeps the table, and each draft with the bit check's files once they are made. -/
def Drafter.simulator (slots : ℕ) :
    ServiceSimulator (proofsOnly Mode Published Report) (List Bool × List (Fin slots)) (List Report) where
  State := Table × drafter.Kept × List (Draft Outcome × Option (List Bytes))
  start _ := do
    let ((commitment, published, kept), table) ← drafter.start.answeredBy Table.answer fun _ => none
    pure (commitment, published, table, kept, [])
  query state input := (state.1.answer input).map fun answered => (answered.1, answered.2, state.2)
  batch := fun (table, kept, drafts) mode requests (passes, seats) => do
    let (draft, table) ← (drafter.draft kept mode).answeredBy Table.answer table
    let fitted := ((requests.zip passes).zip seats).map fun ((request, passes), slot) =>
      (slot.val, if passes then drafter.fit mode draft slot request.prompt request.output else none)
    let points := (List.range slots).flatMap fun slot => ((fitted.lookup slot).join.map (·.2)).getD []
    pure ((draft.files, draft.root, fun slot => let leaf := draft.slot slot; (leaf.requestSeal, leaf.nameSeal, leaf.verdictSeal)),
      fun i => (fitted.getD i default).map id (·.map (·.1)), programAll table points, kept, drafts ++ [(draft, none)])
  part := fun (table, kept, drafts) batch _ reports =>
    match drafts[batch]? with
    | none => pure (none, table, kept, drafts)
    | some (draft, some files) => pure (some (draft.files, files, reports), table, kept, drafts)
    | some (draft, none) => do
      let ((salt, points), table) ← (drafter.salts draft).answeredBy Table.answer table
      let opened := (List.range (drafter.bitChecked draft.outcome)).map fun slot => drafter.open draft (salt slot) slot (reports[slot]?.bind verdictOf)
      pure (some (draft.files, opened.map (·.1), reports), programAll table (opened.map (·.2) ++ points), kept,
        drafts.set batch (draft, some (opened.map (·.1))))

end FlashProve.Compiler
