-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RoomsProvider.lean: the honest provider of several rooms on one copy. -/
import KL.RoomsSystem
import KL.CardsRoomsLink
import KL.ByMode
noncomputable section
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
def ground : Cards.Rooms.Hull := let files := rooms.files 0; ⟨files.schedules.model, files.schedules.guard, files.layout.toLayout, files.schedules.common, files.schedules.onceKinds⟩
def kit (plans : rooms.Room → Scrolls) (first : rooms.Room → Bool) (room : rooms.Room) : Cards.Rooms.Kit := let files := rooms.files room
  ⟨files.schedules, files.certificates, files.layout.lineup, files.oneTimeNames, files.batchNames, plans room, first room, (rooms.further room).map (·.1)⟩
/-- The plans of all rooms pass their checks and fit one another. The program of a first room may have no proof for a valid batch; the others are total. -/
def Planned (plans : rooms.Room → Scrolls) (first : rooms.Room → Bool) : Prop :=
  Cards.Rooms.Planned rooms.ground (rooms.kit plans first) (2 ^ 51) ∧ ∀ room, honestLinks (rooms.files room).schedules (plans room) ∧ kinds room = !(rooms.files room).schedules.lists.isEmpty
/-- Plans, a rule to fill the one-time tables and the index, any rule to fill the batches' tables (where it misses the rules, tables that meet them stand in), the tokens that end a reply, and any places. -/
structure Staff where
  plans : rooms.Room → Scrolls
  first : rooms.Room → Bool
  accepted : rooms.Planned plans first
  tables : (rooms.setup 0).kernel.Witnesses
  meets : (rooms.setup 0).kernel.Meets ((plans 0).plans (rooms.files 0).schedules.pair) tables
  fill : List Bytes → rooms.Places → (rooms.setup 0).kernel.Secrets → Texts → Leaves (ZMod p128)
  endTokens : ClientRequest → List Token
  somePlaces : rooms.Places
variable {rooms}
namespace Staff
variable (staff : rooms.Staff)
abbrev planned (room : rooms.Room) : PairPlans := (staff.plans room).plans (rooms.files room).schedules.pair
/-- The rooms' programs on the one-time side of room 0. -/
def troupe : Troupe p128 rooms.Room := ⟨⟨(rooms.setup 0).kernel, fun room => (rooms.setup room).kernel.shift⟩, staff.planned 0, staff.tables, staff.planned, staff.fill,
  fun places secrets texts slot => (rooms.setup places.1).shownAt slot ((rooms.setup places.1).wholeVerdict places.2 (Weights.at secrets.1 places.1) (Safeguard.at secrets.2 places.1) texts slot), 0⟩
abbrev firstClass (_ : rooms.Weights) (member : ClientRequest) : ℕ := since (staff.endTokens member) member.output
def score (weights : rooms.Weights) (room : rooms.Room) (member : ClientRequest) : Option ℕ :=
  ((List.range 42).rotate (staff.firstClass weights member)).find? fun scoreClass => (rooms.setup room).ValidOutput (weights.at room) (scoreClass :: member.prompt) member.output
/-- Clients ask for a total room, with requests that it admits and no class. -/
def Admitted (places : rooms.Places) (requests : List ClientRequest) : Prop := ¬staff.first places.1 ∧ (rooms.setup places.1).Admitted places.2 (requests.map (withClass 0))
/-- Some tables meet the rules of the room's program on these requests with their scores. -/
def Fits (weights : rooms.Weights) (safeguard : rooms.Safeguard) (places : rooms.Places) (requests : List ClientRequest) : Prop :=
  staff.troupe.Fits (weights, safeguard) places (requests.map fun member => withClass ((staff.score weights places.1 member).getD 0) member)
/-- Secrets at which every program proves the empty batch; the simulators run the provers there. -/
def blank : staff.troupe.Secrets := @Classical.epsilon _ ⟨(staff.tables.model.blank, staff.tables.blank)⟩ fun secrets => ∀ mode, staff.troupe.Fits secrets mode []
abbrev links := (staff.plans 0).links (rooms.files 0).schedules.pair
def serves : ℕ := (staff.plans 0).serves (rooms.files 0).schedules.pair
/-- The budget counts renewals, and batches of all rooms since the last one. -/
def Renews (budget : LinkBudget) : Prop := budget.links * Scrolls.reads (rooms.files 0).schedules.pair ≤ (staff.plans 0).spare (rooms.files 0).schedules.pair ∧ budget.links ≤ 2 ^ 15 ∧ budget.batches ≤ staff.serves
end Staff
variable (rooms) in
/-- **The provider** also picks room and places for a batch: those asked for, or such on the same terms as stand in for them and fit. The pick may follow the secrets and all texts of the batch. -/
structure Provider extends rooms.Staff where
  standsFor : rooms.Places → rooms.Places
  sameTerms : ∀ places, (rooms.files (standsFor places).1).schedules.terms = (rooms.files places.1).schedules.terms
  pick : rooms.Weights → rooms.Safeguard → rooms.Places → List ClientRequest → rooms.Places
  picks : ∀ weights safeguard asked requests, toStaff.Admitted asked requests → let picked := pick weights safeguard asked requests
    standsFor picked = asked ∧ (picked = asked ∨ toStaff.Fits weights safeguard picked requests)
variable (rooms) in
abbrev interfaceAsRun : Interface := (proofsOnly rooms.Places (List ProofFiles) ℕ).withLinks (List ProofFiles)
variable (rooms) in
/-- A turn is a batch or a renewal of both copies. A batch's file names room and places that proved it. -/
abbrev interface : Interface := naming rooms.interfaceAsRun
def limitsFor [Lifetime] (admits : rooms.Places → List ClientRequest → Prop) : Limits (Option rooms.Places) := Limits.withLinks ⟨admits, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
/-- It proves each batch in the room that is asked for. -/
def Staff.asAsked (staff : rooms.Staff) : rooms.Provider := ⟨staff, id, fun _ => rfl, fun _ _ room _ => room, fun _ _ _ _ _ => ⟨rfl, .inl rfl⟩⟩
namespace Provider
variable (provider : rooms.Provider) (budget : LinkBudget) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (hash : Hash) (commitments : Commitment × Commitment)
def limits [Lifetime] : Limits (Option rooms.Places) := limitsFor provider.Admitted
def route (asked : Option rooms.Places) (requests : List ClientRequest) : Option rooms.Places := asked.map (provider.pick weights safeguard · requests)
/-- **The service**: one commitment and one copy for all rooms. It picks the room, scores each request, proves the batch, answers the bit check and renews its copies. -/
def service : Service rooms.interface := routed (I := rooms.interfaceAsRun) (provider.route safeguard weights)
  ((Cards.Rooms.linking provider.troupe provider.links provider.somePlaces provider.blank budget (weights, safeguard)).grading (Cards.Rooms.scores provider.troupe provider.firstClass weights))
omit provider in
def readings (shared : rooms.Proof) (evidence : List Bytes) := (rooms.bitCheck.read commitments (rooms.bitCheck.shared shared) evidence).evaluate hash
/-- The request has a score, the proof is accepted at it, and the bit check of the batch reads the request's verdict off its slot. -/
def Proved (member : ClientRequest) (proof shared : rooms.Proof) (evidence : List Bytes) : Prop :=
  ∃ scoreClass ∈ provider.score weights proof.1.1 member, let prompt := scoreClass :: member.prompt
    (rooms.verify commitments.1 prompt member.output proof).evaluate hash = true ∧ (rooms.bitCheck.check commitments prompt member.output proof).evaluate hash = true ∧ rooms.bitCheck.shared proof = rooms.bitCheck.shared shared ∧
    ∃ reading ∈ readings hash commitments shared evidence (rooms.bitCheck.slot proof), rooms.IsReading weights safeguard prompt member.output reading
/-- As Final.Provider.ServedWithLinks, at the rooms that ran. Each stands for the room that was asked, and proves all that are well formed there. -/
def Served (asked : ServiceView rooms.interface) : Prop := let view := asRun asked
  (∀ shown ∈ asked.batches, shown.2.1.1.map provider.standsFor = shown.1) ∧
  ∃ first ∈ view.published.head?, let commitments := (view.commitment, first.safeguardCommitment); let held := besideSetup (first.weights, first.safeguardWeights)
  Final.Provider.Opens (setup := rooms.setup 0) safeguard weights hash commitments ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.1) ∧
  ∀ index places file packages, view.withoutLinks.batches[index]? = some (places, file, packages) → ∃ evidence reports,
    (∀ part, (index, (), part) ∈ view.withoutLinks.parts → part = some (file.1, evidence, reports)) ∧
    (∀ slot < (rooms.files places.1).schedules.slots, (readings hash commitments (places, held file.1) evidence slot).isSome) ∧
    ∀ member slot own, (member, slot, own) ∈ packages → if (rooms.setup (provider.standsFor places).1).WellFormed (0 :: member.prompt) member.output then
      ∃ client ∈ own, provider.Proved safeguard weights hash commitments member (places, held { file.1 with client }) (places, held file.1) evidence
    else own = none
/-- **The leak**: room and places of the batch, the scores and numbers of the corrupted requests, and, for the ask of all openings, the revealed bits of the room's slots. A renewal tells nothing but that it happens. -/
def leak (batch : VerifiableInference.Batch (Option rooms.Places)) : PMF ((Option rooms.Places × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) := PMF.pure <| match batch.mode with
  | some asked => let places := provider.pick weights safeguard asked (batch.members.map (·.1)); let room := places.1; let scores := batch.corrupted.map (provider.score weights room)
    let texts := batch.members.map fun member => ((provider.score weights room member.1).getD 0 :: member.1.prompt, member.1.output)
    ((some places, scores, some (scores.map (·.isSome), Final.Provider.numbers batch)),
      some ((List.range (rooms.files room).schedules.slots).map fun slot => (rooms.setup room).shownAt slot ((rooms.setup room).wholeVerdict places.2 (weights.at room) (safeguard.at room) texts slot)))
  | none => ((none, batch.corrupted.map fun _ => none, none), none)
/-- Without bit checks no verdict is told. -/
def clientLeak (batch : VerifiableInference.Batch (Option rooms.Places)) := (provider.leak safeguard weights batch).map fun told => (told.1, ())
end Provider
namespace Staff
variable (staff : rooms.Staff)
def simulator (budget : LinkBudget) : ServiceSimulator rooms.interface (Option rooms.Places × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := rooms.interfaceAsRun) ((Cards.Rooms.linkingSimulator staff.troupe staff.links staff.somePlaces staff.blank budget).grading
    { write := fun _ score => withClass (score.getD 0), unwrite := fun _ member => { member with prompt := member.prompt.tail }, Clean := fun _ _ => True, unwrite_write := fun _ _ _ _ _ => rfl })

/-! ## One request in a proof, in a total room that the text picks -/

variable (seat : List Token × List Token → rooms.Places)
/-- The room is total and takes every text that some room takes, and the places have room for it. -/
def Seats : Prop := ∀ text other, (rooms.setup other).WellFormed text.1 text.2 → let room := rooms.setup (seat text).1
  ¬staff.first (seat text).1 ∧ room.WellFormed text.1 text.2 ∧ room.Admitted (seat text).2 [⟨0, text.1, text.2⟩]
abbrev provers := Cards.Rooms.honestSide staff.troupe staff.somePlaces staff.blank
def argument (safeguard : rooms.Safeguard) := staff.provers.argumentByMode (Ix := rooms.Weights) (Pf := rooms.Proof) seat (fun mode files => (mode, files, none, none)) endRule (·, safeguard)
  fun commitment text proof => (rooms.verify commitment text.1 text.2 proof).asExperimentStep.toCommitAndProve
def argumentSimulator := staff.provers.simulatorByMode (Pf := rooms.Proof) seat fun mode files => (mode, files, none, none)
def indexPrivacyError (queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ proofs ≤ min staff.serves (2 ^ 15) then 1 / 2 ^ 146 else 1
end Staff
variable (rooms)
def relation : CommitAndProve.IndexedRelation rooms.Weights (List Token × List Token) Unit Unit where
  rel weights text _ := rooms.ValidOutput weights text.1 text.2
  pp _ := ()
def argumentExtractor : CommitAndProve.Extractor 256 rooms.Weights (List Token × List Token) Unit Commitment rooms.Proof := ⟨rooms.extractor, fun _ _ _ _ _ => ()⟩
end KL.Final.Rooms
