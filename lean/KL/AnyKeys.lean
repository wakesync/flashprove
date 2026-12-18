-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyKeys.lean: any family of setups (keys) on one pair of commitments and one copy, with their provider. After KL/RoomsSystem and KL/RoomsProvider. -/
import KL.GlueAdopt
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
/-- **Keys** under names of any type, so no list is fixed: accepted public files that share the one-time side of one of them. -/
structure Keys (Name : Type) where
  base : Name
  files : Name → Files
  further : Name → Option (Says.Further × String)
  shared : Name → Bool
  accepted : ∀ key, PublicFiles.Accepted ⟨files key, further key, shared key⟩
  listed : ∀ key, PublicFiles.Listed ⟨files key, further key, shared key⟩
  alike : ∀ key, (files key).Alike (files base)
  settings : ∀ key, (further key).map (·.1) = (further base).map (·.1)
namespace Keys
variable {Name : Type} (keys : Keys Name)
/-- Each key is a setup. -/
def setup (key : Name) : Setup := ⟨⟨keys.files key, keys.further key, keys.shared key⟩, keys.accepted key, keys.listed key⟩
/-- A key with places in it. -/
abbrev Places : Type := Σ key, (keys.setup key).Places

/-! ## Weights, valid outputs, verdicts -/

def Weights : Type := (keys.setup keys.base).Weights
def Safeguard : Type := (keys.setup keys.base).Safeguard
variable {keys} in
/-- The same vector, as the weights of a key. -/
def Weights.at (weights : keys.Weights) (key : Name) : (keys.setup key).Weights :=
  have k := (keys.alike key).secrets (keys.settings key) false false; ⟨weights.1, (congrArg (clip · _) k.1.1).trans weights.2.1, (congrFun k.2.1 _).mpr weights.2.2⟩
variable {keys} in
def Safeguard.at (safeguard : keys.Safeguard) (key : Name) : (keys.setup key).Safeguard :=
  have k := (keys.alike key).secrets (keys.settings key) false false; ⟨safeguard.1, (congrArg (clip · _) k.1.2).trans safeguard.2.1, (congrFun k.2.2 _).mpr safeguard.2.2⟩
/-- **The relation**: some key takes the request, and the output is valid in every key that does. -/
def ValidOutput (weights : keys.Weights) (prompt output : List Token) : Prop := (∃ key, (keys.setup key).WellFormed prompt output) ∧
  ∀ key, (keys.setup key).WellFormed prompt output → (keys.setup key).ValidOutput (weights.at key) prompt output
/-- The function of all keys (keysAgree). -/
def nextToken : keys.Weights → List Token → Option Token := (keys.setup keys.base).nextToken

/-! ## The protocol and its compilation -/

/-- The one-time proofs that all keys share, and the batch of each. -/
def protocols : Modes keys.Places keys.Weights keys.Safeguard ℕ := { (keys.setup keys.base).protocols with Name := ℕ, Proof := ProofFiles, batch places := (keys.setup places.1).protocols.batch places.2 }
def commit := (keys.setup keys.base).commit
def commitSafeguard := (keys.setup keys.base).commitSafeguard
/-- A reading is the batch's key and places with a verdict. -/
def bitCheck : BitCheck := (keys.protocols.bitCheckLinked false).underRule endRule
def extractor : Commitment → QueryLog → Option keys.Weights := (keys.setup keys.base).extractor
def safeguardExtractor : Commitment → QueryLog → Option keys.Safeguard := (keys.setup keys.base).safeguardExtractor
def IsReading (weights : keys.Weights) (safeguard : keys.Safeguard) (prompt output : List Token) (reading : keys.bitCheck.Reading) : Prop :=
  (keys.setup reading.1.1).IsVerdict (weights.at reading.1.1) (safeguard.at reading.1.1) prompt output reading.2

/-! ## The provider -/

/-- The plans of each key pass their checks and fit those of the base, which is total. -/
def Planned (plans : Name → Scrolls) (first : Name → Bool) : Prop := let H key := (plans key).plans (keys.files key).schedules.pair
  let knows key := ((plans key).fills.getD 0 {}).knows.filter (· ∉ (keys.files keys.base).schedules.index.here.claims)
  (¬first keys.base ∧ ∀ key, ((H key).fit (H keys.base) = H key ∧ (H key).opens ≤ (H keys.base).opens ∧ knows key ⊆ knows keys.base) ∧ let f := keys.files key
    Cards.Rooms.passing f.schedules f.certificates f.layout f.oneTimeNames f.batchNames (plans key) (2 ^ 51) (keys.shared key) (first key) ((keys.further key).map (·.1))) ∧
  ∀ key, honestLinks (keys.files key).schedules (plans key)
/-- Plans, a rule to fill the one-time tables and the index, any rule to fill the batches' tables (where it misses the rules, tables that meet them stand in), the tokens that end a reply, and any places. -/
structure Staff where
  plans : Name → Scrolls
  first : Name → Bool
  accepted : keys.Planned plans first
  tables : (keys.setup keys.base).kernel.Witnesses
  meets : (keys.setup keys.base).kernel.Meets ((plans keys.base).plans (keys.files keys.base).schedules.pair) tables
  fill : List Bytes → keys.Places → (keys.setup keys.base).kernel.Secrets → Texts → Leaves (ZMod p128)
  endTokens : ClientRequest → List Token
  somePlaces : keys.Places
variable {keys}
namespace Staff
variable (staff : keys.Staff)
abbrev planned (key : Name) : PairPlans := (staff.plans key).plans (keys.files key).schedules.pair
/-- The keys' programs on the one-time side of the base. -/
def troupe : Troupe p128 Name := ⟨⟨(keys.setup keys.base).kernel, fun key => (keys.setup key).kernel.shift⟩, staff.planned keys.base, staff.tables, staff.planned, staff.fill,
  fun places secrets texts slot => (keys.setup places.1).shownAt slot ((keys.setup places.1).wholeVerdict places.2 (Weights.at secrets.1 places.1) (Safeguard.at secrets.2 places.1) texts slot), 0⟩
abbrev firstClass (_ : keys.Weights) (member : ClientRequest) : ℕ := since (staff.endTokens member) member.output
def score (weights : keys.Weights) (key : Name) (member : ClientRequest) : Option ℕ :=
  ((List.range 42).rotate (staff.firstClass weights member)).find? fun scoreClass => (keys.setup key).ValidOutput (weights.at key) (scoreClass :: member.prompt) member.output
/-- Clients ask for a total key, with requests that it admits and no class. -/
def Admitted (places : keys.Places) (requests : List ClientRequest) : Prop := ¬staff.first places.1 ∧ (keys.setup places.1).Admitted places.2 (requests.map (withClass 0))
/-- Some tables meet the rules of the key's program on these requests with their scores. -/
def Fits (weights : keys.Weights) (safeguard : keys.Safeguard) (places : keys.Places) (requests : List ClientRequest) : Prop :=
  staff.troupe.Fits (weights, safeguard) places (requests.map fun member => withClass ((staff.score weights places.1 member).getD 0) member)
/-- Secrets at which every program proves the empty batch; the simulators run the provers there. -/
def blank : staff.troupe.Secrets := @Classical.epsilon _ ⟨(staff.tables.model.blank, staff.tables.blank)⟩ fun secrets => ∀ mode, staff.troupe.Fits secrets mode []
abbrev links := (staff.plans keys.base).links (keys.files keys.base).schedules.pair
def serves : ℕ := (staff.plans keys.base).serves (keys.files keys.base).schedules.pair
/-- The budget counts renewals, and batches of all keys since the last one. -/
def Renews (budget : LinkBudget) : Prop := budget.links * Scrolls.reads (keys.files keys.base).schedules.pair ≤ (staff.plans keys.base).spare (keys.files keys.base).schedules.pair ∧ budget.links ≤ 2 ^ 15 ∧ budget.batches ≤ staff.serves
end Staff
variable (keys) in
/-- **The provider** also picks key and places for a batch: those asked for, or such on the same terms as stand in for them and fit. The pick may follow the secrets and all texts of the batch. -/
structure Provider extends keys.Staff where
  standsFor : keys.Places → keys.Places
  sameTerms : ∀ places, (keys.files (standsFor places).1).schedules.terms = (keys.files places.1).schedules.terms
  pick : keys.Weights → keys.Safeguard → keys.Places → List ClientRequest → keys.Places
  picks : ∀ weights safeguard asked requests, toStaff.Admitted asked requests → let picked := pick weights safeguard asked requests
    standsFor picked = asked ∧ (picked = asked ∨ toStaff.Fits weights safeguard picked requests)
variable (keys) in
abbrev interfaceAsRun : Interface := (proofsOnly keys.Places (List ProofFiles) ℕ).withLinks (List ProofFiles)
/-- It proves each batch in the key that is asked for. -/
def Staff.asAsked (staff : keys.Staff) : keys.Provider := ⟨staff, id, fun _ => rfl, fun _ _ key _ => key, fun _ _ _ _ _ => ⟨rfl, .inl rfl⟩⟩
namespace Provider
variable (provider : keys.Provider) (budget : LinkBudget) (safeguard : keys.Safeguard) (weights : keys.Weights) (hash : Hash) (commitments : Commitment × Commitment)
def route (asked : Option keys.Places) (requests : List ClientRequest) : Option keys.Places := asked.map (provider.pick weights safeguard · requests)
/-- **The leak**: key and places of the batch, the scores and numbers of the corrupted requests, and, for the ask of all openings, the revealed bits of the key's slots. A renewal tells nothing but that it happens. -/
def leak (batch : VerifiableInference.Batch (Option keys.Places)) : PMF ((Option keys.Places × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) := PMF.pure <| match batch.mode with
  | some asked => let places := provider.pick weights safeguard asked (batch.members.map (·.1)); let key := places.1; let scores := batch.corrupted.map (provider.score weights key)
    let texts := batch.members.map fun member => ((provider.score weights key member.1).getD 0 :: member.1.prompt, member.1.output)
    ((some places, scores, some (scores.map (·.isSome), Final.Provider.numbers batch)),
      some ((List.range (keys.files key).schedules.slots).map fun slot => (keys.setup key).shownAt slot ((keys.setup key).wholeVerdict places.2 (weights.at key) (safeguard.at key) texts slot)))
  | none => ((none, batch.corrupted.map fun _ => none, none), none)
end Provider
/-- **A routine** for one safeguard and one model. Its one-time tables and index meet the rules there (the index as the base's empty batch asks), and it owes nothing elsewhere. Batches are filled as by a staff. -/
structure Routine (staff : keys.Staff) (safeguard : keys.Safeguard) (weights : keys.Weights) where
  tables : (keys.setup keys.base).kernel.Witnesses
  meets : (keys.setup keys.base).kernel.MeetsAt (staff.planned keys.base) (fun _ _ => False) tables (weights, safeguard)
  fill : List Bytes → keys.Places → (keys.setup keys.base).kernel.Secrets → Texts → Leaves (ZMod p128)
namespace Routine
variable {staff : keys.Staff} {safeguard weights} (routine : Routine staff safeguard weights)
def troupe : Troupe p128 Name := { staff.troupe with W := routine.tables, tables := routine.fill }
end Routine
end Keys
end KL.Final
