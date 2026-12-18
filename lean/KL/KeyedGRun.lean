-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRun.lean: a prover for the single theorem that is closer to «fp prove»: drawn tables, keys, fillers, a drawn slot. Definitions; the statements are in KL/KeyedGRunTop. -/
import KL.OnceSchemeSetup
import KL.OnceSchemeRooms
import KL.SlotAsk
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing

/-! ## Slot and company -/

section
variable {Mode M W S : Type}
/-- Each of the requests lies in some batch that the mode admits, at any slot. -/
def HasRoom (Admits : Mode → List ClientRequest → Prop) (mode : Mode) (requests : List ClientRequest) : Prop := ∀ x ∈ requests, ∃ batch, Admits mode batch ∧ x ∈ batch
/-- **The law of the slot**, which is public: a number up to a bound is drawn, and names the slot. Both follow places and request alone. -/
structure Seating (Mode : Type) where
  bound : Mode → ClientRequest → ℕ
  slot : Mode → ClientRequest → ℕ → ℕ
def Seating.on (seating : Seating Mode) (mode : M → Mode) : Seating M := ⟨(seating.bound <| mode ·), (seating.slot <| mode ·)⟩
/-- **The batch around a request**: any admitted texts, right for the model or not; blanks only in shared slots. It may follow the secrets and the draw. -/
structure Dealer (Admits : Mode → List ClientRequest → Prop) (seating : Seating Mode) (W S : Type) where
  batch : W → S → Mode → ClientRequest → ℕ → List ClientRequest
  fits : ∀ w s mode x, HasRoom Admits mode [x] → ∀ r ≤ seating.bound mode x, Admits mode (batch w s mode x r) ∧ (batch w s mode x r)[seating.slot mode x r]? = some x
end

/-! ## Three changes to a provider -/

/-- What a key schedule is told at a turn: the secrets, and a batch with its mode and all its requests, or a link. -/
abbrev Turn (M W S : Type) : Type := ((W × S) × Option M × List ClientRequest) ⊕ Empty
namespace Provider
variable {M W S A B : Type}
/-- It first draws one of several providers, and with it its tables, such as secret signs. -/
def drawn {count : ℕ} (provider : Fin (count + 1) → Provider M W S A B) : Provider M W S A B where
  service weights safeguard := .behind (.sample count .done) fun i => (provider i).service weights safeguard
  Randomness := Σ i, (provider i).Randomness
  sample := .sample count fun i => (provider i).sample.bind fun drawn => .done ⟨i, drawn⟩
  releaseModel weights r := (provider r.1).releaseModel weights r.2
  releaseSafeguard weights safeguard r := (provider r.1).releaseSafeguard weights safeguard r.2
  begin weights safeguard r := ⟨r.1, (provider r.1).begin weights safeguard r.2⟩
  modelCoins weights r := (provider r.1).modelCoins weights r.2
  safeguardCoins weights safeguard r := (provider r.1).safeguardCoins weights safeguard r.2
/-- **All its draws are hashed from keys**, as in Service.derived: those of both commitments, of each batch and of each link. It keeps seeds, keys and notes. -/
def fromKeys (provider : Provider M W S A B) (keys : KeyPlan (Turn M W S)) : Provider M W S A B := let D := keys.derivation
  { service weights safeguard := let service := provider.service weights safeguard
      { State := service.State × List BitString × D.Notes
        start := (D.derive service.start [] []).bind fun y => .done (y.1.1, y.1.2.1, y.1.2.2, y.2)
        batch σ mode requests := (D.derive (service.batch σ.1 mode requests) σ.2.1 (.call (.inl ((weights, safeguard), some mode, requests)) :: σ.2.2)).bind fun y => .done (y.1.1, y.1.2.1, y.1.2.2, y.2)
        part σ batch ask := (service.part σ.1 batch ask).bind fun y => .done (y.1, y.2, σ.2)
        link σ number := (D.derive (service.link σ.1 number) σ.2.1 (.call (.inl ((weights, safeguard), none, [])) :: σ.2.2)).bind fun y => .done (y.1.1, y.1.2, y.2) }
    Randomness := provider.Randomness × List BitString × D.Notes
    sample := D.derive provider.sample [] []
    releaseModel weights r := provider.releaseModel weights r.1
    releaseSafeguard weights safeguard r := provider.releaseSafeguard weights safeguard r.1
    begin weights safeguard r := (provider.begin weights safeguard r.1, r.2)
    modelCoins weights r := provider.modelCoins weights r.1
    safeguardCoins weights safeguard r := provider.safeguardCoins weights safeguard r.1 }
/-- **It proves a request in a batch among others.** The slot is a fresh draw. It gives out the file of this slot and, if asked, its report. -/
def seated (provider : Provider M W S A B) (seating : Seating M) (company : W → S → M → ClientRequest → ℕ → List ClientRequest) : Provider M W S A B :=
  { provider with
    service weights safeguard := let service := provider.service weights safeguard
      { State := service.State × ℕ
        start := service.start.bind fun y => .done (y.1, y.2.1, y.2.2, 0)
        batch σ mode requests := let x := requests.headD ⟨0, [], []⟩
          .sample (seating.bound mode x) fun r => let slot := seating.slot mode x r
            (service.batch σ.1 mode (company weights safeguard mode x r)).bind fun y => .done (y.1, fun _ => y.2.1 slot, y.2.2, slot)
        part σ batch ask := (service.part σ.1 batch ask).bind fun y => .done (y.1.map (slotPart (some σ.2)), y.2, σ.2)
        link σ number := (service.link σ.1 number).bind fun y => .done (y.1, y.2, σ.2) }
    begin weights safeguard r := (provider.begin weights safeguard r, 0) }
/-- The three in turn. -/
def asRun {count : ℕ} (provider : Fin (count + 1) → Provider M W S A B) (keys : KeyPlan (Turn M W S)) (seating : Seating M) (company : W → S → M → ClientRequest → ℕ → List ClientRequest) : Provider M W S A B :=
  ((drawn provider).fromKeys keys).seated seating company
end Provider

/-! ## The simulator -/

abbrev BySlot (M : Type) := ServiceSimulator (((face M).withLinks (List ProofFiles)).asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List ℕ))
section
variable {M W S Key : Type} (modes : Modes M W S ℕ) (part : Committed modes.Name S) (Fits : M → List Token → List Token → Prop) (provider : Provider M W S modes.model.Randomness part.Randomness) (key : Key → M × ℕ)
/-- As Keyed.simulator, but it draws the slot by the public law, and opens this slot alone. It is told nothing of the other requests. -/
def seatedSimulator (inner : BySlot M) (seating : Seating M) (turns : ℕ) : (linking modes part Fits provider key).Simulator Unit where
  State := inner.State × QueryLog × ℕ
  start := (inner.start turns).map fun (commitment, files, state) => let one := files.headD CodeToy.Argument.noFiles
    some (((((), ()), fun name => (key name, key name)), cut (headLength modes.model) (commitment, one.weights), cut (headLength part) (one.safeguardCommitment, one.safeguardWeights)), state, [], 0)
  answer := fun (state, log, turn) input => (inner.query state input).map fun (answer, state) =>
    let answer := (ProofService.firstAnswer log input).getD answer
    (answer, state, log ++ [(input, answer)], turn)
  prove := fun (state, log, turn) (name, request) _ => let mode := (key name).1; let x := alone (key name).2 request
    (PMF.uniformOfFintype (Fin (seating.bound mode x + 1))).bind fun r => let slot := seating.slot mode x r
      (inner.batch state (some mode) [x] (some ([true], [slot]))).bind fun (file, package, state) =>
        (if request.bits.isSome then inner.part state turn (some slot) (some request.bits.toList) else .pure (none, state)).map fun (bitCheck, state) =>
          (proofOf ((file.bind (·.getLeft?)).elim CodeToy.Argument.noFiles (·.1)) ((package 0).bind (·.2)) bitCheck, state, log, turn + 1)
  renew := fun (state, log, turn) => (inner.batch state none [] none).map fun (file, _, state) => (linkOf modes part ((file.bind (·.getRight?)).getD []), state, log, turn + 1)
end
/-- For files without weights, where nothing is to be hidden. -/
def idleBySlot {M : Type} : BySlot M := ⟨Unit, fun _ => pure (default, [], ()), fun _ _ => pure (default, ()), fun _ _ _ _ => pure (none, fun _ => none, ()), fun _ _ _ _ => pure (none, ())⟩

namespace AsRun
open KL.Klv hiding turns
open KL.Final
open Keyed.Once (serving stamped)
open Lifetime (turns)
variable [Lifetime]

/-! ## One setup -/

namespace OneSetup
open Keyed.OneSetup (Planner PublicParameters Par)
/-- That of KL/KeyedSetup, but a key takes each request that has room at any of its places. -/
def relation (pp : PublicParameters) : Relation pp.Key pp.files.Weights pp.files.Safeguard Request Unit :=
  Keyed.relation pp.key (fun _ => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) (HasRoom pp.files.Admitted)
variable {pp : PublicParameters}
/-- **What the provider runs**: rules to draw from, a key schedule, and a dealer. -/
structure Run (passes : pp.Passes) (seating : Seating pp.files.Places) where
  count : ℕ
  rules : Fin (count + 1) → Keyed.OneSetup.Rule passes
  keys : KeyPlan (Turn (pp.files.Places × Tag) pp.files.Weights pp.files.Safeguard)
  dealer : Dealer pp.files.Admitted seating pp.files.Weights pp.files.Safeguard
def provider {passes : pp.Passes} {seating} (run : Run passes seating) (made : Stamps) : Keyed.Provider (pp.files.Places × Tag) pp.files.Weights pp.files.Safeguard pp.files.tagged.model.Randomness pp.files.safeguardPart.Randomness :=
  .asRun (fun i => Keyed.Once.OneSetup.provider (run.rules i) made) run.keys (seating.on (·.1)) fun w s m => run.dealer.batch w s m.1
/-- The service's simulator, named by the public parameters alone. -/
def inner (passes : pp.Passes) : BySlot (pp.files.Places × Tag) :=
  if served : ∃ provider : Final.Provider passes.setup, provider.plans = pp.plans then
    let standIn := passes.setup.standIn pp.plans served; let S := pp.files.kernel; let n := pp.files.schedules.describe.length; let first := (standIn.somePlaces, someTag)
    .behind ((S.named S.ownNames).makeOnce pp.files.onceFrame).asExperimentStep fun made table => let N := stamped S S.ownNames made
      (S.dressedTagged pp.planned standIn.tables first pp.trees N n).slotsSimulator (S.laterTagged pp.planned standIn.tables (pp.plans.links pp.files.schedules.pair) first pp.trees N n) table ⟨pp.par.links, pp.par.requests⟩
  else idleBySlot
/-- As Once.OneSetup.keyed, with this provider. -/
def keyed {passes : pp.Passes} {seating} (run : Run passes seating) : Named 256 pp.Key pp.files.Weights pp.files.Safeguard Request Unit :=
  let Y : Paths.Outer (Indexed.paired pp.files.tagged id) := pp.files.outer; let part := pp.files.safeguardPart; let Fits (_ : pp.files.Places × Tag) := pp.files.WellFormed
  let index := Indexed.OneSetup.index passes; let P := serving Y part (provider run)
  (Keyed.Once.ahead Y part Fits (provider run) pp.key index).named (Indexed.extractor Y.inner part Fits P pp.key index pp.files.extractor pp.files.safeguardExtractor)
    (Indexed.simulator Y.inner part Fits P pp.key index (seatedSimulator pp.files.tagged part Fits P _ (inner passes) (seating.on (·.1)) turns))
abbrev Seatings : Type := ∀ pp : PublicParameters, Seating pp.files.Places
abbrev Runs (seatings : Seatings) : Type 1 := ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes (seatings pp)
end OneSetup

/-! ## Rooms -/

namespace Rooms
open Keyed.Rooms (Planner PublicParameters)
open Keyed.OneSetup (Par)
open Indexed.Rooms (Tagged place modes)
def relation (pp : PublicParameters) : Relation pp.Key pp.Weights pp.Safeguard Request Unit := Keyed.relation pp.key pp.Valid pp.IsVerdict (HasRoom pp.Admitted)
variable {pp : PublicParameters}
structure Run (passes : pp.Passes) (seating : Seating pp.Mode) where
  count : ℕ
  rules : Fin (count + 1) → passes.Rule
  keys : KeyPlan (Turn (Tagged passes.rooms) pp.Weights pp.Safeguard)
  dealer : Dealer pp.Admitted seating pp.Weights pp.Safeguard
def flat (passes : pp.Passes) (m : Tagged passes.rooms) : pp.Mode := ⟨m.1, m.2.1⟩
def provider {passes : pp.Passes} {seating} (run : Run passes seating) (made : Stamps) : Keyed.Provider (Tagged passes.rooms) pp.Weights pp.Safeguard (modes passes.rooms).model.Randomness (pp.room 0).safeguardPart.Randomness :=
  .asRun (fun i => Keyed.Once.Rooms.serving passes (run.rules i) made) run.keys (seating.on (flat passes)) fun w s m => run.dealer.batch w s (flat passes m)
def inner (passes : pp.Passes) : BySlot (Tagged passes.rooms) :=
  if some : Nonempty pp.Weights then let staff := passes.staff some; let rooms := passes.rooms
    .behind rooms.outer.make.asExperimentStep fun made table => (Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesAt made)).slotsSimulator
      (Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (rooms.namesAt made)) table ⟨pp.par.links, pp.par.requests⟩
  else idleBySlot
def keyed {passes : pp.Passes} {seating} (run : Run passes seating) : Named 256 pp.Key pp.Weights pp.Safeguard Request Unit :=
  let Y : Paths.Outer (Indexed.paired (modes passes.rooms) (place _)) := passes.rooms.outer; let part := (pp.room 0).safeguardPart; let Fits (m : Tagged passes.rooms) := (pp.room m.1).WellFormed
  let P := serving Y part (provider run); let index := Indexed.Rooms.index passes.rooms fun name : pp.Key => name.1.1
  (Keyed.Once.ahead Y part Fits (provider run) pp.key index).named (Indexed.extractor Y.inner part Fits P pp.key index passes.rooms.extractor passes.rooms.safeguardExtractor)
    (Indexed.simulator Y.inner part Fits P pp.key index (seatedSimulator (modes passes.rooms) part Fits P _ (inner passes) (seating.on (flat passes)) turns))
abbrev Seatings : Type := ∀ pp : PublicParameters, Seating pp.Mode
abbrev Runs (seatings : Seatings) : Type 1 := ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes (seatings pp)
end Rooms
end AsRun
end KL.Keyed
