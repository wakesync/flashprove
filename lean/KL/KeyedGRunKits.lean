-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKits.lean: the prover of KL/KeyedGRun for kits with links by kit: drawn tables, fillers and a freshly drawn slot. Definitions; the statements are in KL/KeyedGRunKitsTop. -/
import KL.KeyedGRun
import KL.KeyedGKits
import KL.KeyedFitting
import KL.AskKits
noncomputable section
open scoped ENNReal Classical
open VerifiableInference in
/-- Sites.slotsSimulator, from a table of answers. -/
def FlashProve.Compiler.Kits.Sites.slotsFrom {Report Tail : Type} [Fintype Tail] [Nonempty Tail] (S : Sites Report Tail) (table : VerifiableInference.Table) :
    ServiceSimulator ((Star.nodes S.node).asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report)) := (S.slotsProgram.simulatorFrom table).extend (Star.same _).remembering
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing

/-! ## Two changes to a provider, and the simulator -/

namespace Kits
variable {K : Kits}
/-- It first draws one of several providers, the same for all kits. -/
def Provider.drawn {count : ℕ} (provider : Fin (count + 1) → K.Provider) : K.Provider where
  service model safeguards kit := .behind (.sample count .done) fun i => (provider i).service model safeguards kit
  Randomness := Σ i, (provider i).Randomness
  sample := .sample count fun i => (provider i).sample.bind fun drawn => .done ⟨i, drawn⟩
  releaseModel model r := (provider r.1).releaseModel model r.2
  releaseSafeguard model safeguards r := (provider r.1).releaseSafeguard model safeguards r.2
  begin model safeguards r kit := ⟨r.1, (provider r.1).begin model safeguards r.2 kit⟩
  modelCoins model r := (provider r.1).modelCoins model r.2
  safeguardCoins model safeguards r := (provider r.1).safeguardCoins model safeguards r.2
/-- **It proves a request in a batch among others**, as Keyed.Provider.seated, at the kit of the key. The slot is a fresh draw. -/
def Provider.seated (provider : K.Provider) (seating : Seating K.Place) (company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest) : K.Provider :=
  { provider with
    service model safeguards kit := let service := provider.service model safeguards kit
      { State := service.State × ℕ
        start := service.start.bind fun y => .done (y.1, y.2.1, y.2.2, 0)
        batch σ mode requests := let x := requests.headD ⟨0, [], []⟩
          .sample (seating.bound ⟨kit, mode⟩ x) fun r => let slot := seating.slot ⟨kit, mode⟩ x r
            (service.batch σ.1 mode (company model safeguards ⟨kit, mode⟩ x r)).bind fun y => .done (y.1, fun _ => y.2.1 slot, y.2.2, slot)
        part σ batch ask := (service.part σ.1 batch ask).bind fun y => .done (y.1.map (slotPart (some σ.2)), y.2, σ.2)
        link σ number := (service.link σ.1 number).bind fun y => .done (y.1, y.2, σ.2) }
    begin model safeguards r kit := (provider.begin model safeguards r kit, 0) }
/-- The two in turn. -/
def Provider.dealing {count : ℕ} (provider : Fin (count + 1) → K.Provider) (seating : Seating K.Place) (company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest) : K.Provider :=
  (Provider.drawn provider).seated seating company
abbrev slotFace (K : Kits) : Interface := K.wholeFace.asking (Option ℕ)
abbrev BySlot (K : Kits) := ServiceSimulator K.slotFace (Option (List Bool × List ℕ)) (Option (List ℕ))
/-- As Kits.simulatorByKit, but it draws the slot by the public law, and opens this slot alone. It is told nothing of the other requests. -/
def seatedByKit (provider : K.Provider) {Key : Type} (key : Key → K.Place × ℕ) (inner : K.BySlot) (seating : Seating K.Place) (count : ℕ) : (byKit provider key).Simulator Unit where
  State := inner.State × QueryLog × ℕ
  start := (inner.start count).map fun (_, published, state) => let one kit := (published kit).2.headD CodeToy.Argument.noFiles
    let model kit := cut (headLength (K.modes kit).model) ((published kit).1, (one kit).weights); let safeguard kit := cut (headLength (K.part kit)) ((one kit).safeguardCommitment, (one kit).safeguardWeights)
    some (((((), ()), fun name => (key name, key name)), ((model · |>.1), (model · |>.2)), (safeguard · |>.1), (safeguard · |>.2)), state, [], 0)
  answer := fun (state, log, turn) input => (inner.query state input).map fun (answer, state) =>
    let answer := (ProofService.firstAnswer log input).getD answer
    (answer, state, log ++ [(input, answer)], turn)
  prove := fun (state, log, turn) (name, request) _ => let place := (key name).1; let x := alone (key name).2 request
    (PMF.uniformOfFintype (Fin (seating.bound place x + 1))).bind fun r => let slot := seating.slot place x r
      (inner.batch state ⟨place.1, some place.2⟩ [x] (some ([true], [slot]))).bind fun (file, package, state) =>
        (if request.bits.isSome then inner.part state turn (some slot) (some request.bits.toList) else .pure (none, state)).map fun (bitCheck, state) =>
          (proofOf ((file.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) ((package 0).bind (·.2)) bitCheck, state, log, turn + 1)
  renew := fun kit (state, log, turn) => (inner.batch state ⟨kit, none⟩ [] none).map fun (file, _, state) => (linkOf (K.modes kit) (K.part kit) ((file.bind Sum.getRight?).getD []), state, log, turn + 1)
/-- What the proofs take from a line-up: the drawn service of all kits behind a first step, whose reports are asked by slot. -/
def slotService {X Drawn : Type} {count : ℕ} (first : DeterministicOracleAlgorithm X) (p : Fin (count + 1) → X → K.Provider) (budget : K.Kit → LinkBudget) (draw : RandomizedOracleAlgorithm Drawn)
    (outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((p i x).service model safeguards kit).within (budget kit)).State)) (model : K.Model) (safeguards : K.Safeguards) : Service K.slotFace :=
  drawnService fun i => ((Provider.behind first (p i)).whole budget (drawBehind first draw) (outsetBehind first (p i) budget (outset i)) model safeguards).asking () slotPart
end Kits

/-! ## Kits beside one another -/

namespace Beside
open KL.Klv KL.Final
variable (J : Final.Beside)
/-- **What the provider runs**: rules to draw from, and a dealer. -/
structure Run (seating : Seating (kits J).Place) where
  count : ℕ
  rules : Fin (count + 1) → Rule J
  dealer : Dealer (Admits J) seating J.Weights (Safeguards J)
variable {J} {seating : Seating (kits J).Place} (run : Run J seating)
def Run.provider (made : J.Made) : (tagged J).Provider := .dealing (fun i => (run.rules i).onceProvider made) (seating.on (untagged J)) fun w s m => run.dealer.batch w s (untagged J m)
/-- At each draw the batch holds the request at its slot, and beside the one-time tables of each rule some tables meet the room's rules on it. -/
def Run.Deals (weights : J.Weights) (safeguards : Safeguards J) (place : (kits J).Place) (x : ClientRequest) : Prop := ∀ r ≤ seating.bound place x, let batch := run.dealer.batch weights safeguards place x r
  (∀ i, ((run.rules i).routines weights safeguards place.1).troupe.Fits (weights.1 _, safeguards.1 _) place.2 batch) ∧ batch[seating.slot place x r]? = some x
/-- All right requests that it deals, also in first rooms. -/
def Run.fitting {Key : Type} (key : Key → (kits J).Place × ℕ) : Relation Key J.Weights (Safeguards J) Request Unit := Fitting.relation key (Valid J) (IsVerdict J) fun w s place l => ∀ x ∈ l, run.Deals w s place x
variable (J) in
/-- That of KL/KeyedKitsBeside, but a key takes each request that has room at any of its places. -/
def seatedRelation {Key : Type} (key : Key → (kits J).Place × ℕ) : Relation Key J.Weights (Safeguards J) Request Unit := Keyed.relation key (Valid J) (IsVerdict J) (HasRoom (Admits J))
/-- The service's simulator, as onceInner; it opens each slot at its ask. -/
def slotsInner (standIn : J.StandIn) : (tagged J).BySlot := .behind J.making.asExperimentStep fun made table =>
  ((Final.Beside.taggedFleetUnder standIn.tables (Final.Beside.stamped J.own made)).sites standIn.secrets).slotsFrom table
variable {Key : Type} (key : Key → (seals J).Place × ℕ) (standIn : J.StandIn) [Lifetime]
/-- As Outers.namedByKit, with this provider and the simulator that draws the slot. -/
def Run.named : NamedByKey 256 Key J.Weights (Safeguards J) Request Unit (Fin (J.last + 1)) :=
  let Y := outers J; let I := index J (roomOf key); let P := Y.serving run.provider; let O := Y.ahead run.provider key I
  ⟨O.argument, O.byKey (Y.seals.byKit P key I endRule) Y.checkLinkAt, O.extractor (Y.seals.extractor P key I (Sets.extractor J.sets) (safeguardsExtractor J)),
    O.simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit P key I (Kits.seatedByKit P _ (slotsInner standIn) (seating.on (untagged J)) Lifetime.turns))⟩
end Beside

/-! ## The scheme -/

namespace AsRun.Kits
open KL.Klv KL.Final
open OwnCounts (Planner PublicParameters Par)
variable [Lifetime] {copies : ℕ}
def relation (pp : PublicParameters) : Relation pp.Key pp.Model pp.Safeguards Request Unit := Keyed.relation pp.key (fun place weights => (pp.kit place.1).Valid place.2 (weights.1 _))
  (fun place weights safeguards => (pp.kit place.1).IsVerdict place.2 (weights.1 _) (safeguards.1 _)) (HasRoom fun place => (pp.kit place.1).Admitted place.2)
abbrev Seatings : Type := ∀ pp : PublicParameters, Seating pp.Place
variable (copies) in
abbrev Runs (seatings : Seatings) : Type := ∀ (pp : PublicParameters) (passes : pp.Passes copies), Beside.Run passes.beside (seatings pp)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) {seating : Seating pp.Place} (run : Beside.Run passes.beside seating) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit := run.named pp.key passes.standIn
end AsRun.Kits
end KL.Keyed
