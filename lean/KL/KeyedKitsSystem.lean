-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsSystem.lean: several kits on common commitments as the steps of KL/KeyedNotion.lean, with links. After KL/KeyedSystem; no line-up is named.
All kits stand on one master of the weights. A safeguard's master is a kit's own or shared. Each kit has its own working copies, so a commitment holds a head for each kit, and a link renews all kits. -/
import KL.KeyedFacts
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical

/-- Kits, the masters of their safeguards, and the secrets as each kit reads them. -/
structure Kits where
  (last guards : ℕ)
  guardOf : Fin (last + 1) → Fin guards
  /-- A kit on this master. Its commitment scheme says what the master's digest opens to. -/
  keeper : Fin guards → Fin (last + 1)
  (Mode Weights Safeguard : Fin (last + 1) → Type)
  modes : ∀ kit, Modes (Mode kit) (Weights kit) (Safeguard kit) ℕ
  part : ∀ kit, Committed (modes kit).Name (Safeguard kit)
  Fits : ∀ kit, Mode kit → List Token → List Token → Prop
  (Model Safeguards : Type)
  weights : Model → ∀ kit, Weights kit
  safeguard : Safeguards → ∀ kit, Safeguard kit
namespace Kits
variable (K : Kits)
abbrev Kit : Type := Fin (K.last + 1)
/-- A kit and a mode of it. -/
abbrev Place : Type := Σ kit, K.Mode kit
/-- The kit whose digest of the safeguard this kit shares. -/
def leader (kit : K.Kit) : K.Kit := K.keeper (K.guardOf kit)

/-! ## The verifiers -/

def forAll (check : K.Kit → Check Unit) : Check Unit := (List.finRange (K.last + 1)).forM check
/-- All kits name one digest, and the one-time file of each passes. -/
def checkModel (sealed : K.Kit → Sealed) (proof : K.Kit → Bytes) : Check Unit := do
  guard (∀ kit, (sealed kit).1 = (sealed 0).1)
  K.forAll fun kit => checkOnce (K.modes kit).model (K.modes kit).randomString 0 (sealed kit) (proof kit)
/-- Kits on one master name one digest, and the one-time file of each passes. -/
def checkSafeguards (sealed : K.Kit → Sealed) (proof : K.Kit → Bytes) : Check Unit := do
  guard (∀ kit, (sealed kit).1 = (sealed (K.leader kit)).1)
  K.forAll fun kit => checkOnce (K.part kit) (K.modes kit).randomString 0 (sealed kit) (proof kit)
def checkLinks (model safeguard : K.Kit → Sealed) (link proof : K.Kit → Bytes × Bytes) : Check Unit := K.forAll fun kit => do
  checkOnce ((K.modes kit).model.via (K.modes kit).modelLink) (K.modes kit).randomString 1 ((model kit).1, (link kit).1) (proof kit).1
  checkOnce ((K.part kit).via (K.modes kit).safeguardLink) (K.modes kit).randomString 1 ((safeguard kit).1, (link kit).2) (proof kit).2
/-- The check of KL/KeyedSystem at the kit of the key, on that kit's heads. -/
def checkAt (named : K.Place × ℕ) (model safeguard : K.Kit → Sealed) (request : Request) (proof : Proof) : Check Unit := let kit := named.1.1
  checkRequest (K.modes kit) (K.part kit) (K.Fits kit) named.1.2 named.2 (model kit) (safeguard kit) request proof

/-! ## The provider -/

abbrev ModelCoins : Type := (K.modes 0).model.Randomness
abbrev SafeguardCoins : Type := ∀ master, (K.part (K.keeper master)).Randomness
/-- A service for each kit and each pair of secrets. All start on one draw, and the start is cut in two: the model's files are made without the safeguards. -/
structure Provider where
  service : K.Model → K.Safeguards → ∀ kit, LinkingService (face (K.Mode kit)) (List ProofFiles)
  Randomness : Type
  sample : RandomizedOracleAlgorithm Randomness
  releaseModel : K.Model → Randomness → K.Kit → DeterministicOracleAlgorithm (Commitment × Bytes)
  releaseSafeguard : K.Model → K.Safeguards → Randomness → K.Kit → DeterministicOracleAlgorithm (Commitment × Bytes)
  begin : ∀ model safeguards, Randomness → ∀ kit, (service model safeguards kit).State
  modelCoins : K.Model → Randomness → K.ModelCoins
  safeguardCoins : K.Model → K.Safeguards → Randomness → K.SafeguardCoins
variable {K} (provider : K.Provider)
/-- The secrets, the draw, the services' states, the batches of each kit so far, and the links so far. -/
structure Provider.State where
  model : K.Model
  safeguards : K.Safeguards
  randomness : provider.Randomness
  state : ∀ kit, (provider.service model safeguards kit).State
  batches : K.Kit → ℕ
  links : ℕ
variable {Key : Type} (key : Key → K.Place × ℕ)
/-- **The argument.** A key names a kit, a mode of it and a score class. Openings and extractor read the digests alone. -/
def argument : Argument 256 Key K.Model K.Safeguards Request where
  ModelKey := Unit
  SafeguardsKey := Unit
  ProverKey := K.Place × ℕ
  VerifierKey := K.Place × ℕ
  Commitment := K.Kit → Sealed
  CommitProof := K.Kit → Bytes
  Proof := Proof
  ModelState := K.Model × provider.Randomness
  State := provider.State
  ModelCoins := K.ModelCoins
  SafeguardsCoins := K.SafeguardCoins
  index := .pure (some (((), ()), fun name => (key name, key name)))
  commitModel _ model := ruled do
    let randomness ← provider.sample
    let made ← each fun kit => (provider.releaseModel model randomness kit).asExperimentStep
    let made kit := cut (headLength (K.modes kit).model) (made kit)
    pure ((made · |>.1), (made · |>.2), model, randomness)
  commitSafeguards := fun _ (model, randomness) safeguards => ruled do
    let made ← each fun kit => (provider.releaseSafeguard model safeguards randomness kit).asExperimentStep
    let made kit := cut (headLength (K.part kit)) (made kit)
    pure ((made · |>.1), (made · |>.2), ⟨model, safeguards, randomness, provider.begin model safeguards randomness, fun _ => 0, 0⟩)
  opensModel _ sealed model coins := decides do guard ((← (K.modes 0).model.commit (K.modes 0).randomString (K.weights model 0) coins) = (sealed 0).1)
  opensSafeguards _ sealed safeguards coins := decides <| (List.finRange K.guards).forM fun master => do
    let kit := K.keeper master
    guard ((← (K.part kit).commit (K.modes kit).randomString (K.safeguard safeguards kit) (coins master)) = (sealed kit).1)
  modelCoins st := provider.modelCoins st.1 st.2
  safeguardsCoins st := provider.safeguardCoins st.model st.safeguards st.randomness
  verifyModel _ sealed proof := decides (K.checkModel sealed proof)
  verifySafeguards _ sealed proof := decides (K.checkSafeguards sealed proof)
  prove := fun (⟨kit, mode⟩, scoreClass) st request => ruled do
    let service := provider.service st.model st.safeguards kit
    let (file, package, state) ← service.batch (st.state kit) mode [alone scoreClass request]
    let (bitCheck, state) ← if request.bits.isSome then service.part state (st.batches kit) () else pure (none, state)
    pure (proofOf file.1 (package 0).2 bitCheck, { st with state := Function.update st.state kit state, batches := Function.update st.batches kit (st.batches kit + 1) })
  verify named model safeguard request proof := decides (K.checkAt named model safeguard request proof)
/-- **Links.** All kits renew both of their copies. -/
def linking : Linking (argument provider key) where
  Link := K.Kit → Bytes × Bytes
  LinkProof := K.Kit → Bytes × Bytes
  renew _ st := ruled do
    let made ← each fun kit => (provider.service st.model st.safeguards kit).link (st.state kit) (st.links + 1)
    let link kit := linkOf (K.modes kit) (K.part kit) (made kit).1
    pure ((link · |>.1), (link · |>.2), { st with state := (made · |>.2), links := st.links + 1 })
  verifyLink _ model safeguard link proof := decides (K.checkLinks model safeguard link proof)
  verifyOn named model safeguard link request proof := decides (K.checkAt named (fun kit => ((model kit).1, (link kit).1)) (fun kit => ((safeguard kit).1, (link kit).2)) request proof)
variable (K) in
/-- All services as one: a turn names its kit, and a mode or a link. -/
abbrev wholeFace : Interface := (Ride.Linked Unit ℕ).all fun kit => Option (K.Mode kit)
abbrev Inner (K : Kits) := ServiceSimulator K.wholeFace (Option (List Bool × List ℕ)) (Option (List ℕ))
/-- One link turn at each of these kits. -/
def linkTurns (inner : K.Inner) : List K.Kit → inner.State → PMF ((K.Kit → List ProofFiles) × inner.State)
  | [], state => pure (fun _ => [], state)
  | kit :: rest, state => do
    let (file, _, state) ← inner.batch state ⟨kit, none⟩ [] none
    let (files, state) ← linkTurns inner rest state
    pure (Function.update files kit ((file.bind Sum.getRight?).getD []), state)
/-- **The simulator** runs that of the whole service, on batches that hold one request, in the first slot, and counts its turns. It repeats its first answer to a repeated query. -/
def simulator (inner : K.Inner) (count : ℕ) : (linking provider key).Simulator Unit where
  State := inner.State × QueryLog × ℕ
  start := (inner.start count).map fun (_, published, state) => let one kit := (published kit).2.headD CodeToy.Argument.noFiles
    let model kit := cut (headLength (K.modes kit).model) ((published kit).1, (one kit).weights); let safeguard kit := cut (headLength (K.part kit)) ((one kit).safeguardCommitment, (one kit).safeguardWeights)
    some (((((), ()), fun name => (key name, key name)), ((model · |>.1), (model · |>.2)), (safeguard · |>.1), (safeguard · |>.2)), state, [], 0)
  answer := fun (state, log, turns) input => (inner.query state input).map fun (answer, state) =>
    let answer := (ProofService.firstAnswer log input).getD answer
    (answer, state, log ++ [(input, answer)], turns)
  prove := fun (state, log, turns) (name, request) _ => do
    let (file, package, state) ← inner.batch state ⟨(key name).1.1, some (key name).1.2⟩ [alone (key name).2 request] (some ([true], [0]))
    let (bitCheck, state) ← if request.bits.isSome then inner.part state turns () (some request.bits.toList) else pure (none, state)
    pure (proofOf ((file.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) ((package 0).bind (·.2)) bitCheck, state, log, turns + 1)
  renew := fun (state, log, turns) => (linkTurns inner (List.finRange _) state).map fun (files, state) =>
    let link kit := linkOf (K.modes kit) (K.part kit) (files kit)
    (((link · |>.1), (link · |>.2)), state, log, turns + (K.last + 1))

/-! ## What the proofs take from a line-up -/

variable {Drawn : Type} (budget : K.Kit → LinkBudget) (draw : RandomizedOracleAlgorithm Drawn)
  (outset : ∀ model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × ((provider.service model safeguards kit).within (budget kit)).State))
/-- The services with their budgets as one, begun after a common draw. -/
def Provider.whole (model : K.Model) (safeguards : K.Safeguards) : Service K.wholeFace :=
  Compiler.Kits.together (I := Ride.Linked Unit ℕ) draw (fun kit => (provider.service model safeguards kit).within (budget kit)) (outset model safeguards)
/-- Its start is the two releases on one draw. -/
def Starts : Prop := ∀ model safeguards hash,
  ((provider.whole budget draw outset model safeguards).start.run hash).map (fun (_, published, state) => let one kit := (published kit).2.headD CodeToy.Argument.noFiles
    (fun kit => ((published kit).1, (one kit).weights), fun kit => ((one kit).safeguardCommitment, (one kit).safeguardWeights), state)) =
  (provider.sample.run hash).map fun randomness => (fun kit => (provider.releaseModel model randomness kit).evaluate hash, fun kit => (provider.releaseSafeguard model safeguards randomness kit).evaluate hash,
    fun kit => ([], provider.begin model safeguards randomness kit), [])
/-- The provider's coins open its digests. -/
def Opens : Prop := ∀ model safeguards randomness hash,
  ((provider.releaseModel model randomness 0).evaluate hash).1 = ((K.modes 0).model.commit (K.modes 0).randomString (K.weights model 0) (provider.modelCoins model randomness)).evaluate hash ∧
  ∀ master, let kit := K.keeper master
    ((provider.releaseSafeguard model safeguards randomness kit).evaluate hash).1 = ((K.part kit).commit (K.modes kit).randomString (K.safeguard safeguards kit) (provider.safeguardCoins model safeguards randomness master)).evaluate hash
/-- The first request of a batch lies in the first slot. -/
def FirstSlot : Prop := ∀ model safeguards kit state mode requests hash,
  ∀ made ∈ (((provider.service model safeguards kit).batch state mode requests).run hash).support, (made.2.1 0).1 = 0
end Kits
end KL.Keyed
