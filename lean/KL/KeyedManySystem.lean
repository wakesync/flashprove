-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedManySystem.lean: one working copy of the weights under the safeguards of several kits, as the steps of KL/KeyedNotion.lean, with links. The verifiers are those of KL/KeyedKitsSystem. -/
import KL.KeyedKitsSystem
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.Many
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
variable (K : Kits)
/-- The ID and two files of the weights' commitment, and of each safeguard's. -/
abbrev Posts : Type := Star.Posted × (K.Kit → Star.Posted)
abbrev face : Interface := proofsOnly K.Place (Posts K) ℕ
abbrev linked : Interface := (face K).withLinks (Posts K)
/-- One service for all kits. The model's one file is made without the safeguards. -/
structure Provider where
  service : K.Model → K.Safeguards → LinkingService (face K) (Posts K)
  Randomness : Type
  sample : RandomizedOracleAlgorithm Randomness
  releaseModel : K.Model → Randomness → DeterministicOracleAlgorithm (Commitment × Bytes)
  releaseSafeguard : K.Safeguards → Randomness → K.Kit → DeterministicOracleAlgorithm (Commitment × Bytes)
  begin : ∀ model safeguards, Randomness → DeterministicOracleAlgorithm (service model safeguards).State
  modelCoins : K.Model → Randomness → K.ModelCoins
  safeguardCoins : K.Safeguards → Randomness → K.SafeguardCoins
variable {K} (provider : Provider K)
structure Provider.State where
  model : K.Model
  safeguards : K.Safeguards
  randomness : provider.Randomness
  state : (provider.service model safeguards).State
  (batches links : ℕ)
/-- It lends the verifiers their type and serves nothing. -/
def Provider.idle : K.Provider :=
  ⟨fun _ _ _ => ⟨⟨Unit, .done (default, [], ()), fun _ _ _ => .done ((CodeToy.Argument.noFiles, default), default, ()), fun _ _ _ => .done (none, ())⟩, fun _ _ => .done ([], ())⟩, provider.Randomness, provider.sample,
    fun model drawn _ => provider.releaseModel model drawn, fun _ => provider.releaseSafeguard, fun _ _ _ _ => (), provider.modelCoins, fun _ => provider.safeguardCoins⟩
/-- One file of the weights, cut for each kit, and a file for each safeguard. -/
def sealedModel (made : Commitment × Bytes) : (K.Kit → Sealed) × (K.Kit → Bytes) := let made kit := cut (headLength (K.modes kit).model) made; ((made · |>.1), (made · |>.2))
def sealedSafeguards (made : K.Kit → Commitment × Bytes) : (K.Kit → Sealed) × (K.Kit → Bytes) := let made kit := cut (headLength (K.part kit)) (made kit); ((made · |>.1), (made · |>.2))
def linkAt (posts : Posts K) (kit : K.Kit) := linkOf (K.modes kit) (K.part kit) [{ CodeToy.Argument.noFiles with weights := posts.1.2.1, safeguardWeights := (posts.2 kit).2.1 }]
def linkOfAll (posts : Posts K) : (K.Kit → Bytes × Bytes) × (K.Kit → Bytes × Bytes) := ((linkAt posts · |>.1), (linkAt posts · |>.2))
variable {Key : Type} (key : Key → K.Place × ℕ)
/-- **The argument.** Keys, openings and verifiers are those of kits; all kits get the one head of the weights. -/
def argument : Argument 256 Key K.Model K.Safeguards Request :=
  { Kits.argument provider.idle key with
    ModelState := K.Model × provider.Randomness
    State := provider.State
    commitModel _ model := ruled do
      let randomness ← provider.sample
      let made := sealedModel (← (provider.releaseModel model randomness).asExperimentStep)
      pure (made.1, made.2, model, randomness)
    commitSafeguards := fun _ (model, randomness) safeguards => ruled do
      let made := sealedSafeguards (← each fun kit => (provider.releaseSafeguard safeguards randomness kit).asExperimentStep)
      pure (made.1, made.2, ⟨model, safeguards, randomness, ← (provider.begin model safeguards randomness).asExperimentStep, 0, 0⟩)
    modelCoins st := provider.modelCoins st.1 st.2
    safeguardsCoins st := provider.safeguardCoins st.safeguards st.randomness
    prove := fun named st request => ruled do
      let service := provider.service st.model st.safeguards
      let (file, package, state) ← service.batch st.state named.1 [alone named.2 request]
      let (bitCheck, state) ← if request.bits.isSome then service.part state st.batches () else pure (none, state)
      pure (proofOf file.1 (package 0).2 bitCheck, { st with state, batches := st.batches + 1 }) }
/-- **Links.** One turn renews the copy of the weights and those of all safeguards. -/
def linking : Linking (argument provider key) :=
  { Kits.linking provider.idle key with
    renew _ st := ruled do
      let (posts, state) ← (provider.service st.model st.safeguards).link st.state (st.links + 1)
      pure ((linkOfAll posts).1, (linkOfAll posts).2, { st with state, links := st.links + 1 }) }
abbrev Inner (K : Kits) := ServiceSimulator (linked K) (Option (List Bool × List ℕ)) (Option (List ℕ))
def noPosts : Posts K := ((default, [], []), fun _ => (default, [], []))
/-- **The simulator** runs that of the service, on batches that hold one request, in the first slot, and counts its turns. It repeats its first answer to a repeated query. -/
def simulator (inner : Inner K) (count : ℕ) : (linking provider key).Simulator Unit where
  State := inner.State × QueryLog × ℕ
  start := (inner.start count).map fun (commitment, posts, state) =>
    some (((((), ()), fun name => (key name, key name)), sealedModel (commitment, posts.1.2.1), sealedSafeguards fun kit => ((posts.2 kit).1, (posts.2 kit).2.1)), state, [], 0)
  answer := fun (state, log, turns) input => (inner.query state input).map fun (answer, state) =>
    let answer := (ProofService.firstAnswer log input).getD answer
    (answer, state, log ++ [(input, answer)], turns)
  prove := fun (state, log, turns) (name, request) _ => do
    let (file, package, state) ← inner.batch state (some (key name).1) [alone (key name).2 request] (some ([true], [0]))
    let (bitCheck, state) ← if request.bits.isSome then inner.part state turns () (some request.bits.toList) else pure (none, state)
    pure (proofOf ((file.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) ((package 0).bind (·.2)) bitCheck, state, log, turns + 1)
  renew := fun (state, log, turns) => (inner.batch state none [] none).map fun (file, _, state) => (linkOfAll ((file.bind Sum.getRight?).getD noPosts), state, log, turns + 1)
/-- The start of the service is the releases on one draw. -/
def Starts : Prop := ∀ model safeguards hash,
  ((provider.service model safeguards).start.run hash).map (fun (commitment, posts, state) => ((commitment, posts.1.2.1), fun kit => ((posts.2 kit).1, (posts.2 kit).2.1), state)) =
  (provider.sample.run hash).map fun drawn => ((provider.releaseModel model drawn).evaluate hash, fun kit => (provider.releaseSafeguard safeguards drawn kit).evaluate hash, (provider.begin model safeguards drawn).evaluate hash)
abbrev running (budget : LinkBudget) (model : K.Model) (safeguards : K.Safeguards) := ((provider.service model safeguards).within budget).underRule endRule
end KL.Keyed.Many
