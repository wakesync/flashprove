-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsKeys.lean: the prover of KL/KeyedGRunKits with all draws hashed from keys that the kits share. Definitions; the statements are in KL/KeyedGRunKitsKeysTop. -/
import KL.KeyedGRunKits
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing
open RandomizedOracleAlgorithm (each)
local notation "Det" => DeterministicOracleAlgorithm
namespace Kits

/-! ## A prover with one state for all kits, under the verifiers of KL/KeyedGKitsSteps -/

/-- The prover's steps of Kits.argument and Kits.byKit, on any state. -/
structure Steps (K : Kits) where
  (ModelState State : Type)
  commitModel : K.Model → OracleAlgorithm 256 ((K.Kit → Sealed) × (K.Kit → Bytes) × ModelState)
  commitSafeguards : ModelState → K.Safeguards → OracleAlgorithm 256 ((K.Kit → Sealed) × (K.Kit → Bytes) × State)
  modelCoins : ModelState → K.ModelCoins
  safeguardsCoins : State → K.SafeguardCoins
  prove : K.Place × ℕ → State → Request → OracleAlgorithm 256 (Proof × State)
  renew : K.Kit → ℕ → State → OracleAlgorithm 256 ((Bytes × Bytes) × (Bytes × Bytes) × State)
namespace Steps
variable {K : Kits} (T : K.Steps) {Key : Type}
section
variable (P : K.Provider) (key : Key → K.Place × ℕ)
/-- Kits.argument with these steps. Of the provider nothing is left. -/
def argument : Argument 256 Key K.Model K.Safeguards Request :=
  { Kits.argument P key with
    ModelState := T.ModelState, State := T.State, commitModel := fun _ => T.commitModel, commitSafeguards := fun _ => T.commitSafeguards, modelCoins := T.modelCoins, safeguardsCoins := T.safeguardsCoins, prove := T.prove }
def byKit : LinkingByKey (T.argument P key) K.Kit := let L := Kits.byKit P key; ⟨Bytes × Bytes, Bytes × Bytes, fun _ => T.renew, L.verifyLink, L.verifyOn⟩
end
section
variable (X : K.Seals) (P : K.Provider) (key : Key → X.Place × ℕ) (index : Det (Key → Paths.Indexed X.Tag)) (rule : HashRule)
/-- Seals.argumentBy with these steps. -/
def sealed : Argument 256 Key K.Model K.Safeguards Request :=
  { X.argumentBy P key index rule with
    ModelState := (K.Kit → Sealed) × T.ModelState
    State := Seals.Heads K × T.State
    commitModel := fun _ model => (T.commitModel model).bind fun out => .pure (out.1, out.2.1, out.1, out.2.2)
    commitSafeguards := fun _ st safeguards => (T.commitSafeguards st.2 safeguards).bind fun out => .pure (out.1, out.2.1, (st.1, out.1), out.2.2)
    modelCoins := fun st => T.modelCoins st.2
    safeguardsCoins := fun st => T.safeguardsCoins st.2
    prove := fun pk st request => (T.prove (⟨pk.1.1.1, X.place _ (pk.1.1.2, pk.2.tag)⟩, pk.1.2) st.2 request).bind fun out =>
      (Indexed.reading rule (X.pasted pk.1.1 pk.2 st.1 out.1)).bind fun proof => .pure (proof, st.1, out.2) }
def sealedByKit : LinkingByKey (T.sealed X P key index rule) K.Kit := let L := X.byKit P key index rule
  ⟨Bytes × Bytes, Bytes × Bytes, fun _ kit earlier st => (T.renew kit earlier st.2).bind fun out => .pure (out.1, out.2.1, Seals.onLinkAt st.1 kit out.1, out.2.2), L.verifyLink, L.verifyOn⟩
end
variable (Y : K.Outers) (provider : Y.Made → K.Provider) (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
/-- The commit keys of Outers.ahead. Links of all kits at once aren't made. -/
def ahead : CommitKeys (A := T.sealed Y.seals (Y.serving provider) key index endRule) ⟨Unit, Unit, fun _ st => .pure ((), (), st), fun _ _ _ _ _ => .pure false, fun _ _ _ _ _ _ => .pure false⟩ := let O := Y.ahead provider key index
  ⟨O.ModelKey, O.SafeguardsKey, O.index, O.pasteModel, O.pasteSafeguards, O.checkModel, O.checkSafeguards, fun _ _ _ _ _ => failure⟩
/-- **Keys, verifiers, extractor and simulator are those given**, over Outers.ahead with links by kit; the prover's steps are these. -/
def named (E : Extractor (Y.ahead provider key index).argument) (S : ((Y.ahead provider key index).byKey (Y.seals.byKit (Y.serving provider) key index endRule) Y.checkLinkAt).Simulator Unit) :
    NamedByKey 256 Key K.Model K.Safeguards Request Unit K.Kit := let O := T.ahead Y provider key index
  ⟨O.argument, O.byKey (T.sealedByKit Y.seals _ key index endRule) Y.checkLinkAt, ⟨E.model, E.safeguards⟩, ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩⟩
end Steps

/-! ## Draws from keys -/

/-- What the key schedule is told at a turn: the secrets, the kit, and a batch with its mode and all its requests, or a link. -/
abbrev Turn (K : Kits) : Type := ((K.Model × K.Safeguards) × (Σ kit, Option (K.Mode kit)) × List ClientRequest) ⊕ Empty
/-- **All draws of commitments, batches and links, in all kits, are hashed from one key schedule**, and so is the draw of the provider. It hashes first, as Provider.behind; the slot is a fresh draw, as in Provider.seated. It keeps seeds, keys and notes beside the kits' states. -/
def Steps.fromKeys {K : Kits} {X : Type} {count : ℕ} (first : Det X) (p : Fin (count + 1) → X → K.Provider) (keys : KeyPlan K.Turn) (seating : Seating K.Place)
    (company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest) : K.Steps := let D := keys.derivation; let Held := List BitString × D.Notes
  { ModelState := K.Model × Σ x, (Σ i, (p i x).Randomness) × Held
    State := Σ x, Σ i, (p i x).State × Held
    commitModel model := ruled <| first.asExperimentStep.bind fun x => (D.derive (Provider.drawn (p · x)).sample [] []).bind fun y =>
      (each fun kit => ((p y.1.1 x).releaseModel model y.1.2 kit).asExperimentStep).bind fun made => let made kit := cut (headLength (K.modes kit).model) (made kit)
        .done ((made · |>.1), (made · |>.2), model, ⟨x, y⟩)
    commitSafeguards := fun (model, ⟨x, ⟨i, r⟩, held⟩) safeguards => ruled <|
      (each fun kit => ((p i x).releaseSafeguard model safeguards r kit).asExperimentStep).bind fun made => let made kit := cut (headLength (K.part kit)) (made kit)
        .done ((made · |>.1), (made · |>.2), ⟨x, i, ⟨model, safeguards, r, (p i x).begin model safeguards r, fun _ => 0, 0⟩, held⟩)
    modelCoins := fun (model, ⟨x, ⟨i, r⟩, _⟩) => (p i x).modelCoins model r
    safeguardsCoins := fun ⟨x, i, st, _⟩ => (p i x).safeguardCoins st.model st.safeguards st.randomness
    prove := fun (place, scoreClass) ⟨x, i, st, held⟩ request => let kit := place.1; let service := (p i x).service st.model st.safeguards kit; let a := alone scoreClass request
      ruled <| .sample (seating.bound place a) fun r => let slot := seating.slot place a r; let batch := company st.model st.safeguards place a r
        (D.derive (service.batch (st.state kit) place.2 batch) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, some place.2⟩, batch)) :: held.2)).bind fun y =>
          (if request.bits.isSome then service.part y.1.2.2 (st.batches kit) () else .done (none, y.1.2.2)).bind fun z =>
            .done (proofOf y.1.1.1 (y.1.2.1 slot).2 (z.1.map (slotPart (some slot))), ⟨x, i, { st with state := Function.update st.state kit z.2, batches := Function.update st.batches kit (st.batches kit + 1) }, y.2⟩)
    renew := fun kit earlier ⟨x, i, st, held⟩ => ruled <|
      (D.derive (((p i x).service st.model st.safeguards kit).link (st.state kit) (earlier + 1)) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, none⟩, [])) :: held.2)).bind fun y =>
        let link := linkOf (K.modes kit) (K.part kit) y.1.1
        .done (link.1, link.2, ⟨x, i, { st with state := Function.update st.state kit y.1.2 }, y.2⟩) }
end Kits

/-! ## Kits beside one another -/

namespace Beside
open KL.Klv KL.Final
variable {J : Final.Beside} {seating : Seating (kits J).Place} (run : Run J seating) (keys : KeyPlan (tagged J).Turn)
def Run.steps : (tagged J).Steps := .fromKeys J.making (fun i => (run.rules i).onceProvider) keys (seating.on (untagged J)) fun w s m => run.dealer.batch w s (untagged J m)
variable {Key : Type} (key : Key → (seals J).Place × ℕ) (standIn : J.StandIn) [Lifetime]
/-- Run.named, with its draws from keys. -/
def Run.fromKeys : NamedByKey 256 Key J.Weights (Safeguards J) Request Unit (Fin (J.last + 1)) := let X := run.named key standIn
  (run.steps keys).named (outers J) run.provider key (index J (roomOf key)) X.extractor X.simulator
end Beside

/-! ## The scheme -/

namespace AsRun.Kits.WithKeys
open KL.Klv KL.Final
open OwnCounts (Planner PublicParameters Par)
variable [Lifetime] {copies : ℕ}
variable (copies) in
abbrev KeyPlans : Type 1 := ∀ (pp : PublicParameters) (passes : pp.Passes copies), KeyPlan (Beside.tagged passes.beside).Turn
def keyed {pp : PublicParameters} (passes : pp.Passes copies) {seating : Seating pp.Place} (run : Beside.Run passes.beside seating) (keys : KeyPlan (Beside.tagged passes.beside).Turn) :
    NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit := run.fromKeys keys pp.key passes.standIn
end AsRun.Kits.WithKeys
end KL.Keyed
