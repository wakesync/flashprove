-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchRoot.lean: batches over the steps of KL/KeyedRootByKit: kits under a pinned root, a verifier of one kit's files and twin, links by kit. Score and bits stand in the request. No line-up is named. Definitions.
Keys and verifiers are those of KL/KeyedRootByKit at the number 0; step 7 puts the request's score in its place. -/
import KL.ArchBatchKits
import KL.KeyedRootKeys
noncomputable section
namespace KL.Keyed.InBatches.Rooted
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm BatchOf)
open CommitAndProve.Preprocessing (Argument Linking LinkingByKey Batching BatchedByKey)
open CommitAndProve.Preprocessing.Wrap (on)
open Keyed.Kits (Seals Outers)
open Keyed.Kits.Root (Told Shown KitFiles Twinned noRoot noTwins)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Keyed.Kits} {R : K.Root} {Key : Type}
variable (R) in
/-- **The prover's steps**, on any state, before the openings of indexes are added. -/
structure Steps where
  (ModelState State : Type)
  commitModel : R.Rows → OracleAlgorithm 256 (Told K × Shown K × ModelState)
  commitSafeguards : ModelState → K.Safeguards → OracleAlgorithm 256 (Told K × Shown K × State)
  modelCoins : ModelState → R.Coins
  safeguardsCoins : State → K.SafeguardCoins
  prove : K.Place → State → List Asked → OracleAlgorithm 256 ((Shared × (ℕ → Own)) × State)
  renew : K.Kit → ℕ → State → OracleAlgorithm 256 ((Bytes × Bytes) × (Bytes × Bytes) × State)
/-- Those of a provider, with fresh draws. -/
def Steps.of (P : R.Provider) : Steps R := let A := Keyed.Kits.Root.argument P (Kits.zero id)
  ⟨A.ModelState, A.State, A.commitModel (), A.commitSafeguards (), A.modelCoins, A.safeguardsCoins, fun place => (Kits.directBatches P.kits id).prove (place, 0), (Keyed.Kits.byKit P.kits (Kits.zero id)).renew ((), ())⟩
/-- A request alone is a batch of one. -/
def alone {St Sh Pf : Type} (proof : Sh → Own → Pf) (step : List Asked → OracleAlgorithm 256 ((Sh × (ℕ → Own)) × St)) (asked : Asked) : OracleAlgorithm 256 (Pf × St) :=
  (step [asked]).bind fun out => .pure (proof out.1.1 (out.1.2 0), out.2)
variable (T : Steps R) (P : R.Provider)

/-! ## The verifier holds the index -/

section
variable (key : Key → K.Place)
def direct : Argument 256 Key R.Rows K.Safeguards Asked := let A := Keyed.Kits.Root.argument P (Kits.zero key)
  { A with
    ModelState := T.ModelState, State := T.State, commitModel := fun _ => T.commitModel, commitSafeguards := fun _ => T.commitSafeguards, modelCoins := T.modelCoins, safeguardsCoins := T.safeguardsCoins
    prove := fun pk st => alone proofFor (T.prove pk.1 st)
    verify := fun vk model safeguard asked => A.verify (vk.1, asked.score) model safeguard asked.request }
def directLinks : LinkingByKey (direct T P key) K.Kit := let L := Keyed.Kits.Root.byKit P (Kits.zero key)
  ⟨Bytes × Bytes, Bytes × Bytes, fun _ => T.renew, L.verifyLink, fun vk model safeguard link asked => L.verifyOn (vk.1, asked.score) model safeguard link asked.request⟩
def directBatches : Batching (direct T P key) := ⟨Shared, Own, fun pk => T.prove pk.1, proofFor, placeOf⟩
/-- **The simulator** is that of the kits, on a service that also shows root and twins at its start. -/
def directSimulator (inner : R.BySlot) (count : ℕ) : ((directBatches T P key).linkingByKey (directLinks T P key)).Simulator Unit := let S := Kits.directSimulator P.kits key inner.without count
  { State := S.State
    start := (inner.start count).map fun (_, published, state) => let one kit := (published.1 kit).2.headD CodeToy.Argument.noFiles
      let model kit := cut (headLength (K.modes kit).model) ((published.1 kit).1, (one kit).weights); let safeguard kit := cut (headLength (K.part kit)) ((one kit).safeguardCommitment, (one kit).safeguardWeights)
      let root := R.laid published.2 fun kit => (one kit).names
      some (((((), ()), fun name => (Kits.zero key name, Kits.zero key name)), ((root.1, (model · |>.1)), root.2, (model · |>.2)), (noRoot, (safeguard · |>.1)), noTwins, (safeguard · |>.2)), state, [], 0)
    answer := S.answer
    prove := S.prove
    renew := S.renew }
end

/-! ## The indexer commits to the index of each room -/

section
variable (X : K.Seals) (key : Key → X.Place) (index : Det (Key → Paths.Indexed X.Tag)) (rule : HashRule)
/-- The openings of the index go into the shared part. -/
def sealedStep (pk : (X.Place × ℕ) × Paths.Indexed X.Tag) (st : Seals.Heads K × T.State) (requests : List Asked) : OracleAlgorithm 256 ((Shared × (ℕ → Own)) × Seals.Heads K × T.State) :=
  (T.prove ⟨pk.1.1.1, X.place _ (pk.1.1.2, pk.2.tag)⟩ st.2 requests).bind fun out => (Indexed.reading rule (Kits.pasted X pk.1.1 pk.2 st.1 out.1.1)).bind fun shared => .pure ((shared, out.1.2), st.1, out.2)
def sealed : Argument 256 Key R.Rows K.Safeguards Asked := let A := Keyed.Kits.Root.sealedBy P X (Kits.zero key) index rule
  { A with
    ModelState := (K.Kit → Sealed) × T.ModelState
    State := Seals.Heads K × T.State
    commitModel := fun _ rows => (T.commitModel rows).bind fun out => .pure (out.1, out.2.1, out.1.2, out.2.2)
    commitSafeguards := fun _ st safeguards => (T.commitSafeguards st.2 safeguards).bind fun out => .pure (out.1, out.2.1, (st.1, out.1.2), out.2.2)
    modelCoins := fun st => T.modelCoins st.2
    safeguardsCoins := fun st => T.safeguardsCoins st.2
    prove := fun pk st => alone proofFor (sealedStep T X rule pk st)
    verify := fun vk model safeguard asked => A.verify ((vk.1.1, asked.score), vk.2) model safeguard asked.request }
def sealedLinks : LinkingByKey (sealed T P X key index rule) K.Kit := let L := Keyed.Kits.Root.sealedByKit P X (Kits.zero key) index rule
  ⟨Bytes × Bytes, Bytes × Bytes, fun _ kit earlier st => (T.renew kit earlier st.2).bind fun out => .pure (out.1, out.2.1, Seals.onLinkAt st.1 kit out.1, out.2.2), L.verifyLink,
    fun vk model safeguard link asked => L.verifyOn ((vk.1.1, asked.score), vk.2) model safeguard link asked.request⟩
def sealedBatches : Batching (sealed T P X key index rule) := ⟨Shared, Own, sealedStep T X rule, proofFor, placeOf⟩
variable {rule} in
def sealedSimulator (S : ((directBatches T P (Kits.tagged X key)).linkingByKey (directLinks T P (Kits.tagged X key))).Simulator Unit) :
    ((sealedBatches T P X key index rule).linkingByKey (sealedLinks T P X key index rule)).Simulator Unit where
  State := (Key → Paths.Indexed X.Tag) × Seals.Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((Kits.zero key name, made name), Kits.zero key name, (made name).tag, (made name).sealed)), files), made, (files.1.1.2, files.2.1.2), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, batch) _ => (S.prove st ((name, (made name).tag), batch) ()).bind fun out =>
    (on S.answer (Kits.pasted X (key name) (made name) heads out.1.1) out.2).map fun (shared, _, st) => ((shared, out.1.2), made, heads, st)
  renew := fun kit (made, heads, st) => (S.renew kit st).map fun out => (out.1, made, Seals.onLinkAt heads kit out.1.1, out.2)
end

/-! ## A key for each commitment, and pins -/

omit P
variable {Y : K.Outers} (compare : Twinned Y) (P : R.Providers Y.Made) (key : Key → Y.seals.Place) (index : Det (Key → Paths.Indexed Y.Tag))
abbrev belowBatches := sealedBatches T (P.behind Y.make) Y.seals key index endRule
/-- The commit keys of Root.ahead, over batches. Links of all kits at once aren't made. -/
def ahead : CommitKeys (A := (belowBatches T P key index).argument) ⟨Unit, Unit, fun _ st => .pure ((), (), st), fun _ _ _ _ _ => .pure false, fun _ _ _ _ _ _ => .pure false⟩ := let O := Keyed.Kits.Root.ahead compare P (Kits.zero key) index
  ⟨O.ModelKey, O.SafeguardsKey, O.index, O.pasteModel, O.pasteSafeguards, O.checkModel, O.checkSafeguards, fun _ _ _ _ _ => failure⟩
abbrev aheadLinks := (ahead T compare P key index).byKey ((belowBatches T P key index).linkingByKey (sealedLinks T _ Y.seals key index endRule)) Keyed.Kits.Root.checkLinkAt
def aheadSimulator (inner : R.BySlot) (count : ℕ) : (aheadLinks T compare P key index).Simulator Unit :=
  (ahead T compare P key index).simulatorByKey Keyed.Kits.Root.checkLinkAt (sealedSimulator T _ Y.seals key index (directSimulator T _ _ inner count))
abbrev pins := Keyed.Kits.Root.pins compare P (Kits.zero key) index
abbrev Published (K : Keyed.Kits) : Type := (Told K × Shown K) × Told K × Shown K
/-- The shared part also holds the files of the key's kit and its twin. -/
def ownStep (pk : Key × (Y.seals.Place × ℕ) × Paths.Indexed Y.Tag) (st : Published K × Seals.Heads K × T.State) (requests : List Asked) : OracleAlgorithm 256 ((((KitFiles × Bytes) × Shared) × (ℕ → Own)) × Published K × Seals.Heads K × T.State) :=
  (sealedStep T Y.seals endRule pk.2 st.2 requests).bind fun out => .pure ((((pins compare P key index).brought pk.1 st.1, out.1.1), out.1.2), st.1, out.2)
def ownProof (shared : (KitFiles × Bytes) × Shared) (mine : Own) : (KitFiles × Bytes) × Keyed.Proof := (shared.1, proofFor shared.2 mine)
def scored (vk : Keyed.Kits.Root.OwnKey Y) (score : ℕ) : Keyed.Kits.Root.OwnKey Y := (⟨((vk.1.1.1.1, score), vk.1.1.2), vk.1.2⟩, vk.2)
/-- **The argument**: keys, openings and verifiers of the pinned argument, with the score from the request. -/
def own : Argument 256 Key R.Rows K.Safeguards Asked := let O := pins compare P key index; let A := (ahead T compare P key index).argument
  { O.argument with
    ModelState := (Told K × Shown K) × A.ModelState
    State := Published K × A.State
    commitModel := fun key rows => (A.commitModel key rows).bind fun out => .pure (O.ofModel out.1, O.showModel (out.1, out.2.1), (out.1, out.2.1), out.2.2)
    commitSafeguards := fun key st safeguards => (A.commitSafeguards key st.2 safeguards).bind fun out => .pure (O.ofSafeguards out.1, O.showSafeguards (out.1, out.2.1), (st.1, out.1, out.2.1), out.2.2)
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st => alone ownProof (ownStep T compare P key index pk st)
    verify := fun vk c c' asked => O.argument.verify (scored vk asked.score) c c' asked.request }
/-- **Links** aren't checked apart: step 7 checks the link that a proof stands on. -/
def ownLinks : LinkingByKey (own T compare P key index) K.Kit where
  Link := Keyed.Proof.Sound.Link
  LinkProof := Unit
  renew keys kit earlier st := ((aheadLinks T compare P key index).renew keys kit earlier st.2).bind fun out => .pure ((out.1, out.2.1), (), st.1, out.2.2)
  verifyLink _ _ _ _ _ _ := .pure true
  verifyOn vk c c' link asked proof := decides (Keyed.Kits.Root.checkOwn compare (scored vk asked.score) c c' proof.1 (some link) asked.request proof.2)
def ownBatches : Batching (own T compare P key index) := ⟨(KitFiles × Bytes) × Shared, Own, ownStep T compare P key index, ownProof, placeOf⟩
def ownSimulator (S : (aheadLinks T compare P key index).Simulator Unit) : ((ownBatches T compare P key index).linkingByKey (ownLinks T compare P key index)).Simulator Unit := let O := pins compare P key index
  { State := Published K × S.State
    start := S.start.map (Option.map fun a => ((O.keys a.1.1, O.published a.1.2), a.1.2, a.2))
    answer := fun st input => (S.answer st.2 input).map fun out => (out.1, st.1, out.2)
    prove := fun st x shown => (S.prove st.2 x shown).map fun out => (((O.brought x.1 st.1, out.1.1), out.1.2), st.1, out.2)
    renew := fun kit st => (S.renew kit st.2).map fun out => ((out.1, ()), st.1, out.2) }
/-- **The argument with links by kit and batches, extractor and simulator.** -/
def batched (rows : Commitment → QueryLog → Option R.Rows) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : R.BySlot) (count : ℕ) : BatchedByKey 256 Key R.Rows K.Safeguards Asked Unit K.Kit :=
  ⟨own T compare P key index, ownLinks T compare P key index, ownBatches T compare P key index, ⟨fun _ root => rows (Outers.Own.modelDigest root), fun _ masters => safeguards (Outers.Own.masterDigest masters)⟩,
    ownSimulator T compare P key index (aheadSimulator T compare P key index inner count)⟩

/-! ## Two providers -/

variable {X : Type} {count : ℕ} (D : R.Several X count)
/-- It draws one of several. Root and twins are those of the one drawn. -/
def drawn : R.Providers X := ⟨fun x => .drawn (D.kits · x), D.weights, fun x model r => D.names r.1 x model r.2, fun x rows r => D.files r.1 x rows r.2⟩
/-- **All draws of commitments, root, twins, batches and links are hashed from one key schedule**, as in Several.fromKeys. -/
def Steps.fromKeys (first : Det X) (keys : KeyPlan K.Turn) : Steps R :=
  let U := D.fromKeys first keys ⟨fun _ _ => 0, fun _ _ _ => 0⟩ (fun _ _ _ _ _ => []) ((drawn D).behind first) (Kits.zero id)
  { ModelState := U.ModelState, State := U.State, commitModel := U.commitModel (), commitSafeguards := U.commitSafeguards (), modelCoins := U.modelCoins, safeguardsCoins := U.safeguardsCoins, renew := U.renew ((), ())
    prove := fun place ⟨x, i, st, held⟩ requests => let kit := place.1; let service := (D.kits i x).service st.model st.safeguards kit; let batch := requests.map Asked.client
      ruled <| (keys.derivation.derive (service.batch (st.state kit) place.2 batch) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, some place.2⟩, batch)) :: held.2)).bind fun y =>
        (service.part y.1.2.2 (st.batches kit) ()).bind fun z =>
          .done ((sharedOf y.1.1.1, ownAt requests y.1.2.1 z.1), ⟨x, i, { st with state := Function.update st.state kit z.2, batches := Function.update st.batches kit (st.batches kit + 1) }, y.2⟩) }
end KL.Keyed.InBatches.Rooted
