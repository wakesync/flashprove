-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRootSystem.lean: kits under one root, for a verifier that pins the root's digest and those of the safeguards, and reads one kit and its twin. After KL/KeyedOnceRootSystem and KL/KeyedGOwnSteps. Definitions. -/
import KL.KeyedGPins
import KL.KeyedGOwnScheme
import KL.KeyedOnceRootGrove
noncomputable section
namespace KL.Keyed
namespace Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm)
open scoped ENNReal Classical
open Outers.Own (modelDigest masterDigest eachGiven modelOf safeguardOf checkModelAt checkSafeguardAt)
local notation "Det" => DeterministicOracleAlgorithm
namespace Root
variable {K : Kits} (R : K.Root) {Y : K.Outers} (compare : Twinned Y)

/-! ## The game on digests -/

/-- A kit's digest of the weights, and all that klo reads for its twin, with tag and seal. -/
abbrev Tie (Y : K.Outers) : Type := Commitment × Bond.Given × Y.Tag × Bytes
/-- At the root's digest and that of the kit's safeguard. The twin ties a digest to the root, a one-time file of the weights passes under it, and the root gives no rows;
or the safeguard's file passes and nothing is extracted; or twin and client's check pass, and output or read verdict is wrong for the root's rows. All seals are the cheater's, and are checked. -/
def WrongAt (takes : ∀ _ : K.Kit, (Bool → Paths.Indexed Y.Tag) → Check Unit) (rows : Commitment → QueryLog → Option R.Rows) (e' : ∀ kit, Commitment → QueryLog → Option (K.Safeguard kit))
    (Valid : ∀ kit, Y.Mode kit → R.Rows → List Token → List Token → Prop) (IsVerdict : ∀ kit, Y.Mode kit → R.Rows → K.Safeguard kit → List Token → List Token → ℕ → Prop)
    (h : Hash) (kit : K.Kit) (c : Commitment × Commitment) (log : QueryLog) (tie : Tie Y) : Y.Brought kit → Prop
  | .inl (seals, false, file) => (compare kit c.1 tie.1 tie.2).evaluate h = true ∧
      (Check.at h (takes kit seals) = some () ∧ Check.at h (Paths.Once.perhaps ((Y.outer kit).keys seals).1 (K.modes kit).model (K.modes kit).randomString tie.1 (some file)) = some ()) ∧ rows c.1 log = none
  | .inl (seals, true, file) => (Check.at h (takes kit seals) = some () ∧ Check.at h (Paths.Once.perhaps ((Y.outer kit).keys seals).2 (K.part kit) (K.modes kit).randomString c.2 (some file)) = some ()) ∧ e' kit c.2 log = none
  | .inr (prompt, output, π, evidence) => (compare kit c.1 tie.1 tie.2).evaluate h = true ∧ (π.2.2.1.safeguardCommitment = c.2 ∧ Check.at h ((Y.outer kit).check false tie.1 prompt output π) = some ()) ∧
      ¬∃ r ∈ rows c.1 log, ∃ g ∈ e' kit c.2 log, Valid kit π.1.1 r prompt output ∧ ∀ v ∈ Outers.readAt h (tie.1, c.2) π evidence, IsVerdict kit π.1.1 r g prompt output v

/-! ## The steps -/

/-- **The key of one kit's verifier**: that of KL/KeyedGOwnSteps, and tag and seal for the twin. -/
abbrev OwnKey (Y : K.Outers) : Type := Outers.Own.VerifierKey Y × Y.Tag × Bytes
/-- A kit's digest of the weights, its whole one-time file, and all that klo reads for the twin. For a safeguard the file alone is read. -/
structure KitFiles where
  digest : Commitment
  file : Bytes
  bond : Bond.Given
/-- The twin ties the brought digest to the root, and the kit's one-time file passes under that digest. -/
def checkPart (kit : K.Kit) (key : Option (Paths.Once (K.modes kit).Name)) (stamp : Y.Tag × Bytes) (root : List Commitment) (x : KitFiles) : Check Unit := do
  guard ((← compare kit (modelDigest root) x.digest (x.bond, stamp)) = true)
  checkModelAt kit key [x.digest] x.file
/-- **Step 7** reads the files of the key's kit and its twin alone. The twin passes; then link, if any, one-time files and request pass under the brought digest and the pinned digest of the kit's safeguard. -/
def checkOwn (vk : OwnKey Y) (root masters : List Commitment) (x : KitFiles × Bytes) (link : Option Keyed.Proof.Sound.Link) (request : Request) (proof : Keyed.Proof) : Check Unit := do
  let kit := vk.1.1.1.1.1
  guard ((← compare kit (modelDigest root) x.1.digest (x.1.bond, vk.2)) = true)
  link.elim (pure ()) fun l => Once.checkLinks (K.part kit) vk.1.2 (x.1.digest, []) (masterDigest masters (K.guardOf kit), []) l.1 l.2
  Outers.Own.checkAt vk.1 [x.1.digest] masters (link.map (·.1)) request ((x.1.file, x.2), proof)
/-- **Step 7 under seals that the provider brings**: a tag, the bytes of klv seal, which pack the seals of batch and commit proofs, and tag and seal for the twin. All are checked; the twin checks its own. -/
def checkUnderSeals (named : Y.seals.Place × ℕ) (seals : (Y.Tag × Bytes) × Y.Tag × Bytes) (root masters : List Commitment) (x : KitFiles × Bytes) (link : Option Keyed.Proof.Sound.Link) (request : Request) (proof : Keyed.Proof) : Check Unit := do
  let Z := Y.outer named.1.1; let mode := named.1.2; let own := Z.own mode seals.1.2
  Z.inner.take (mode, seals.1.1) own
  Z.take mode seals.1.2
  checkOwn compare (⟨(named, seals.1.1, own), Z.once mode seals.1.2⟩, seals.2) root masters x link request proof
/-- A kit's part of the model's files. -/
def partOf (model : Told K × Shown K) (kit : K.Kit) : KitFiles := ⟨(model.1.2 kit).1, (model.1.2 kit).2 ++ model.2.2 kit, R.given model.1 model.2 kit⟩
variable {R} (P : R.Providers Y.Made) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
/-- **The pins** over the argument of KL/KeyedOnceRootSystem. The model's commitment is the root's digest, and that of the safeguards a digest for each master. In step 5 some kit's files are given, and all given ones pass. -/
def pins : Pins (ahead compare P key index).linking where
  Pinned := List Commitment
  CommitProof := K.Kit → Option KitFiles
  VerifierKey := OwnKey Y
  Brought := KitFiles × Bytes
  Link := Keyed.Proof.Sound.Link
  ofModel told := [told.1.1]
  ofSafeguards told := .ofFn fun master => (told.2 (K.keeper master)).1
  asModel root := ((modelDigest root, []), default)
  asSafeguards masters := (noRoot, fun kit => (masterDigest masters (K.guardOf kit), []))
  showModel model kit := some (R.partOf model kit)
  showSafeguards safeguards kit := some (R.partOf safeguards kit)
  checkModel ck root parts := eachGiven parts fun kit => checkPart compare kit (ck.2.1 kit) (ck.2.2 kit) root
  checkSafeguards ck masters parts := eachGiven parts fun kit x => checkSafeguardAt kit (ck.2 kit) masters x.file
  key keys name := let vk := (keys.2 name).2; let kit := vk.1.1.1; (⟨vk, keys.1.1.2.1 kit, keys.1.2.2 kit⟩, keys.1.1.2.2 kit)
  brought name files := let kit := (key name).1.1; (R.partOf files.1 kit, (R.partOf files.2 kit).file)
  link vk link := let kit := vk.1.1.1.1.1; (link.1 kit, link.2 kit)
  check := checkOwn compare
/-- Argument, links, extractor and simulator. -/
def namedPinned (rows : Commitment → QueryLog → Option R.Rows) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : R.Inner) (count : ℕ) :
    CommitAndProve.Preprocessing.Named 256 Key R.Rows K.Safeguards Request Unit := let O := pins compare P key index
  ⟨O.argument, O.linking, ⟨fun _ root => rows (modelDigest root), fun _ masters => safeguards (masterDigest masters)⟩, O.simulator (namedOnce compare P key index rows safeguards inner count).simulator⟩
end Root
end Kits
namespace Tree
open KL.Final FlashProve FlashProve.Compiler VerifiableInference
variable (T : Tree)
/-- **What a cheater wins**, at the digests of the root and of the masters, with one kit's digest, twin and files. "Right" means right at all weights of the kit with the tensors of the root's rows. -/
def WrongOnDigests (h : Hash) (c : Commitment × (Fin T.guards → Commitment)) (log : QueryLog) (x : Σ kit, Kits.Root.Tie (Beside.outers T.beside) × (Beside.outers T.beside).Brought kit) : Prop :=
  T.rooted.WrongAt (Y := Beside.outers T.beside) T.under.twinOnce (Beside.onceTakes T.beside) T.extractor (T.beside.sets · |>.safeguardExtractor)
    (fun kit places rows prompt output => ∀ w, T.under.Of kit rows.1.1 w → ((T.beside.sets kit).setup places.1).ValidOutput (Rooms.Weights.at w places.1) prompt output)
    (fun kit places rows s prompt output v => ∀ w, T.under.Of kit rows.1.1 w → ((T.beside.sets kit).setup places.1).IsVerdict (Rooms.Weights.at w places.1) (Rooms.Safeguard.at s places.1) prompt output v)
    h x.1 (c.1, c.2 (T.guardOf x.1)) log x.2.1 x.2.2
variable {T}
/-- **The argument**, with links, extractor and simulator. -/
def pinned [Lifetime] {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) (rule : T.Rule) (standIn : T.ring.circle.Secrets) : CommitAndProve.Preprocessing.Named 256 Key T.Model (Beside.Safeguards T.beside) Request Unit :=
  Kits.Root.namedPinned (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce rule.providers key (Beside.index T.beside (Beside.roomOf key)) T.extractor (Beside.someSafeguards T.beside) (Ring.onceInner standIn) Lifetime.turns
end Tree
end KL.Keyed
