-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsIndexed.lean: the steps of KL/KeyedKitsSystem with an indexer that commits to the index of each room. The verifier key holds the seal, and step 7 opens the index under it; no size is stated. After KL/PathsScheme. Definitions. -/
import KL.KeyedKitsBeside
import KL.PathsSchemeRooms
import KL.FinalKeyedKitsRoutine
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing (Argument Linking Relation)
open scoped ENNReal Classical
namespace Kits
/-- Kits whose modes are a mode and a tag, with their seals. -/
structure Seals (K : Kits) where
  Mode : K.Kit → Type
  Tag : Type
  place : ∀ kit, Mode kit × Tag → K.Mode kit
  sealing : ∀ kit, Sealing (Indexed.paired (K.modes kit) (place kit))
namespace Seals
variable {K : Kits} (X : K.Seals)
abbrev Place : Type := Σ kit, X.Mode kit
abbrev Heads (K : Kits) : Type := (K.Kit → Sealed) × (K.Kit → Sealed)
/-- **Step 7** at the kit of the key, on that kit's heads and under the key's seal. -/
def checkAt (vk : (X.Place × ℕ) × X.Tag × Bytes) (model safeguard : K.Kit → Sealed) (request : Request) (proof : Proof) : Check Unit := let kit := vk.1.1.1
  Indexed.checkRequest (X.sealing kit) (K.part kit) (K.Fits kit) (vk.1.1.2, vk.2.1) vk.2.2 vk.1.2 (model kit) (safeguard kit) request proof
/-- What the prover adds: the openings of the index. -/
def pasted (place : X.Place) (made : Paths.Indexed X.Tag) (heads : Heads K) (proof : Proof) : DeterministicOracleAlgorithm Proof :=
  Indexed.pasted (X.sealing place.1) (K.part place.1) place.2 made (heads.1 place.1) (heads.2 place.1) proof
def onLink (heads : Heads K) (link : K.Kit → Bytes × Bytes) : Heads K := (fun kit => ((heads.1 kit).1, (link kit).1), fun kit => ((heads.2 kit).1, (link kit).2))
variable (provider : K.Provider) {Key : Type} (key : Key → X.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag))
/-- The keys of the argument whose verifier holds the index. They name a tag. -/
abbrev names (name : Key × X.Tag) : K.Place × ℕ := (⟨(key name.1).1.1, X.place _ ((key name.1).1.2, name.2)⟩, (key name.1).2)
/-- Index and tree go to the prover, seal and tag to the verifier. Commitments and commit proofs are those of Kits.argument. The provider also notes the heads in use. -/
def argumentBy (rule : HashRule) : Argument 256 Key K.Model K.Safeguards Request := let A := Kits.argument provider (X.names key)
  { A with
    ProverKey := (X.Place × ℕ) × Paths.Indexed X.Tag
    VerifierKey := (X.Place × ℕ) × X.Tag × Bytes
    ModelState := (K.Kit → Sealed) × A.ModelState
    State := Heads K × A.State
    index := (Indexed.reading rule index).bind fun made => .pure (some (((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)))
    commitModel := fun _ model => (A.commitModel () model).bind fun out => .pure (out.1, out.2.1, out.1, out.2.2)
    commitSafeguards := fun _ st safeguards => (A.commitSafeguards () st.2 safeguards).bind fun out => .pure (out.1, out.2.1, (st.1, out.1), out.2.2)
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st request => (A.prove (⟨pk.1.1.1, X.place _ (pk.1.1.2, pk.2.tag)⟩, pk.1.2) st.2 request).bind fun out =>
      (Indexed.reading rule (X.pasted pk.1.1 pk.2 st.1 out.1)).bind fun proof => .pure (proof, st.1, out.2)
    verify := fun vk model safeguard request proof => decides (X.checkAt vk model safeguard request proof) }
/-- Links are those of Kits.linking. They read no index. -/
def linkingBy (rule : HashRule) : Linking (X.argumentBy provider key index rule) := let L := Kits.linking provider (X.names key)
  { Link := K.Kit → Bytes × Bytes
    LinkProof := K.Kit → Bytes × Bytes
    renew := fun _ st => (L.renew ((), ()) st.2).bind fun out => .pure (out.1, out.2.1, onLink st.1 out.1, out.2.2)
    verifyLink := L.verifyLink
    verifyOn := fun vk model safeguard link request proof => let now := onLink (model, safeguard) link; decides (X.checkAt vk now.1 now.2 request proof) }
/-- **The argument and its links.** All honest steps read the hash function through the rule that ends a search for work. -/
abbrev argument := X.argumentBy provider key index endRule
abbrev linking := X.linkingBy provider key index endRule
/-- It reads the digests, and the queries of indexer and committer. -/
def extractor (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) :
    CommitAndProve.Preprocessing.Extractor (X.argument provider key index) := ⟨fun _ sealed => model (sealed 0).1, fun _ sealed => safeguards fun master => (sealed (K.keeper master)).1⟩
open CommitAndProve.Preprocessing.Wrap (on) in
/-- **The simulator** runs that of Kits.argument, and runs indexer and pasting on its answers. -/
def simulator {rule} (S : (Kits.linking provider (X.names key)).Simulator Unit) : (X.linkingBy provider key index rule).Simulator Unit where
  State := (Key → Paths.Indexed X.Tag) × Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, request) _ => (S.prove st ((name, (made name).tag), request) ()).bind fun out =>
    (on S.answer (X.pasted (key name).1 (made name) heads out.1) out.2).map fun (proof, _, st) => (proof, made, heads, st)
  renew := fun (made, heads, st) => (S.renew st).map fun out => (out.1, made, onLink heads out.1.1, out.2)
end Seals
end Kits

/-! ## The kits of KL/FinalKits -/

namespace Beside
open KL.Klv KL.Final
open RandomizedOracleAlgorithm (each)
variable (J : Final.Beside)
/-- The same kits, whose batches hash the tag of an index. -/
def tagged : Kits := { kits J with
  Mode kit := J.Tagged kit, modes kit := Indexed.Rooms.modes (J.sets kit), part kit := ((J.sets kit).setup 0).safeguardPart, Fits kit mode := ((J.sets kit).setup mode.1).WellFormed }
def seals : (tagged J).Seals := ⟨fun kit => (J.sets kit).Places, Tag, fun kit => Indexed.Rooms.place (J.sets kit), fun kit => (J.sets kit).sealing⟩
def untagged (place : (tagged J).Place) : (kits J).Place := ⟨place.1, place.2.1, place.2.2.1⟩
/-- The relation of KL/KeyedKitsBeside. It doesn't read the tag. -/
def taggedRelation {Key : Type} (key : Key → (tagged J).Place × ℕ) : Relation Key J.Weights (Safeguards J) Request Unit :=
  Keyed.relation key (Valid J <| untagged J ·) (IsVerdict J <| untagged J ·) (Admits J <| untagged J ·)
/-- **The indexer** makes one index for each room of each kit. -/
def index {Key : Type} (room : Key → Σ kit, (J.sets kit).Room) : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag) := do
  let made ← (List.finRange _).mapM fun kit => Indexed.Rooms.index (J.sets kit) (Key := ℕ) (.ofNat _)
  pure fun name => made.getD (room name).1 (fun _ => ⟨someTag, [], fun _ => [], ⟨[], fun _ => []⟩⟩) (room name).2
variable {J} (rule : Rule J)
/-- As Rule.at, but each batch hashes the tag of its key. -/
def Rule.taggedAt (kit) : Keyed.Provider (J.Tagged kit) J.Weights (Safeguards J) (Indexed.Rooms.modes (J.sets kit)).model.Randomness ((J.sets kit).setup 0).safeguardPart.Randomness :=
  let staff := (J.site kit).provider.toStaff
  .ofHonest (T := staff.tagged.dressedTypes) (protocol := staff.tagged.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts)
    (fun weights safeguards => Cards.Rooms.honestSide (rule.routines weights safeguards kit).tagged staff.someTagged (weights.1 kit, safeguards.1 kit))
    (fun weights safeguards => Cards.Rooms.renewals (rule.routines weights safeguards kit).tagged staff.links staff.someTagged (weights.1 kit, safeguards.1 kit)) (fun weights safeguards => (weights.1 kit, safeguards.1 kit))
    (withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) staff.someTagged (fun weights => Rooms.modelProver staff (rule.model weights kit) (weights.1 kit)) ((J.sets kit).setup 0).safeguardPart rfl
end Beside
end KL.Keyed
