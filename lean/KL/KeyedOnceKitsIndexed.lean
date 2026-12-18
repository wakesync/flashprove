-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsIndexed.lean: the steps of KL/KeyedKitsIndexed with a key for each commitment. A commit key holds, for each kit, the seal of the commit proof's index. After KL/OnceScheme. Definitions. -/
import KL.KeyedKitsIndexed
import KL.OnceScheme
noncomputable section
namespace KL.Keyed.Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
/-- The provider hashes first, and serves at the value that it finds. -/
def Provider.behind {K : Kits} {X : Type} (first : Det X) (provider : X → K.Provider) : K.Provider where
  service model safeguards kit := .behind first.asExperimentStep fun x => (provider x).service model safeguards kit
  Randomness := Σ x, (provider x).Randomness
  sample := first.asExperimentStep.bind fun x => (provider x).sample.bind fun drawn => .done ⟨x, drawn⟩
  releaseModel model r := (provider r.1).releaseModel model r.2
  releaseSafeguard model safeguards r := (provider r.1).releaseSafeguard model safeguards r.2
  begin model safeguards r kit := ⟨r.1, (provider r.1).begin model safeguards r.2 kit⟩
  modelCoins model r := (provider r.1).modelCoins model r.2
  safeguardCoins model safeguards r := (provider r.1).safeguardCoins model safeguards r.2
/-- Kits whose modes are a mode and a tag, with the verifiers that take batches and one-time files under keys. -/
structure Outers (K : Kits) where
  Mode : K.Kit → Type
  Tag : Type
  place : ∀ kit, Mode kit × Tag → K.Mode kit
  outer : ∀ kit, Outer (Indexed.paired (K.modes kit) (place kit))
namespace Outers
variable {K : Kits} (Y : K.Outers)
abbrev seals : K.Seals := ⟨Y.Mode, Y.Tag, Y.place, fun kit => (Y.outer kit).inner⟩
/-- The indexes of all commit proofs. -/
abbrev Made : Type := K.Kit → Bool → Paths.Indexed Y.Tag
def make : Det Y.Made := .each fun kit => (Y.outer kit).make
/-- **A commit key** has for each kit root and rounds under the seal of the commit program's index, if there is one, and tag and seal. It has no index. -/
abbrev CommitKey : Type := ∀ kit, Option (Paths.Once (K.modes kit).Name) × Y.Tag × Bytes
/-- What steps 5 and 7 read of it. -/
abbrev Held (K : Kits) : Type := ∀ kit, Option (Paths.Once (K.modes kit).Name)
def keysOf (made : Y.Made) : Y.CommitKey × Y.CommitKey := let at' kit guard := ((made kit guard).tag, (made kit guard).sealed)
  (fun kit => (((Y.outer kit).keys (made kit)).1, at' kit false), fun kit => (((Y.outer kit).keys (made kit)).2, at' kit true))
/-- **Step 5.** All kits name one digest, and the one-time file of each passes under its key. -/
def checkModel (keys : Held K) (sealed : K.Kit → Sealed) (proof : K.Kit → Bytes) : Check Unit := do
  guard (∀ kit, (sealed kit).1 = (sealed 0).1)
  K.forAll fun kit => Once.checkUnder (K.modes kit).model (K.modes kit).randomString (keys kit) (sealed kit) (proof kit)
def checkSafeguards (keys : Held K) (sealed : K.Kit → Sealed) (proof : K.Kit → Bytes) : Check Unit := do
  guard (∀ kit, (sealed kit).1 = (sealed (K.leader kit)).1)
  K.forAll fun kit => Once.checkUnder (K.part kit) (K.modes kit).randomString (keys kit) (sealed kit) (proof kit)
/-- Links hash the keys' first bytes and open no index. -/
def checkLinks (keys : Held K × Held K) (model safeguard : K.Kit → Sealed) (link proof : K.Kit → Bytes × Bytes) : Check Unit :=
  K.forAll fun kit => Once.checkLinks (K.part kit) (keys.1 kit, keys.2 kit) (model kit) (safeguard kit) (link kit) (proof kit)
variable (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
/-- The provider hashes the indexes of its commit proofs, whose first bytes hold their tags. -/
abbrev serving := Provider.behind Y.make provider
/-- **The commit keys** over the argument whose indexer makes a seal for each key. Pasting makes the indexes again. -/
def ahead : CommitKeys (Y.seals.linking (Y.serving provider) key index) where
  ModelKey := Y.CommitKey
  SafeguardsKey := Y.CommitKey
  index := Y.make.bind fun made => .done (Y.keysOf made)
  pasteModel keys sealed proof := .each fun kit => (Y.outer kit).make.bind fun made => Once.pasted (K.modes kit).model (K.modes kit).randomString ((keys kit).1, made false) (sealed kit) (proof kit)
  pasteSafeguards keys sealed proof := .each fun kit => (Y.outer kit).make.bind fun made => Once.pasted (K.part kit) (K.modes kit).randomString ((keys kit).1, made true) (sealed kit) (proof kit)
  checkModel keys := checkModel fun kit => (keys kit).1
  checkSafeguards keys := checkSafeguards fun kit => (keys kit).1
  checkLink keys := checkLinks (fun kit => (keys.1 kit).1, fun kit => (keys.2 kit).1)
/-- Argument, links, extractor and simulator. -/
def named (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : K.Inner) (count : ℕ) :
    CommitAndProve.Preprocessing.Named 256 Key K.Model K.Safeguards Request Unit := let P := Y.serving provider
  (Y.ahead provider key index).named (Y.seals.extractor P key index model safeguards) (Y.seals.simulator P key index (Kits.simulator P _ inner count))
/-- The kits whose verifiers hold these one-time indexes. -/
abbrev held (made : Y.Made) : Kits := { K with modes kit := Paths.held (K.modes kit) ((Y.outer kit).direct (made kit)), part kit := Direct.part ((Y.outer kit).direct (made kit) true) (K.part kit) }
end Outers
end KL.Keyed.Kits
