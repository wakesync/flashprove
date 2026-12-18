-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootSystem.lean: the steps of KL/KeyedRootSystem with a key for each commitment. The kits' commit proofs open an index; root and twins have none. After KL/KeyedOnceKitsIndexed. Definitions. -/
import KL.KeyedRootSystem
import KL.KeyedOnceKitsIndexed
noncomputable section
namespace KL.Keyed.Kits.Root
open FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Kits} (R : K.Root)
/-- A provider for each value of a first step. The weights follow the rows alone. -/
structure Providers (X : Type) where
  kits : X → K.Provider
  weights : R.Rows → K.Model
  names : ∀ x, K.Model → (kits x).Randomness → K.Kit → Det Bytes
  files : ∀ x, R.Rows → (kits x).Randomness → RandomizedOracleAlgorithm (R.Coins × R.Files)
variable {R}
def Providers.at {X : Type} (P : R.Providers X) (x : X) : R.Provider := ⟨P.kits x, P.weights, P.names x, P.files x⟩
/-- The provider hashes first, and serves at the value that it finds. -/
def Providers.behind {X : Type} (P : R.Providers X) (first : Det X) : R.Provider :=
  ⟨.behind first P.kits, P.weights, fun model r => P.names r.1 model r.2, fun rows r => P.files r.1 rows r.2⟩
variable (Y : K.Outers)
/-- The check of a kit's twin, which reads the kit's one-time file under the key of a tag and a seal. -/
abbrev Twinned : Type := K.Kit → Commitment → Commitment → Bond.Given × Y.Tag × Bytes → Det Bool
variable {Y} (R) (compare : Twinned Y)
/-- **Step 5 for the model.** Each kit's one-time file passes under its key, and each twin under the same tag and seal. -/
def checkModelOnce (keys : Outers.Held K) (stamps : K.Kit → Y.Tag × Bytes) (told : Told K) (shown : Shown K) : Check Unit := do
  K.forAll fun kit => Once.checkUnder (K.modes kit).model (K.modes kit).randomString (keys kit) (told.2 kit) (shown.2 kit)
  K.forAll fun kit => do guard ((← compare kit told.1.1 (told.2 kit).1 (R.given told shown kit, stamps kit)) = true)
variable {R} (P : R.Providers Y.Made) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
variable (Y) in
/-- The keys of the kits' commit proofs, and for the twins the tags and seals. They hold no word or tree of an index. -/
def commitKeys (made : Y.Made) : (Outers.Held K × (K.Kit → Y.Tag × Bytes)) × Outers.Held K :=
  ((fun kit => ((Y.outer kit).keys (made kit)).1, fun kit => ((made kit false).tag, (made kit false).sealed)), fun kit => ((Y.outer kit).keys (made kit)).2)
/-- **The commit keys.** The provider makes the indexes again to open them. Nothing is added to the files of root and twins. -/
def ahead : CommitKeys (sealedLinking (P.behind Y.make) Y.seals key index) where
  ModelKey := Outers.Held K × (K.Kit → Y.Tag × Bytes)
  SafeguardsKey := Outers.Held K
  index := Y.make.bind fun made => .done (commitKeys Y made)
  pasteModel keys told shown := Y.make.bind fun made => (DeterministicOracleAlgorithm.each fun kit => Once.pasted (K.modes kit).model (K.modes kit).randomString (keys.1 kit, made kit false) (told.2 kit) (shown.2 kit)).bind fun proof => .done (shown.1, proof)
  pasteSafeguards keys told shown := Y.make.bind fun made => (DeterministicOracleAlgorithm.each fun kit => Once.pasted (K.part kit) (K.modes kit).randomString (keys kit, made kit true) (told.2 kit) (shown.2 kit)).bind fun proof => .done (shown.1, proof)
  checkModel keys := R.checkModelOnce compare keys.1 keys.2
  checkSafeguards keys told shown := Outers.checkSafeguards keys told.2 shown.2
  checkLink keys model safeguard := Outers.checkLinks (keys.1.1, keys.2) model.2 safeguard.2
/-- Argument, links, extractor and simulator. -/
def namedOnce (rows : Commitment → QueryLog → Option R.Rows) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : R.Inner) (count : ℕ) :
    CommitAndProve.Preprocessing.Named 256 Key R.Rows K.Safeguards Request Unit := let Q := P.behind Y.make
  (ahead compare P key index).named (extractor Q Y.seals key index rows safeguards) (sealedSimulator Q Y.seals key index (simulator Q _ inner count))
end KL.Keyed.Kits.Root
