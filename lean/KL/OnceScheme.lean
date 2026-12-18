-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceScheme.lean: the arguments of KL/PathsScheme and KL/PathsSchemeLate with a key for each commitment. A commit key has root and rounds under the seal of the commit program's index, if it has one. The provider makes the index again; no size is stated. -/
import KL.OnceKeys
import KL.OnceMix
import KL.OnceWrong
import KL.PathsSchemeLate
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
/-- The provider hashes first, and serves at the value that it finds. -/
def Provider.behind {M W S A B X : Type} (first : Det X) (provider : X → Provider M W S A B) : Provider M W S A B where
  service weights safeguard := .behind first.asExperimentStep fun x => (provider x).service weights safeguard
  Randomness := Σ x, (provider x).Randomness
  sample := first.asExperimentStep.bind fun x => (provider x).sample.bind fun drawn => .done ⟨x, drawn⟩
  releaseModel weights r := (provider r.1).releaseModel weights r.2
  releaseSafeguard weights safeguard r := (provider r.1).releaseSafeguard weights safeguard r.2
  begin weights safeguard r := ⟨r.1, (provider r.1).begin weights safeguard r.2⟩
  modelCoins weights r := (provider r.1).modelCoins weights r.2
  safeguardCoins weights safeguard r := (provider r.1).safeguardCoins weights safeguard r.2
namespace Once
section
variable {N Secret Tag : Type} [DecidableEq N] (part : Committed N Secret) (pieces : List Bytes)
/-- **A commit key**, root and rounds under the seal of the commit program's index if there is one, with the index and its tree, which the provider reads. -/
abbrev CommitKey (N Tag : Type) : Type := Option (Paths.Once N) × Paths.Indexed Tag
/-- **Step 5.** As Keyed.checkOnce, but the proof opens the index under the key's root. -/
def checkUnder (key : Option (Paths.Once N)) (sealed : Sealed) (proof : Bytes) : Check Unit := do
  guard (sealed.2.head? = some 0 ∧ sealed.2.length = headLength part)
  let _ ← Paths.Once.lone key part pieces sealed.1 (sealed.2 ++ proof)
/-- A link hashes the key's first bytes and opens no index. -/
def checkLinked (link : LinkProof N) (key : Option (Paths.Once N)) : Sealed → Bytes → Check Unit := checkOnce (key.elim (part.via link) (·.linked part link)) pieces 1
/-- What the provider adds to a commit proof: the index's columns at the drawn places, with their paths. -/
def pasted (key : CommitKey N Tag) (sealed : Sealed) (proof : Bytes) : Det Bytes := key.1.elim (pure proof) fun K => do
  pure ((← K.paste part (← drawString pieces) sealed.1 (sealed.2 ++ proof) key.2.word key.2.tree).drop (headLength part))
end
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} (Y : Outer (Indexed.paired modes place)) (part : Committed modes.Name Safeguard)
  (Fits : M → List Token → List Token → Prop) (provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode × ℕ)
def checkLinks (keys : Option (Paths.Once modes.Name) × Option (Paths.Once modes.Name)) (model safeguard : Sealed) (link proof : Bytes × Bytes) : Check Unit := do
  checkLinked modes.model modes.randomString modes.modelLink keys.1 (model.1, link.1) proof.1
  checkLinked part modes.randomString modes.safeguardLink keys.2 (safeguard.1, link.2) proof.2
/-- The provider hashes the indexes of its commit proofs, whose first bytes hold their tags. -/
abbrev serving := Provider.behind Y.make provider
variable (index : Det (Key → Paths.Indexed Tag))
/-- **The commit keys**, without the indexes, over the argument whose indexer makes a seal for each key. -/
def ahead : CommitKeys (Indexed.linking Y.inner part Fits (serving Y part provider) key index) where
  ModelKey := Option (Paths.Once modes.Name)
  SafeguardsKey := Option (Paths.Once modes.Name)
  index := Y.make.bind fun made => .done (Y.keys made)
  pasteModel key sealed proof := Y.make.bind fun made => pasted modes.model modes.randomString (key, made false) sealed proof
  pasteSafeguards key sealed proof := Y.make.bind fun made => pasted part modes.randomString (key, made true) sealed proof
  checkModel := checkUnder modes.model modes.randomString
  checkSafeguards := checkUnder part modes.randomString
  checkLink := checkLinks part
/-- The same over the argument whose proofs bring the seals of their batches. -/
def late : CommitKeys (Late.linking Y.inner part Fits (serving Y part provider) key) where
  ModelKey := Option (Paths.Once modes.Name)
  SafeguardsKey := Option (Paths.Once modes.Name)
  index := Y.make.bind fun made => .done (Y.keys made)
  pasteModel key sealed proof := Y.make.bind fun made => pasted modes.model modes.randomString (key, made false) sealed proof
  pasteSafeguards key sealed proof := Y.make.bind fun made => pasted part modes.randomString (key, made true) sealed proof
  checkModel := checkUnder modes.model modes.randomString
  checkSafeguards := checkUnder part modes.randomString
  checkLink := checkLinks part
end Once
end KL.Keyed
