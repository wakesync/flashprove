-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsScheme.lean: the steps of KL/KeyedNotion.lean with an indexer that commits to the index. The verifier key holds the seal. -/
import KL.KeyedSystem
import KL.PathsLoop
noncomputable section
namespace KL.Keyed.Indexed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing (Argument Linking Relation)
open scoped ENNReal Classical
/-- The same protocols, with modes written as pairs. -/
abbrev paired {M Mode Tag Weights Safeguard : Type} (modes : Modes M Weights Safeguard ℕ) (place : Mode × Tag → M) : Modes (Mode × Tag) Weights Safeguard ℕ := { modes with batch m := modes.batch (place m) }
variable {M Mode Tag Weights Safeguard : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} (X : Sealing (paired modes place)) (part : Committed modes.Name Safeguard)
  (Fits : M → List Token → List Token → Prop)
/-- The files of a request on the heads in use, with the digests that stand for the commit proofs. -/
def onHeads (model safeguard : Sealed) (proof : Proof) : DeterministicOracleAlgorithm (ProofFiles × KeptDigests) := do
  pure (⟨model.2, proof.names, proof.batch, proof.client, safeguard.1, safeguard.2, proof.safeguardNames⟩, some (← modes.model.keep model.1 model.2), some (← part.keep safeguard.1 safeguard.2))
/-- **Step 7.** As Keyed.checkRequest, but the batch opens the index under the root in the seal. The seal comes from the indexer and isn't checked again. -/
def checkRequest (mode : Mode × Tag) (sealed : Bytes) (scoreClass : ℕ) (model safeguard : Sealed) (request : Request) (proof : Proof) : Check Unit := do
  guard (Fits (place mode) (scoreClass :: request.words) request.reply)
  let (files, kept) ← onHeads part model safeguard proof
  let found ← (X.key mode sealed).batch (model.1, safeguard.1) files kept
  asClient _ false (scoreClass :: request.words) request.reply proof.client found
  if let some bits := request.bits then
    let verdicts ← (modes.at (place mode)).readSome proof.evidence found
    guard (verdicts.lookup (number ((proof.client.drop 1).take 4)) = some bits)
/-- What the prover adds: the index's columns at the drawn places, with their paths. It reads public things alone. -/
def pasted (mode : Mode) (made : Paths.Indexed Tag) (model safeguard : Sealed) (proof : Proof) : DeterministicOracleAlgorithm Proof := do
  let (files, kept) ← onHeads part model safeguard proof
  pure { proof with batch := ← (X.key (mode, made.tag) made.sealed).paste (model.1, safeguard.1) files kept made.word made.tree }

variable (provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness)
/-- The argument whose verifier holds the index. Its keys name a tag. -/
abbrev direct {Key : Type} (place : Mode × Tag → M) (key : Key → Mode × ℕ) := Keyed.argument modes part Fits provider fun name : Key × Tag => (place ((key name.1).1, name.2), (key name.1).2)
abbrev directLinks {Key : Type} (place : Mode × Tag → M) (key : Key → Mode × ℕ) := Keyed.linking modes part Fits provider fun name : Key × Tag => (place ((key name.1).1, name.2), (key name.1).2)
variable {Key : Type} (key : Key → Mode × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag))
def reading {α : Type} (rule : HashRule) (step : DeterministicOracleAlgorithm α) : OracleAlgorithm 256 α := (step.underRule rule).asExperimentStep.toCommitAndProve
/-- For each key the indexer hashes the index into a tree and seals it. Index and tree go to the prover, seal and tag to the verifier.
Commitments and commit proofs are those of Keyed.argument. The provider also notes the heads in use. -/
def argumentBy (rule : HashRule) : Argument 256 Key Weights Safeguard Request := let A := direct part Fits provider place key
  { A with
    ProverKey := (Mode × ℕ) × Paths.Indexed Tag
    VerifierKey := (Mode × ℕ) × Tag × Bytes
    ModelState := Sealed × A.ModelState
    State := (Sealed × Sealed) × A.State
    index := (reading rule index).bind fun made => .pure (some (((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)))
    commitModel := fun _ weights => (A.commitModel () weights).bind fun out => .pure (out.1, out.2.1, out.1, out.2.2)
    commitSafeguards := fun _ st safeguard => (A.commitSafeguards () st.2 safeguard).bind fun out => .pure (out.1, out.2.1, (st.1, out.1), out.2.2)
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st request => (A.prove (place (pk.1.1, pk.2.tag), pk.1.2) st.2 request).bind fun out =>
      (reading rule (pasted X part pk.1.1 pk.2 st.1.1 st.1.2 out.1)).bind fun proof => .pure (proof, st.1, out.2)
    verify := fun vk model safeguard request proof => decides (checkRequest X part Fits (vk.1.1, vk.2.1) vk.2.2 vk.1.2 model safeguard request proof) }
/-- Links are those of Keyed.linking. They read no index. -/
def linkingBy (rule : HashRule) : Linking (argumentBy X part Fits provider key index rule) := let L := directLinks part Fits provider place key
  { Link := Bytes × Bytes
    LinkProof := Bytes × Bytes
    renew := fun _ st => (L.renew ((), ()) st.2).bind fun out => .pure (out.1, out.2.1, ((st.1.1.1, out.1.1), (st.1.2.1, out.1.2)), out.2.2)
    verifyLink := L.verifyLink
    verifyOn := fun vk model safeguard link request proof => decides (checkRequest X part Fits (vk.1.1, vk.2.1) vk.2.2 vk.1.2 (model.1, link.1) (safeguard.1, link.2) request proof) }
/-- **The argument and its links.** All honest steps read the hash function through the rule that ends a search for work. -/
abbrev argument := argumentBy X part Fits provider key index endRule
abbrev linking := linkingBy X part Fits provider key index endRule
/-- It reads the digest, and the queries of indexer and committer. -/
def extractor (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard) :
    CommitAndProve.Preprocessing.Extractor (argument X part Fits provider key index) := ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
open CommitAndProve.Preprocessing.Wrap (on) in
/-- **The simulator** runs that of Keyed.argument, and runs indexer and pasting on its answers. -/
def simulator {rule} (S : (directLinks part Fits provider place key).Simulator Unit) : (linkingBy X part Fits provider key index rule).Simulator Unit where
  State := (Key → Paths.Indexed Tag) × (Sealed × Sealed) × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, request) _ => (S.prove st ((name, (made name).tag), request) ()).bind fun out =>
    (on S.answer (pasted X part (key name).1 (made name) heads.1 heads.2 out.1) out.2).map fun (proof, _, st) => (proof, made, heads, st)
  renew := fun (made, heads, st) => (S.renew st).map fun out => (out.1, made, ((heads.1.1, out.1.1.1), (heads.2.1, out.1.1.2)), out.2)
end KL.Keyed.Indexed
