-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedSystem.lean: the compiled protocols and a provider's service as the steps of KL/KeyedNotion.lean, with links. No line-up is named.
All parties read the public files in full, and the check matrices are hash values of fixed names. So here the indexer commits to nothing, the keys are names, and the verifier isn't short.
The matrices and the tape are committed with the safeguard, and both commitments come from one draw. -/
import KL.KeyedNotion
import KL.KeyedSlot
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing (Argument Linking Relation)
open scoped ENNReal Classical

/-- The words are eight for the seed, one for the temperature, and the prompt's tokens. Who picks them is outside, so a cheating provider may; the largest seed marks a piece of a longer text. The bits are the shown part of the safeguard's verdict; without them a request says nothing of the safeguard. -/
structure Request where
  (words reply : List Token)
  bits : Option ℕ
/-- A commitment: the digest, and the head of the one-time file, which names the working copy. -/
abbrev Sealed : Type := Commitment × Bytes
/-- The copy that is read of each commitment, the proof of a batch of this one request, the client's file and, with bits, the opening of its slot's verdict. -/
structure Proof where
  (names safeguardNames batch client : Bytes)
  evidence : List Bytes

/-- Provider and verifiers read the hash function through the rule that ends a search for work. Adversaries read it plainly. -/
def ruled {α : Type} (step : RandomizedOracleAlgorithm α) : OracleAlgorithm 256 α := (step.underRule endRule).toCommitAndProve
def decides (check : Check Unit) : OracleAlgorithm 256 Bool := ruled (DeterministicOracleAlgorithm.asExperimentStep do pure (← check.run).isSome)

/-! ## The verifiers -/

section
variable {Name Secret : Type} [DecidableEq Name] (part : Committed Name Secret)
def headLength : ℕ := 66 + part.indexLength
/-- A one-time file (mark 0) or a link (mark 1), checked alone. -/
def checkOnce (pieces : List Bytes) (mark : UInt8) (sealed : Sealed) (proof : Bytes) : Check Unit := do
  guard (sealed.2.head? = some mark ∧ sealed.2.length = headLength part)
  let _ ← part.first (← drawString pieces) sealed.1 (sealed.2 ++ proof) none
end
variable {Mode Weights Safeguard : Type} (modes : Modes Mode Weights Safeguard ℕ) (part : Committed modes.Name Safeguard)
  (Fits : Mode → List Token → List Token → Prop)
/-- A test that the request fits the key, the client's check and, with bits, the bit check's on the slots that are opened. Both checks leave the one-time proofs out. -/
def checkRequest (mode : Mode) (scoreClass : ℕ) (model safeguard : Sealed) (request : Request) (proof : Proof) : Check Unit := do
  guard (Fits mode (scoreClass :: request.words) request.reply)
  let files : ProofFiles := ⟨model.2, proof.names, proof.batch, proof.client, safeguard.1, safeguard.2, proof.safeguardNames⟩
  let kept := (some (← modes.model.keep model.1 model.2), some (← part.keep safeguard.1 safeguard.2))
  (modes.at mode).checkClient false model.1 (scoreClass :: request.words) request.reply files kept
  if let some bits := request.bits then
    let verdicts ← (modes.at mode).bitCheckSome (model.1, safeguard.1) { files with client := [] } proof.evidence kept
    guard (verdicts.lookup (number ((proof.client.drop 1).take 4)) = some bits)

/-! ## The provider -/

abbrev face (Mode : Type) : Interface := proofsOnly Mode (List ProofFiles) ℕ
/-- A service for each pair of secrets, whose start is cut in two: the model's file is made without the safeguard. -/
structure Provider (Mode Weights Safeguard ModelCoins SafeguardCoins : Type) where
  service : Weights → Safeguard → LinkingService (face Mode) (List ProofFiles)
  Randomness : Type
  sample : RandomizedOracleAlgorithm Randomness
  releaseModel : Weights → Randomness → DeterministicOracleAlgorithm (Commitment × Bytes)
  releaseSafeguard : Weights → Safeguard → Randomness → DeterministicOracleAlgorithm (Commitment × Bytes)
  begin : ∀ weights safeguard, Randomness → (service weights safeguard).State
  modelCoins : Weights → Randomness → ModelCoins
  safeguardCoins : Weights → Safeguard → Randomness → SafeguardCoins
variable (provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness)
/-- The secrets, the draw, the service's state, and the numbers of batches and links so far. -/
structure Provider.State {ModelCoins SafeguardCoins : Type} (provider : Provider Mode Weights Safeguard ModelCoins SafeguardCoins) where
  weights : Weights
  safeguard : Safeguard
  randomness : provider.Randomness
  state : (provider.service weights safeguard).State
  (batches links : ℕ)
def cut (length : ℕ) (made : Commitment × Bytes) : Sealed × Bytes := ((made.1, made.2.take length), made.2.drop length)
def alone (scoreClass : ℕ) (request : Request) : ClientRequest := ⟨0, scoreClass :: request.words, request.reply⟩
def proofOf (files : ProofFiles) (client : Option Bytes) (bitCheck : Option (ProofFiles × List Bytes × List ℕ)) : Proof :=
  ⟨files.names, files.safeguardNames, files.batch, client.getD [], bitCheck.elim [] (·.2.1.take 1)⟩
def linkOf (files : List ProofFiles) : (Bytes × Bytes) × Bytes × Bytes := let one := files.headD CodeToy.Argument.noFiles
  ((one.weights.take (headLength modes.model), one.safeguardWeights.take (headLength part)), one.weights.drop (headLength modes.model), one.safeguardWeights.drop (headLength part))

variable {Key : Type} (key : Key → Mode × ℕ)
/-- **The argument.** A key names a mode (the setup, and where the request lies in its batch) and a score class. Openings and extractor read the digest alone. -/
def argument : Argument 256 Key Weights Safeguard Request where
  ModelKey := Unit
  SafeguardsKey := Unit
  ProverKey := Mode × ℕ
  VerifierKey := Mode × ℕ
  Commitment := Sealed
  CommitProof := Bytes
  Proof := Proof
  ModelState := Weights × provider.Randomness
  State := provider.State
  ModelCoins := modes.model.Randomness
  SafeguardsCoins := part.Randomness
  index := .pure (some (((), ()), fun name => (key name, key name)))
  commitModel _ weights := ruled do
    let randomness ← provider.sample
    let made := cut (headLength modes.model) (← (provider.releaseModel weights randomness).asExperimentStep)
    pure (made.1, made.2, weights, randomness)
  commitSafeguards := fun _ (weights, randomness) safeguard => ruled do
    let made := cut (headLength part) (← (provider.releaseSafeguard weights safeguard randomness).asExperimentStep)
    pure (made.1, made.2, ⟨weights, safeguard, randomness, provider.begin weights safeguard randomness, 0, 0⟩)
  opensModel _ sealed weights coins := ruled (DeterministicOracleAlgorithm.asExperimentStep do pure (decide ((← modes.model.commit modes.randomString weights coins) = sealed.1)))
  opensSafeguards _ sealed safeguard coins := ruled (DeterministicOracleAlgorithm.asExperimentStep do pure (decide ((← part.commit modes.randomString safeguard coins) = sealed.1)))
  modelCoins st := provider.modelCoins st.1 st.2
  safeguardsCoins st := provider.safeguardCoins st.weights st.safeguard st.randomness
  verifyModel _ sealed proof := decides (checkOnce modes.model modes.randomString 0 sealed proof)
  verifySafeguards _ sealed proof := decides (checkOnce part modes.randomString 0 sealed proof)
  prove := fun (mode, scoreClass) st request => ruled do
    let service := provider.service st.weights st.safeguard
    let (file, package, state) ← service.batch st.state mode [alone scoreClass request]
    let (bitCheck, state) ← if request.bits.isSome then service.part state st.batches () else pure (none, state)
    pure (proofOf file.1 (package 0).2 bitCheck, { st with state, batches := st.batches + 1 })
  verify := fun (mode, scoreClass) model safeguard request proof => decides (checkRequest modes part Fits mode scoreClass model safeguard request proof)
/-- **Links.** Both commitments are renewed at once. A link is the heads of two files, and a request on it is checked as on the first heads. -/
def linking : Linking (argument modes part Fits provider key) where
  Link := Bytes × Bytes
  LinkProof := Bytes × Bytes
  renew _ st := ruled do
    let (files, state) ← (provider.service st.weights st.safeguard).link st.state (st.links + 1)
    let made := linkOf modes part files
    pure (made.1, made.2, { st with state, links := st.links + 1 })
  verifyLink _ model safeguard link proof := decides do
    checkOnce (modes.model.via modes.modelLink) modes.randomString 1 (model.1, link.1) proof.1
    checkOnce (part.via modes.safeguardLink) modes.randomString 1 (safeguard.1, link.2) proof.2
  verifyOn := fun (mode, scoreClass) model safeguard link request proof => decides (checkRequest modes part Fits mode scoreClass (model.1, link.1) (safeguard.1, link.2) request proof)
/-- It reads the digest and the committer's queries. -/
def extractor (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard) :
    CommitAndProve.Preprocessing.Extractor (argument modes part Fits provider key) := ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
/-- **The simulator** runs that of the service, on batches that hold one request, in the first slot. It repeats its first answer to a repeated query. -/
def simulator (inner : LinkingSimulator (face Mode) (List ProofFiles) (List Bool × List ℕ) (List ℕ)) (turns : ℕ) : (linking modes part Fits provider key).Simulator Unit where
  State := inner.State × QueryLog × ℕ × ℕ
  start := (inner.start turns).map fun (commitment, files, state) => let one := files.headD CodeToy.Argument.noFiles
    some (((((), ()), fun name => (key name, key name)), cut (headLength modes.model) (commitment, one.weights), cut (headLength part) (one.safeguardCommitment, one.safeguardWeights)), state, [], 0, 0)
  answer := fun (state, log, counts) input => (inner.query state input).map fun (answer, state) =>
    let answer := (ProofService.firstAnswer log input).getD answer
    (answer, state, log ++ [(input, answer)], counts)
  prove := fun (state, log, batches, links) (name, request) _ => do
    let (file, package, state) ← inner.batch state (key name).1 [alone (key name).2 request] ([true], [0])
    let (bitCheck, state) ← if request.bits.isSome then inner.part state batches () request.bits.toList else pure (none, state)
    pure (proofOf file.1 (package 0).2 bitCheck, state, log, batches + 1, links)
  renew := fun (state, log, batches, links) => (inner.link state (links + 1)).map fun (files, state) => (linkOf modes part files, state, log, batches, links + 1)

/-- **The relation**: the reply is valid at the key's score class, and the bits, if any, are the verdict. A key takes a request that its mode admits alone in a batch. A proof shows nothing more. -/
def relation (Valid : Mode → Weights → List Token → List Token → Prop) (IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop)
    (Admits : Mode → List ClientRequest → Prop) : Relation Key Weights Safeguard Request Unit where
  holds name weights safeguard request := let prompt := (key name).2 :: request.words
    Valid (key name).1 weights prompt request.reply ∧ ∀ bits ∈ request.bits, IsVerdict (key name).1 weights safeguard prompt request.reply bits
  takes name request := Admits (key name).1 [alone (key name).2 request]
  shown _ _ _ _ := ()
end KL.Keyed
