-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Compile.lean: the compiler. From a family of protocols and their honest provers it makes one commit-and-prove service, plain or bit-checked.
Limits: OtherFiles does not come out of the compiler. Neither the law nor the number of queries of the draws is stated. The writers of the file of a batch
and of the published files are not tied to a reader here.
-/
import Face.CompilerService
import Face.Commitments
import Face.SimulatorFacts

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace VerifiableInference

/-- The decision of the verifier at a mode, evaluated with a hash function. -/
def ProofSystem.accepts (S : ProofSystem) (hash : Hash) (mode : S.Mode) (commitment : Commitment) (prompt output : List Token)
    (proof : S.Proof) : Bool :=
  (S.verify mode commitment prompt output proof).evaluate hash

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type}

/-! ## 1. What the compiler is given -/

/-- One protocol for each mode, all with the same commitments, and how the common randomness and proofs are read. If these two maps are not onto,
binding and soundness speak of fewer openings and proofs. -/
structure Protocols (T : ServiceTypes) (Safeguard Verdict : Type) where
  protocol : T.Mode → Protocol T.Weights Safeguard Verdict
  offline : Protocol T.Weights Safeguard Verdict
  shared : ∀ mode, (protocol mode).commitments = offline
  randomness : T.Randomness → offline.model.Randomness
  proof : ∀ mode, T.Proof → (protocol mode).Proof

/-- The honest provers: the strategies, whose committers are the same at all modes, and the draw of the committers' randomness. -/
structure Provers (family : Protocols T Safeguard Verdict) (Secrets : Type) (Tape : T.Mode → Type) extends Strategies family.protocol Secrets Tape where
  secrets : T.Provider → T.Weights → Secrets
  offline : Secrets → T.Randomness → family.offline.Committers
  shared : ∀ mode secrets randomness, let held := committers mode secrets randomness
    (⟨held.model, held.safeguard⟩ : (family.protocol mode).commitments.Committers) ≍ offline secrets randomness
  holds : ∀ provider weights randomness, let held := (offline (secrets provider weights) randomness).model
    held.secret = weights ∧ held.randomness = family.randomness randomness
  sample : RandomizedOracleAlgorithm T.Randomness
  /-- The draws query only inputs of use 14, which the compiler does not use. -/
  seeded : sample.AsksOnly (HasUse [14]) ∧ ∀ mode, (seededTape mode).AsksOnly (HasUse [14])

/-- **What the compiler does not make.** The additions and the names hold the secrets, see the randomness and the tape, and query the hash function without
bound. The additions write every file but proofs, receipts, the proof of the batch, bit checks and the files on the commitments. Both pick the names of the slots,
which enter the coins: the additions in the service, the names for one request. Only a statement on zero knowledge excludes that they leak. The other
fields get no secret and no hash function. -/
structure OtherFiles (family : Protocols T Safeguard Verdict) (Tape : T.Mode → Type) where
  additions : (provider : T.Provider) → T.Weights → Additions T (T.announcement provider) Tape
  names : T.Provider → ∀ mode, T.Weights → T.Randomness → Tape mode → List Token → List Token → RandomizedOracleAlgorithm (ℕ → Bytes)
  writers : Writers T
  asProof : ProofFiles → T.Proof
  noProof : T.Proof
  /-- A client's verifier reads the compiled files. -/
  written : ∀ package files, T.proof (writers.withProof package files) = asProof files
  readBack : ∀ mode files, (family.protocol mode).files (family.proof mode (asProof files)) = if family.offline.safeguard.isSome then files
    else { files with safeguardCommitment := fun _ => false, safeguardWeights := [], safeguardNames := [] }

/-- The claims on bit checks, for protocols that have a safeguard. The second committer holds it, and the bit check reads the compiled bit check. -/
structure BitChecking {family : Protocols T Safeguard Verdict} (provers : Provers family Secrets Tape) (other : OtherFiles family Tape)
    extends BitCheckClaims T ⟨Safeguard, ProofFiles, List Bytes, Verdict⟩ where
  hasSafeguard : family.offline.safeguard.isSome
  holds : ∀ provider weights randomness part mem,
    ((provers.offline (provers.secrets provider weights) randomness).safeguard part mem).secret = safeguard provider
  readBack : ∀ part files evidence,
    bitCheckIn (other.writers.withBitCheck part (files, evidence)) = (bitCheckIn part).map fun _ => ({ files with client := [] }, evidence)

/-! ## 2. The honest service -/

/-- The commitment, and the files on the commitments for each copy. -/
def Protocol.publish {Weights : Type} (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) :
    DeterministicOracleAlgorithm (Commitment × List ProofFiles) := do
  let (model, safeguard) ← protocol.release committers
  pure (model.commitment, (List.range' 1 protocol.model.copies).map fun copy =>
    ⟨model.weightsFile, model.namesFile copy, [], [], safeguard.commitment, safeguard.weightsFile, safeguard.namesFile copy⟩)

/-- A request in the relation gets the compiled files of its slot, any other a receipt. The compiled bit check of the batch is written into the answer to
every ask that the additions answer. -/
def Provers.service {family : Protocols T Safeguard Verdict} (provers : Provers family Secrets Tape) {announced : T.Announcement}
    (additions : Additions T announced Tape) (writers : Writers T) (secrets : Secrets) (relation : T.Mode → List Token → List Token → Prop) :
    Service (T.interface announced) where
  State := T.Randomness × List (ProofFiles × List Bytes) × additions.State
  start := do
    let randomness ← provers.sample
    let (commitment, files) ← (family.offline.publish (provers.offline secrets randomness)).asExperimentStep
    let (published, state) ← additions.start randomness
    pure (commitment, writers.withFiles published files, randomness, [], state)
  batch := fun (randomness, bitChecks, state) mode requests => do
    let tape ← provers.seededTape mode
    let (names, file, package, state) ← additions.batch state mode requests tape
    let texts := requests.map fun request => (request.prompt, request.output)
    let files ← (provers.prove mode secrets randomness tape texts names).asExperimentStep
    let digest ← (Compiler.hash (tagged 9 (files 0).1.batch)).asExperimentStep
    let own (i : ℕ) :=
      if ∃ text ∈ texts[i]?, relation mode text.1 text.2 then (files (provers.slot tape i)).1
      else receipt digest (files (provers.slot tape i)).1
    let bitCheck := ({ (files 0).1 with client := [] }, (List.range (family.protocol mode).slots).map fun slot => (files slot).2)
    pure (writers.withBatch file (files 0).1.batch, fun i => writers.withProof (package i) (own i), randomness, bitChecks ++ [bitCheck], state)
  part := fun (randomness, bitChecks, state) batch ask => do
    let (part, state) ← additions.part state batch ask
    pure (bitChecks[batch]?.bind fun bitCheck => part.map (writers.withBitCheck · bitCheck), randomness, bitChecks, state)

/-! ## 3. The compiler -/

namespace Protocols
variable (family : Protocols T Safeguard Verdict) (provers : Provers family Secrets Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T) (other : OtherFiles family Tape)

/-- **The compiler.** The field prove runs the compiled prover of the service on one request, with names of its own. -/
@[reducible] def compile : ProofService :=
  { T, claims with
    nextToken
    sampleRandomness := fun _ _ => provers.sample
    commit := fun _ weights randomness => family.offline.model.commit family.offline.randomString weights (family.randomness randomness)
    prove := fun provider mode weights randomness prompt output =>
      if claims.relation mode weights prompt output then do
        let tape ← provers.seededTape mode
        let names ← other.names provider mode weights randomness tape prompt output
        let files ← (provers.prove mode (provers.secrets provider weights) randomness tape [(prompt, output)] names).asExperimentStep
        pure (other.asProof (files (provers.slot tape 0)).1)
      else pure other.noProof
    verify := fun mode commitment prompt output proof => (family.protocol mode).verify commitment prompt output (family.proof mode proof)
    service := fun provider weights =>
      (provers.service (other.additions provider weights) other.writers (provers.secrets provider weights) (claims.relation · weights)).onRequests
        (claims.claimed (claims.claimChoice provider) weights) }

/-- **The same service with its bit check.** -/
@[reducible] def compileBitChecked (bitChecking : BitChecking provers other) : BitCheckedProofService :=
  let safeguard := family.offline.safeguard.get bitChecking.hasSafeguard
  let bitCheck mode := compileBitCheck (family.protocol mode)
  { compile family provers nextToken claims other, bitChecking.toBitCheckClaims with
    Safeguard, Shared := ProofFiles, Evidence := List Bytes, Reading := Verdict
    SafeguardRandomness := fun _ => safeguard.Randomness
    commitSafeguard := fun _ => safeguard.commit family.offline.randomString
    shared := fun mode proof => (bitCheck mode false).shared (family.proof mode proof)
    slot := fun mode proof => (bitCheck mode false).slot (family.proof mode proof)
    check := fun mode light commitments prompt output proof => (bitCheck mode light).check commitments prompt output (family.proof mode proof)
    read := fun mode => (bitCheck mode false).read }

end Protocols
end FlashProve.Compiler
