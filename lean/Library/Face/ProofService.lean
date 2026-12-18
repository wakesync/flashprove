-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ProofService.lean: a commit-and-prove service, plain or bit-checked, and what it means that one is secure.
-/
import Face.Trying
import Face.Final.Basics

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

/-!
General definitions: no protocol, rule or model is named. A system is what is public of a service: its types, what is claimed of it, and
its algorithms. A service is a system with the honest machine. Soundness and binding are properties of a system (IsSoundWith); perfect
completeness and zero knowledge are properties of a service (IsSecureWith). All is in the random oracle model.

Soundness, binding and zero knowledge are statements that exist, taken at the arguments below: SoundForWith, BindsWith
(VerifiableInference/SoundnessBindingAndZeroKnowledgeVariants), SoundAtEachWith (Face/Score), Binds (Face/Final/Basics), VerdictsSound,
ZeroKnowledgeBy (Face/Service), BitCheck.trying (Face/Trying). New here are ClaimsAVariant, the field rightAtEachVariant, ServesClients and
ServesBits; completeness is HoldsInEveryRun (Face/Service) of the last two.

**What a reader of an instance has to read.** The predicates say as much as the types and the claims say.
- A relation, or IsRight, that holds of everything leaves of the fields on soundness only that the extractors give something. A relation
  that holds of nothing is met by a verifier that rejects everything.
- Limits that admit or allow no batch leave of completeness and zero knowledge only the start: the commitments and what is published.
  Limits that allow no ask make the bit checks' part of ServesBits empty.
- A leak reads the weights and the whole batch; the clients' leak also the part of the provider that claimChoice gives, which may be all of
  it, and the bit check's leak the whole provider. One that holds the weights, the safeguard or the requests of honest clients makes zero
  knowledge empty, and what it holds of the provider's choices is not hidden.
- The simulators are told the announcement or its part for clients, and the run's bound on the number of batches; they answer the hash queries
  (ServiceSimulator). If the announcement holds a secret, it is not hidden.
- If "posted" drops what clients in fact see, hidesFromClients is about other clients.
- InBatch and IsReceipt may be true of everything, and "slots" may be 0.
- A system without providers, modes or weights meets every field that begins with ∀ over one.

**What is not asked.**
- In each field on soundness the mode is fixed before the commitment is made, and the prover sends one proof.
- Who is corrupted is fixed when a batch is formed: a client that shows its package later is not covered.
- Completeness speaks of the full check only. Nothing ties "check" to "verify". Nothing says that clients see the second commitment.
- The nonce of a request enters no verifier and no relation. Soundness says nothing of the reading at a slot whose client does not check.
- Nothing bounds the time of an extractor or a simulator.

**Against the primitive of Library/ZKCP/Definitions**, a commit-and-prove argument that also hides the index: one mode, one request at a
time, a prover without memory, no bit check. Face/ProofServiceArgument shows that a secure service gives it at each provider and mode: index
binding with no premise; completeness if the first batch, of one request, is the field "prove" (ProvesFirstBatch); index privacy if every
batch of one request is, from every state, and its leak is a function of the request alone (ProvesOneByOne). Both premises also ask that
such a batch is admitted and proved unchanged. No converse is proved.
-/

namespace VerifiableInference

/-! ## 1. The primitive -/

/-- The types of a service and the public maps between them. Weights, randomness and proofs have the same type at all modes. -/
structure ServiceTypes where
  (Mode Weights Randomness Proof : Type)
  /-- The provider's choices beside the weights; the part of them that a bit check reads; the part of that which clients are told. -/
  (Provider Announcement ClientAnnouncement : Type)
  announcement : Provider → Announcement
  toClients : Announcement → ClientAnnouncement
  /-- What the service publishes at the start, the part of it that clients see, and what it hands out later (Interface). -/
  Published : Announcement → Type
  Posted : ClientAnnouncement → Type
  posted : {announced : Announcement} → Published announced → Posted (toClients announced)
  (BatchFile Package Ask Part : Type)
  /-- The proof in a package. -/
  proof : Package → Proof

abbrev ServiceTypes.interface (T : ServiceTypes) (announced : T.Announcement) : Interface :=
  ⟨T.Mode, T.Published announced, T.BatchFile, T.Package, T.Ask, T.Part⟩
abbrev ServiceTypes.clientInterface (T : ServiceTypes) (told : T.ClientAnnouncement) : Interface :=
  ⟨T.Mode, T.Posted told, T.BatchFile, T.Package, T.Ask, T.Part⟩

/-- What is claimed of a service: the parameters of the statements. -/
structure ServiceClaims (T : ServiceTypes) where
  /-- The relation: what a yes of the verifier claims of the weights, a prompt and an output. -/
  relation : T.Mode → T.Weights → List Token → List Token → Prop
  /-- The variants of its prompt at which a client runs the verifier on one proof. -/
  variants : T.Mode → List Token → List (List Token)
  /-- The part of the provider's choices that what is claimed and leaked to clients may depend on. It is fixed with the weights before the
  hash function is drawn. -/
  ClaimChoice : Type
  claimChoice : T.Provider → ClaimChoice
  /-- The request that the honest service proves in the place of a client's. -/
  claimed : ClaimChoice → T.Weights → T.Mode → ClientRequest → ClientRequest
  /-- That a package belongs to the file of a batch; the proofs that are handed out where the relation fails. -/
  InBatch : T.Mode → T.BatchFile → T.Package → Prop
  IsReceipt : T.Proof → Prop
  /-- The limits of completeness and zero knowledge, and what the corrupted clients of a batch may learn. Clients ask for no part of a
  batch, so the leak's second component is empty. -/
  limits : Limits T.Mode
  ClientLeak : Type
  clientLeak : ClaimChoice → T.Weights → Batch T.Mode → PMF (ClientLeak × Unit)

/-- The honest claim is one that a client tries, at every choice. It keeps the nonce and the output, its prompt is among the variants of the client's
prompt, and it is in the relation if any variant is. -/
def ServiceClaims.ClaimsAVariant {T : ServiceTypes} (claims : ServiceClaims T) : Prop :=
  ∀ choice weights mode request,
    let claimed := claims.claimed choice weights mode request
    claimed.nonce = request.nonce ∧ claimed.output = request.output ∧ claimed.prompt ∈ claims.variants mode request.prompt ∧
    ((∃ variant ∈ claims.variants mode request.prompt, claims.relation mode weights variant request.output) →
      claims.relation mode weights claimed.prompt claimed.output)

/-- **A commit-and-prove system**: what is public of a service. A provider commits once to weights; proofs are checked under a mode. -/
structure ProofSystem extends ServiceTypes, ServiceClaims toServiceTypes where
  /-- The five algorithms of an argument system (ArgumentSystem) at each mode. No statement below reads the first, the second or the
  fourth; they are here so that "system" below is a whole argument system. -/
  nextToken : Mode → Weights → List Token → Option Token
  sampleRandomness : Provider → Mode → RandomizedOracleAlgorithm Randomness
  commit : Mode → Weights → Randomness → DeterministicOracleAlgorithm Commitment
  prove : Provider → Mode → Weights → Randomness → List Token → List Token → RandomizedOracleAlgorithm Proof
  verify : Mode → Commitment → List Token → List Token → Proof → DeterministicOracleAlgorithm Bool

/-- **A commit-and-prove service**: a system with the honest service at fixed secrets, which proves batches of requests. -/
structure ProofService extends ProofSystem where
  service : (provider : Provider) → Weights → Service (toServiceTypes.interface (announcement provider))

namespace ProofSystem
variable (S : ProofSystem)

/-- The argument system at a mode. -/
def system (provider : S.Provider) (mode : S.Mode) : ArgumentSystem :=
  ⟨S.Weights, Unit, fun _ => (), S.Randomness, S.Proof, S.nextToken mode, S.sampleRandomness provider mode, S.commit mode,
    S.prove provider mode, S.verify mode⟩

/-- **Soundness and binding**, by one extractor for all providers and modes. Committer and verifier take no provider; three fields name
one because ArgumentSystem holds the honest sampler and prover too. At a system without providers these say nothing. -/
structure IsSoundWith (extractor : Commitment → QueryLog → Option S.Weights) (soundnessError : ℕ → ℝ≥0∞) : Prop where
  claimsAVariant : S.ClaimsAVariant
  sound : ∀ provider mode, SoundForWith (S.system provider mode) extractor (S.relation mode) soundnessError
  soundAtEachVariant : ∀ provider mode,
    SoundAtEachWith (S.system provider mode) extractor (S.relation mode) (S.variants mode) soundnessError
  binds : ∀ provider mode, BindsWith (S.system provider mode) extractor soundnessError

/-- **What a complete service shows to clients.** One randomness opens the commitment to the weights at every mode. A request in the
relation has a proof that the verifier accepts, in a package of its batch; any other has a receipt, which the verifier rejects. -/
def ServesClients (provider : S.Provider) (weights : S.Weights) (hash : Hash)
    (view : ServiceView (S.interface (S.announcement provider))) : Prop :=
  (∃ randomness, ∀ mode, view.commitment = (S.commit mode weights randomness).evaluate hash) ∧
  ∀ mode file packages, (mode, file, packages) ∈ view.batches → ∀ request package, (request, package) ∈ packages →
    let accepted := (S.verify mode view.commitment request.prompt request.output (S.proof package)).evaluate hash
    if S.relation mode weights request.prompt request.output then accepted = true ∧ S.InBatch mode file package
    else accepted = false ∧ S.IsReceipt (S.proof package)

end ProofSystem

namespace ProofService
variable (S : ProofService)

/-- **Security**: soundness and binding, perfect completeness within the limits, and zero knowledge against any set of corrupted clients,
up to clientLeak. The simulator is fixed before the provider and the weights. It is told what clients are told and, with each batch, the
clients' leak; it is given neither the provider nor the weights, but the leak reads the weights and the part claimChoice of the provider, and what it tells of them is not hidden. -/
structure IsSecureWith (extractor : Commitment → QueryLog → Option S.Weights)
    (simulator : (told : S.ClientAnnouncement) → ServiceSimulator (S.clientInterface told) S.ClientLeak Unit)
    (soundnessError : ℕ → ℝ≥0∞) (zeroKnowledgeError : ℝ≥0∞) : Prop extends S.IsSoundWith extractor soundnessError where
  complete : ∀ provider weights, HoldsInEveryRun (S.service provider weights) S.limits
    fun hash view => S.ServesClients provider weights hash (view.onRequests (S.claimed (S.claimChoice provider) weights))
  hidesFromClients : ∀ provider weights,
    ZeroKnowledgeBy (simulator (S.toClients (S.announcement provider))) ((S.service provider weights).showing S.posted)
      (S.clientLeak (S.claimChoice provider) weights) { S.limits with parts := 0 } zeroKnowledgeError

end ProofService

/-! ## 2. With a bit check -/

/-- The second secret, the files that a batch shares, what a bit check reads beside them, and what it reads off a slot. -/
structure BitCheckTypes where
  (Safeguard Shared Evidence Reading : Type)

/-- The provider's safeguard, and what is claimed of the bit checks. -/
structure BitCheckClaims (T : ServiceTypes) (A : BitCheckTypes) where
  safeguard : T.Provider → A.Safeguard
  /-- The right reading for a request under both secrets. -/
  IsRight : T.Mode → T.Weights → A.Safeguard → List Token → List Token → A.Reading → Prop
  /-- Where the second commitment is published (whether "posted" keeps it for clients is a fact on the instance); the slots of a batch; the
  ask for a bit check, and the bit check in its answer. -/
  safeguardCommitment : {announced : T.Announcement} → T.Published announced → Commitment
  slots : ℕ
  bitCheckAsk : T.Ask
  bitCheckIn : T.Part → Option (A.Shared × A.Evidence)
  /-- What all corrupted clients may learn, with a batch and with an ask. -/
  (LeakAtBatch LeakAtAsk : Type)
  leakWithBits : T.Provider → T.Weights → Batch T.Mode → PMF (LeakAtBatch × LeakAtAsk)

/-- **A bit-checked system** also has a commitment to a safeguard. A bit check, which needs no request, reads something off each slot of a batch. -/
structure BitCheckedProofSystem extends ProofSystem, BitCheckTypes, BitCheckClaims toServiceTypes toBitCheckTypes where
  SafeguardRandomness : Mode → Type
  commitSafeguard : (mode : Mode) → Safeguard → SafeguardRandomness mode → DeterministicOracleAlgorithm Commitment
  /-- The four algorithms of a bit check (Bit check). A client has two checks under both commitments, a full one and a light one, which may test less. -/
  shared : Mode → Proof → Shared
  slot : Mode → Proof → ℕ
  check : Mode → (light : Bool) → Commitment × Commitment → List Token → List Token → Proof → DeterministicOracleAlgorithm Bool
  read : Mode → Commitment × Commitment → Shared → Evidence → DeterministicOracleAlgorithm (ℕ → Option Reading)

/-- **A bit-checked service**: a bit-checked system with the honest service. -/
structure BitCheckedProofService extends BitCheckedProofSystem, ProofService

namespace BitCheckedProofSystem
variable (S : BitCheckedProofSystem)

/-- The bit check at a mode, behind the client's full or light check. -/
def bitCheck (mode : S.Mode) (light : Bool) : BitCheck :=
  ⟨S.Proof, S.Shared, S.Evidence, S.Reading, S.shared mode, S.slot mode, S.check mode light, S.read mode⟩

/-- One pair of extractors for all providers and modes. -/
structure Extractors where
  weights : Commitment → QueryLog → Option S.Weights
  safeguard : Commitment → QueryLog → Option S.Safeguard

/-- **Soundness and binding with a bit check.** The second commitment binds too (Binds reads no provider; the binder is there because the
instance's proof takes one). What the bit check reads off the shared part of a client's proof, at that client's slot, is right if the
client's check, full or light, accepts at some variant of its prompt. The right reading is the same at all variants. -/
structure IsSoundWith (extractors : S.Extractors) (soundnessError : ℕ → ℝ≥0∞) : Prop
    extends S.toProofSystem.IsSoundWith extractors.weights soundnessError where
  bindsSafeguard : ∀ (_ : S.Provider) mode, Binds (S.commitSafeguard mode) extractors.safeguard soundnessError
  verdictsSound : ∀ mode light, VerdictsSound ((S.bitCheck mode light).trying (S.variants mode)) extractors.weights extractors.safeguard
    (S.IsRight mode) soundnessError
  rightAtEachVariant : ∀ mode weights safeguard prompt output reading, ∀ variant ∈ S.variants mode prompt,
    S.IsRight mode weights safeguard variant output reading ↔ S.IsRight mode weights safeguard prompt output reading

/-- **What a complete service shows at a bit check.** The second commitment opens to the safeguard at every mode, and each proof of a
request in the relation passes the full check under both. Every bit check that is asked is given and read at every slot; it shares its files with each proof of the
batch, and its reading at that proof's slot is the right one. -/
def ServesBits (provider : S.Provider) (weights : S.Weights) (hash : Hash)
    (view : ServiceView (S.interface (S.announcement provider))) : Prop :=
  let commitments := (view.commitment, S.safeguardCommitment view.published)
  (∀ mode, ∃ randomness, commitments.2 = (S.commitSafeguard mode (S.safeguard provider) randomness).evaluate hash) ∧
  ∀ index mode file packages, view.batches[index]? = some (mode, file, packages) →
    let bitCheck := S.bitCheck mode (light := false)
    let Proved request package := (request, package) ∈ packages ∧ S.relation mode weights request.prompt request.output
    (∀ request package, Proved request package →
      (bitCheck.check commitments request.prompt request.output (S.proof package)).evaluate hash = true) ∧
    ∀ part, (index, S.bitCheckAsk, part) ∈ view.parts → ∃ shared evidence, part.bind S.bitCheckIn = some (shared, evidence) ∧
      let readings := (bitCheck.read commitments shared evidence).evaluate hash
      (∀ slot < S.slots, (readings slot).isSome) ∧
      ∀ request package, Proved request package → bitCheck.shared (S.proof package) = shared ∧
        ∃ reading ∈ readings (bitCheck.slot (S.proof package)),
          S.IsRight mode weights (S.safeguard provider) request.prompt request.output reading

/-- The first is told what clients are told, the second the announcement. With each batch each is told its leak (clientLeak, leakWithBits),
the second a further value with an ask. Neither is told the provider or the weights. -/
structure Simulators where
  forClients : (told : S.ClientAnnouncement) → ServiceSimulator (S.clientInterface told) S.ClientLeak Unit
  forBits : (announced : S.Announcement) → ServiceSimulator (S.interface announced) S.LeakAtBatch S.LeakAtAsk

end BitCheckedProofSystem

namespace BitCheckedProofService
variable (S : BitCheckedProofService)

/-- **Security with a bit check**: that of the plain service, soundness with a bit check, completeness of the bit checks, and zero knowledge
against all corrupted clients together, who may ask for bit checks, up to leakWithBits. -/
structure IsSecureWith (extractors : S.Extractors) (simulators : S.Simulators) (soundnessError : ℕ → ℝ≥0∞)
    (zeroKnowledgeError : ℝ≥0∞) : Prop
    extends S.toProofService.IsSecureWith extractors.weights simulators.forClients soundnessError zeroKnowledgeError,
      isSound : S.IsSoundWith extractors soundnessError where
  completeForBits : ∀ provider weights, HoldsInEveryRun (S.service provider weights) S.limits
    fun hash view => S.ServesBits provider weights hash (view.onRequests (S.claimed (S.claimChoice provider) weights))
  hidesWithBits : ∀ provider weights,
    ZeroKnowledgeBy (simulators.forBits (S.announcement provider)) (S.service provider weights) (S.leakWithBits provider weights)
      S.limits zeroKnowledgeError

end BitCheckedProofService
end VerifiableInference
