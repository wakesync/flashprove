-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.HonestService
import Proofs.Earlier.Honest
import Proofs.Earlier.SoundOnRequests
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The limits of a service.** Let $H$ be the honest provers (`HonestProvers`) of a protocol $\Pi$. The _limits_ of their service (`Limits`) are as many batches as the number of replies (`finalReplyCount`), $2^{64}$ hash queries by the adversary and $2^{64}$ asks. Batches are admitted as $\Pi$ says, which in FlashProve can exclude requests that don't fit (`BatchLayout.Admits`). -/
def HonestProvers.limits {P : HolographicProtocol} (H : HonestProvers P) :
    Limits P.BatchLayout :=
  ⟨P.Admitted, finalReplyCount H, 2 ^ 64, 2 ^ 64⟩

/-! **The score of a request.** Append $20$ to the list of scores to try for a client request (`HonestProvers`). The _score_ of the request is the first of these at which its output is valid for $w$, if there is one. In FlashProve, score $20$ bounds nothing, so every well-formed request has a score.

Informally, the real prover lists $21, \dots, 41, 0, \dots, 20$ if the output ends with an end-of-text token, and $0, \dots, 41$ otherwise. The score then has the least bounds that the gaps meet (`scoreHasLeastBounds`). If a provider tries one public score alone, the score says only whether the output meets it. -/
def HonestProvers.score {P : HolographicProtocol} (H : HonestProvers P)
    (weights : P.Weights) (request : ClientRequest) :
    Option ℕ :=
  (H.scoresToTry request ++ [20]).find? fun score => decide
    (P.ValidOutput weights (score :: request.prompt) request.output)

/-! **Scored requests.** A batch is proved with the score of each request in front of its prompt, or with $0$ if it has none. -/
def HonestProvers.scored {P : HolographicProtocol} (H : HonestProvers P)
    (weights : P.Weights) (requests : List ClientRequest) :
    List (List Token × List Token) :=
  requests.map fun request =>
    ((H.score weights request).getD 0 :: request.prompt,
      request.output)

/-! **The interface of a service.** The _interface_ of $\Pi$ (`Interface`) is as follows. The modes are the batch layouts. The service publishes the strings of a proof. A batch has an index key (`IndexKey`) and a proof string, and each client gets the strings of a proof. The answer about a batch has the strings of a proof and the openings of its slots. Only the service with bits asks for it, and uses only the openings (`Service.withBits`). -/
abbrev HolographicProtocol.interface (P : HolographicProtocol) : Interface :=
  ⟨P.BatchLayout, ProofStrings, IndexKey × Bytes, ProofStrings,
    ProofStrings × List Bytes, Unit⟩

/-! **What a service remembers.** The honest service remembers the tape and the salts of the commitments, the tape of the latest renewal if there was one, the latest releases and published proof strings, and the answer about each batch. -/
structure ServiceState (Tape LinkTape : Type) where
  ρ : Tape
  salts : Salts
  ρ' : Option LinkTape
  releases : CommitOutput × CommitOutput
  published : ProofStrings
  openings : List (ProofStrings × List Bytes)

/-! **The states of the honest service.** The tapes are those of the honest provers. -/
abbrev HonestProvers.State {P : HolographicProtocol}
    (H : HonestProvers P) : Type :=
  ServiceState H.Tape H.LinkTape

/-! **The honest service.** Let $H$ be honest provers (`HonestProvers`), with weights $w$ and a safeguard $g$. The _honest service_ $Z$ is the following service (`Service`).

- **Start.** A tape and salts are drawn, both secrets are released (`HonestProvers.commitOutputs`), and the proof strings are published, with the commit keys.
- **Batches.** With a new tape and the batch layout's committed index (`HolographicProtocol.indexer`), the scored requests are proved (`HolographicProtocol.proveBatch`). A client gets the proof strings of its slot if its output is valid. Otherwise it gets a _receipt_ of $100$ bytes, which consists of the hash of the batch's string, the root of the slots' tree, the number of its slot, and the slot's second envelope.
- **Openings.** The answer about a batch has its proof strings, without a client's, and the openings of its slots, which the service with bits hands out one by one (`Service.withBits`). -/
def HonestProvers.service {P : HolographicProtocol} (H : HonestProvers P)
    (secrets : P.Secrets) : Service P.interface where
  State := H.State
  start := do
    let ρ ← H.sampleTape
    let salts ← drawSalts 32
    let releases ← withWorkFallback (H.commitOutputs secrets ρ none salts salts)
    let published := publishedStrings none releases
    pure (releases.1.commitment, published,
      ⟨ρ, salts, none, releases, published, []⟩)
  batch := fun state p requests => do
    let τ ← H.sampleBatchTape p
    let salts ← drawSalts 40
    let texts := H.scored secrets.1 requests
    let index := (← withWorkFallback P.indexer) p
    let (proofString, readers) ← withWorkFallback
        (P.proveBatch p index state.releases texts
      (H.onlineProver p secrets state.ρ state.ρ' τ texts) salts)
    let digest ← withWorkFallback (hash (tagged 9 proofString))
    let proofStrings := { state.published with batch := proofString }
    let package (i : ℕ) : ProofStrings :=
      let client := (readers i).1
      let receipt := digest ++ (proofString.drop 2).take 32 ++
        (client.drop 1).take 36
      if ∃ text ∈ texts[i]?, P.ValidOutput secrets.1 text.1 text.2
      then { proofStrings with slotString := client }
      else { ProofStrings.empty with slotString := receipt }
    let opened := (List.range (P.maxBatchSize p)).map fun slot =>
      (readers slot).2
    pure ((index.key, proofString), package, { state with
      openings := state.openings ++ [(proofStrings, opened)] })
  ask := fun state batch _ => pure (state.openings[batch]?, state)

/-! **Serving the clients.** Let $h$ be a hash function and $v$ a view (`ServiceView`). The _clients are served_ if the commitments in $v$ open to $w$ and $g$, the published commit keys and the index key of each batch are the indexers' (`Encoding.indexer`, `HolographicProtocol.indexer`), and the following holds for each client request that $v$ shows. Let $\pi$ be the proof with the batch layout and the index key of its batch and the proof strings that the client got.

- If the request is well formed, it has a score (`HonestProvers.score`). With this score, the compiled verifier accepts $\pi$ (`HolographicProtocol.verify`), and $\pi$ names the commitment to the safeguard.
- Otherwise, with score $0$, the verifier rejects $\pi$. The client's string has $100$ bytes, and $\pi$ has no other proof strings. -/
def HonestProvers.ServesClients {P : HolographicProtocol} (H : HonestProvers P)
    (secrets : P.Secrets) (hash : Hash)
    (view : ServiceView P.interface) : Prop :=
  let commitments :=
    (view.commitment, view.published.safeguardCommitment)
  let commitKey {Secret} (S : Encoding Secret) :=
    ((S.indexer.underOverride workFallback).evaluate hash).key
  (P.Opens secrets hash commitments ∧
    view.published.weights.key = commitKey P.weights ∧
    view.published.safeguard.key = commitKey P.safeguard) ∧
  ∀ p key proofString packages, (p, (key, proofString), packages) ∈ view.batches →
    key = ((P.indexer.underOverride workFallback).evaluate hash p).key ∧
    ∀ request proofStrings, (request, proofStrings) ∈ packages →
      let accepts (score : ℕ) : Bool := (P.verify commitments.1
        (score :: request.prompt) request.output
        (p, key, proofStrings)).evaluate hash
      if P.WellFormed (0 :: request.prompt) request.output then
        (∃ score ∈ H.score secrets.1 request, accepts score = true) ∧
        proofStrings.safeguardCommitment = commitments.2
      else accepts 0 = false ∧ proofStrings.slotString.length = 100 ∧
        proofStrings = { ProofStrings.empty with slotString := proofStrings.slotString }

/-! **Scores and positions.** The _scores and positions_ of a batch list, for each corrupted request, its score (`HonestProvers.score`) and its position in the batch, counted from $0$. -/
def HonestProvers.told {P : HolographicProtocol} (H : HonestProvers P)
    (weights : P.Weights) {Mode : Type} (batch : Batch Mode) :
    List (Option ℕ × ℕ) :=
  (batch.members.zipIdx.filter (·.1.2)).map fun member =>
    (H.score weights member.1.1, member.2)

/-! **Scores, positions and bits.** The _scores, positions and bits_ of a batch are its scores and positions (`HonestProvers.told`), and the bits at each slot. The leak by slot (`leakBySlot`) says which of these bits show. In FlashProve, a slot without a request may also have bits that depend on both secrets (`SafeguardSettings.bitsAt`). -/
def HonestProvers.leakWithBits {P : HolographicProtocol} (H : HonestProvers P)
    (secrets : P.Secrets) (batch : Batch P.BatchLayout) :
    PMF (List (Option ℕ × ℕ) × List ℕ) :=
  let texts := H.scored secrets.1 (batch.members.map (·.1))
  PMF.pure (H.told secrets.1 batch,
    (List.range (P.maxBatchSize batch.mode)).map
      (P.bitsAt batch.mode secrets.1 secrets.2 texts))

end Statements
