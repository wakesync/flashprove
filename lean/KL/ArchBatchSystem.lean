-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchSystem.lean: the argument of KL/OnceScheme with the score in the request, and its batches. No line-up is named. Definitions. -/
import KL.ArchBatchKeyed
import KL.KeyedGRun
noncomputable section
namespace KL.Keyed.CommitKeys
open CommitAndProve.Preprocessing
variable {Key Model Safeguards Request Told : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} (O : CommitKeys L) (B : Batching A)
/-- Commit keys leave batches as they are. -/
def batching : Batching O.argument := { B with }
def inBatches : CommitKeys (B.linking L) := { O with }
def batched (E : Extractor A) (S : (B.linking L).Simulator Told) : Batched 256 Key Model Safeguards Request Told := let S := (O.inBatches B).simulator S
  ⟨O.argument, O.linking, O.batching B, O.extractor E, ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩⟩
end KL.Keyed.CommitKeys
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm BatchOf)
open CommitAndProve.Preprocessing (Argument Linking Relation Batching Batched)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
/-- **A request**: the score class, the words of seed, temperature and prompt, the reply, and the revealed bits, if any. -/
structure Asked where
  score : ℕ
  (words reply : List Token)
  bits : Option ℕ
def Asked.request (asked : Asked) : Request := ⟨asked.words, asked.reply, asked.bits⟩
def Asked.client (asked : Asked) : ClientRequest := alone asked.score asked.request
/-- What the commitment to a request fixes. The score isn't hashed; it is tested against the proof. -/
def Asked.content (asked : Asked) : List Token × List Token := (asked.words, asked.reply)
/-- **The shared part**: the copies that are read, and the proof of the batch. It begins with the root of a tree that has a leaf for each place, with salted hashes of the request and of its bits. -/
structure Shared where
  (names safeguardNames batch : Bytes)
/-- **A client's part**: the opening of its request, and that of its bits. -/
abbrev Own : Type := Bytes × List Bytes
def proofFor (shared : Shared) (own : Own) : Proof := ⟨shared.names, shared.safeguardNames, shared.batch, own.1, own.2⟩
def placeOf (own : Own) : ℕ := number ((own.1.drop 1).take 4)
def sharedOf (files : ProofFiles) : Shared := ⟨files.names, files.safeguardNames, files.batch⟩
/-- The file of the client at this place and, if its request has bits, the opening of this place among those of all. -/
def ownAt (requests : List Asked) (package : ℕ → ℕ × Option Bytes) (all : Option (ProofFiles × List Bytes × List ℕ)) (place : ℕ) : Own :=
  ((package place).2.getD [], if (requests[place]?.bind (·.bits)).isSome then all.elim [] (cutTo (some place) ·.2.1) else [])
/-- A simulator opens the places of marked requests with bits, one by one, and is told the bits. -/
def openEach {State : Type} (opens : State → (place : ℕ) → (bits : List ℕ) → PMF (Option (ProofFiles × List Bytes × List ℕ) × State)) : List (Asked × ℕ) → State → PMF (List (List Bytes) × State)
  | [], state => .pure ([], state)
  | member :: rest, state => (if member.1.bits.isSome then opens state member.2 member.1.bits.toList else .pure (none, state)).bind fun one => (openEach opens rest one.2).map fun more => (one.1.elim [] (·.2.1) :: more.1, more.2)
/-- **The relation**: the reply is valid at the request's score, and the bits, if any, are the verdict. -/
def relation {Key Mode Weights Safeguard : Type} (key : Key → Mode) (Valid : Mode → Weights → List Token → List Token → Prop) (IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop)
    (Admits : Mode → List ClientRequest → Prop) : Relation Key Weights Safeguard Asked Unit where
  holds name weights safeguard asked := let prompt := asked.score :: asked.words; Valid (key name) weights prompt asked.reply ∧ ∀ bits ∈ asked.bits, IsVerdict (key name) weights safeguard prompt asked.reply bits
  takes name asked := Admits (key name) [asked.client]
  shown _ _ _ _ := ()
/-- For batches: the key's mode admits the list, and nothing more shows. -/
abbrev batchRelation {Key Mode Weights Safeguard : Type} (key : Key → Mode) (Valid : Mode → Weights → List Token → List Token → Prop) (IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop)
    (Admits : Mode → List ClientRequest → Prop) : Relation Key Weights Safeguard (BatchOf Asked) Unit :=
  (relation key Valid IsVerdict Admits).inBatches (fun name requests => Admits (key name) (requests.map Asked.client)) fun _ _ _ _ => ()

/-! ## The verifier holds the index -/

section
variable {Mode Weights Safeguard Key : Type} (modes : Modes Mode Weights Safeguard ℕ) (part : Committed modes.Name Safeguard) (Fits : Mode → List Token → List Token → Prop)
  (provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode)
def direct : Argument 256 Key Weights Safeguard Asked := let A := Keyed.argument modes part Fits provider fun name => (key name, 0)
  { A with
    ProverKey := Mode
    VerifierKey := Mode
    index := .pure (some (((), ()), fun name => (key name, key name)))
    prove := fun mode st asked => A.prove (mode, asked.score) st asked.request
    verify := fun mode model safeguard asked => A.verify (mode, asked.score) model safeguard asked.request }
def directLinks : Linking (direct modes part Fits provider key) := let L := Keyed.linking modes part Fits provider fun name => (key name, 0)
  { L with verifyOn := fun mode model safeguard link asked => L.verifyOn (mode, asked.score) model safeguard link asked.request }
/-- **Step 6 for a batch**: the service proves it, opens the bits of all places to itself, and gives each client those of its own. -/
def directBatches : Batching (direct modes part Fits provider key) where
  Shared := Shared
  Own := Own
  prove mode st requests := ruled do
    let service := provider.service st.weights st.safeguard
    let (file, package, state) ← service.batch st.state mode (requests.map Asked.client)
    let (bits, state) ← service.part state st.batches ()
    pure ((sharedOf file.1, ownAt requests package bits), { st with state, batches := st.batches + 1 })
  proof := proofFor
  place := placeOf
/-- **The simulator** runs that of the service on the marked requests. It tells it that they are served, their places and their bits, and repeats its first answer to a repeated query. -/
def directSimulator (inner : BySlot Mode) (turns : ℕ) : ((directBatches modes part Fits provider key).linking (directLinks modes part Fits provider key)).Simulator Unit where
  State := inner.State × QueryLog × ℕ
  start := (inner.start turns).map fun (commitment, files, state) => let one := files.headD CodeToy.Argument.noFiles
    some (((((), ()), fun name => (key name, key name)), cut (headLength modes.model) (commitment, one.weights), cut (headLength part) (one.safeguardCommitment, one.safeguardWeights)), state, [], 0)
  answer := fun (state, log, turn) input => (inner.query state input).map fun (answer, state) =>
    let answer := (ProofService.firstAnswer log input).getD answer
    (answer, state, log ++ [(input, answer)], turn)
  prove := fun (state, log, turn) (name, batch) _ => let marked := BatchOf.marked batch
    (inner.batch state (some (key name)) (marked.map (·.1.client)) (some (marked.map fun _ => true, marked.map (·.2)))).bind fun (file, package, state) =>
      (openEach (fun state place bits => inner.part state turn (some place) (some bits)) marked state).map fun (bits, state) =>
        ((sharedOf ((file.bind (·.getLeft?)).elim CodeToy.Argument.noFiles (·.1)), bits.zipIdx.map fun one => (((package one.2).bind (·.2)).getD [], one.1)), state, log, turn + 1)
  renew := fun (state, log, turn) => (inner.batch state none [] none).map fun (file, _, state) => (linkOf modes part ((file.bind (·.getRight?)).getD []), state, log, turn + 1)
end

/-! ## The indexer commits to the index -/

variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M}
section
variable (X : Sealing (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode) (index : Det (Key → Paths.Indexed Tag))
def indexedBy (rule : HashRule) : Argument 256 Key Weights Safeguard Asked := let A := Indexed.argumentBy X part Fits provider (fun name => (key name, 0)) index rule
  { A with
    ProverKey := Mode × Paths.Indexed Tag
    VerifierKey := Mode × Tag × Bytes
    index := (Indexed.reading rule index).bind fun made => .pure (some (((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)))
    prove := fun pk st asked => A.prove ((pk.1, asked.score), pk.2) st asked.request
    verify := fun vk model safeguard asked => A.verify ((vk.1, asked.score), vk.2) model safeguard asked.request }
def indexedLinksBy (rule : HashRule) : Linking (indexedBy X part Fits provider key index rule) := let L := Indexed.linkingBy X part Fits provider (fun name => (key name, 0)) index rule
  { L with verifyOn := fun vk model safeguard link asked => L.verifyOn ((vk.1, asked.score), vk.2) model safeguard link asked.request }
/-- The openings of the index go into the shared part. -/
def pasted (mode : Mode) (made : Paths.Indexed Tag) (model safeguard : Sealed) (shared : Shared) : Det Shared :=
  (Indexed.pasted X part mode made model safeguard (proofFor shared ([], []))).bind fun proof => .done { shared with batch := proof.batch }
abbrev tagged (place : Mode × Tag → M) (key : Key → Mode) (name : Key × Tag) : M := place (key name.1, name.2)
def indexedBatchesBy (rule : HashRule) : Batching (indexedBy X part Fits provider key index rule) where
  Shared := Shared
  Own := Own
  prove pk st requests := ((directBatches modes part Fits provider (tagged place key)).prove (place (pk.1, pk.2.tag)) st.2 requests).bind fun out =>
    (Indexed.reading rule (pasted X part pk.1 pk.2 st.1.1 st.1.2 out.1.1)).bind fun shared => .pure ((shared, out.1.2), st.1, out.2)
  proof := proofFor
  place := placeOf
open CommitAndProve.Preprocessing.Wrap (on) in
def indexedSimulator {rule} (S : ((directBatches modes part Fits provider (tagged place key)).linking (directLinks modes part Fits provider (tagged place key))).Simulator Unit) :
    ((indexedBatchesBy X part Fits provider key index rule).linking (indexedLinksBy X part Fits provider key index rule)).Simulator Unit where
  State := (Key → Paths.Indexed Tag) × (Sealed × Sealed) × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, batch) _ => (S.prove st ((name, (made name).tag), batch) ()).bind fun out =>
    (on S.answer (pasted X part (key name) (made name) heads.1 heads.2 out.1.1) out.2).map fun (shared, _, st) => ((shared, out.1.2), made, heads, st)
  renew := fun (made, heads, st) => (S.renew st).map fun out => (out.1, made, ((heads.1.1, out.1.1.1), (heads.2.1, out.1.1.2)), out.2)
end

/-! ## A key for each commitment -/

variable (Y : Outer (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode) (index : Det (Key → Paths.Indexed Tag))
abbrev below := indexedLinksBy Y.inner part Fits (Once.serving Y part provider) key index endRule
abbrev belowBatches := indexedBatchesBy Y.inner part Fits (Once.serving Y part provider) key index endRule
/-- The commit keys of Once.ahead. -/
def ahead : CommitKeys (below Y part Fits provider key index) := { Once.ahead Y part Fits provider (fun name => (key name, 0)) index with }
/-- **The argument with its links and batches, extractor and simulator.** -/
def batched (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard)
    (inner : BySlot M) (turns : ℕ) : Batched 256 Key Weights Safeguard Asked Unit := let P := Once.serving Y part provider
  (ahead Y part Fits provider key index).batched (belowBatches Y part Fits provider key index) ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
    (indexedSimulator Y.inner part Fits P key index (directSimulator modes part Fits P (tagged place key) inner turns))
end KL.Keyed.InBatches
