-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WorkFiles.lean: the compiled service is complete where searches find, if all attempts, also the one-time ones, have proofs of work.
The texts of Face/CompileCompleteWhereFound, FaceProof/ProverGeneral and FaceProof/CompileCompleteWhereFound, with AcceptedWhereFound in the one-time proofs. -/
import FaceProof.CompileCompleteWhereFound
set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped Classical
namespace FlashProve.Compiler
attribute [-simp] evaluate_hash

section files
variable {Name Secret Weights Safeguard Verdict : Type} (h : Hash)

/-- Committed.Accepts, on the paths on which searches find. -/
def Committed.Found [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover) (copy : ℕ)
    (next : List (Name × TreeShape × Leaves) → Bytes × Bytes → Prop) : Prop :=
  1 ≤ copy ∧ copy ≤ part.copies ∧ copy < 2 ^ 32 ∧ part.sealName ≠ part.anchor.1 ∧ ∀ root point, root.length = 32 → point.length = 32 →
    let (salt, answer) := part.answer string prover.secret prover.randomness point
    salt.length = 32 ∧ answer.length = part.answerLength ∧
    (∀ second, ∃ next, (prover.attempts string root point second).2 = .answer [part.sealName] [0] false next) ∧
    (prover.attempts string root point).AcceptedWhereFound (part.rounds string)
    [(part.anchor.1, part.anchor.2, part.leaf string prover.secret prover.randomness),
      (part.sealName, part.sealShape, part.sealLeaf string prover.secret prover.randomness root point)] fun options (index, values) result =>
      options.all (·.toNat ≤ 1) ∧ result = index ∧ index.length = part.indexLength ∧ (values copy).length = part.valuesLength ∧
      part.linked index copy (values copy) ∧ next [(part.copy.1, part.copy.2, prover.copy string copy)] (index, values copy)

section
variable (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (prover : protocol.Prover)
def Protocol.BatchFound (property : protocol.Outcome → Prop) : Prop := prover.free.length = 32 ∧
  ∀ string, Coins protocol.randomString.length string → protocol.model.Found string committers.model prover.copy fun oracles model =>
    let batch more safeguard := (prover.attempts string model safeguard).AcceptedWhereFound (protocol.rounds string · model safeguard)
      (oracles ++ more) fun _ _ => property
    (protocol.safeguard = none → batch [] ([], [])) ∧ ∀ part mem, Committed.Found part string (committers.safeguard part mem) prover.copy batch

/-- Protocol.Accepts with them. -/
def Protocol.SlotFound (slot : ℕ) : Prop := let seat := prover.seat slot
  slot < protocol.slots ∧ slot < 2 ^ 32 ∧ seat.salt.length = 40 ∧ seat.replySalt.length = 40 ∧ seat.replyMask.length = 20 ∧
    protocol.BatchFound committers prover fun outcome => seat.masks.length = protocol.maskLength outcome ∧
      protocol.holds false outcome slot seat.masks (some seat.replyMask) seat.prompt seat.output

end

theorem Committed.Found.check (finds : SearchesFind h) [DecidableEq Name] {part : Committed Name Secret} {string : List Bytes} {prover : part.Prover} {copy : ℕ}
    {next : List (Name × TreeShape × Leaves) → Bytes × Bytes → Prop} (accepts : part.Found string prover copy next) :
    let release := (part.release string prover).evaluate h
    ∃ oracles, next oracles (release.data copy) ∧ release.trees copy = treesOf h oracles ∧
      Check.at h (part.check string release.commitment release.weightsFile (release.namesFile copy) none) =
        some ⟨(release.statement copy).evaluate h, rootsOf h oracles, release.data copy⟩ := by
  obtain ⟨low, high, few, apart, accepted⟩ := accepts
  simp only [Committed.release, evaluate_bind, evaluate_pure, evaluate_mapM]
  generalize ha : (part.anchor.2.build (part.leaf string prover.secret prover.randomness)).evaluate h = anchor
  generalize hc : (List.range part.copies).map (fun i => (part.copy.2.build (prover.copy string (i + 1))).evaluate h) = copies
  generalize hd : copies.map (fun tree => (hash (tagged 21 tree.root)).evaluate h) = digests
  have tree : copies.getD (copy - 1) default = (part.copy.2.build (prover.copy string copy)).evaluate h := by
    simp [← hc, List.getD, show copy - 1 < part.copies by omega, show copy - 1 + 1 = copy by omega]
  have count : digests.length = part.copies := by simp [← hd, ← hc]
  have long : ∀ d ∈ digests, d.length = 32 := by simp [← hd]
  have path := checkPaths_neighbours h long (places := [copy - 1]) (by simp; omega)
  have digest : digests.getD (copy - 1) [] = (hash (tagged 21 (copies.getD (copy - 1) default).root)).evaluate h := by
    have : copy - 1 < copies.length := by simp [← hc]; omega
    simp [← hd, List.getD, this]
  rw [count, List.map_singleton, digest] at path
  have anchorLong : anchor.root.length = 32 := ha ▸ TreeShape.length_root h _ _
  have copyLong : (copies.getD (copy - 1) default).root.length = 32 := tree ▸ TreeShape.length_root h _ _
  obtain ⟨saltLong, answerLong, first, accepted⟩ := accepted anchor.root _ anchorLong (part.length_point h anchor.root)
  have unsealed := part.at_unseal h (leaf := part.sealLeaf string prover.secret prover.randomness anchor.root ((part.point anchor.root).evaluate h))
    anchorLong saltLong answerLong rfl
  generalize hp : (part.point anchor.root).evaluate h = point at *
  generalize hs : (part.sealShape.build (part.sealLeaf string prover.secret prover.randomness anchor.root point)).evaluate h = sealed at *
  have sealLong : sealed.root.length = 32 := hs ▸ TreeShape.length_root h _ _
  have written := accepted.write h finds part.label
    (part.configuration ++ part.fileHashes.evaluate h ++ · ++ sealed.root ++ top ((levels digests).evaluate h)) []
  simp only [treesOf, rootsOf, List.map_cons, List.map_nil, ha, hs, List.append_nil] at written
  obtain ⟨tail, opens⟩ := Attempts.write_opens h first (trees := [(part.anchor.1, anchor), (part.sealName, sealed)]) (tree := sealed)
    (by simp [List.lookup, beq_false_of_ne apart]) true part.label
    (part.configuration ++ part.fileHashes.evaluate h ++ · ++ sealed.root ++ top ((levels digests).evaluate h))
  generalize DeterministicOracleAlgorithm.evaluate h ((prover.attempts string _ _).write _ _ _ _) = w at written opens ⊢
  obtain ⟨options, proof, ⟨index, values⟩, kept⟩ := w
  replace unsealed := unsealed tail
  dsimp only at opens unsealed
  rw [← opens] at unsealed
  obtain ⟨two, result, ⟨bits, rfl, indexLong, valuesLong, linked, more⟩, reads⟩ := written
  dsimp only at *
  refine ⟨_, more, by simp only [treesOf, List.map_singleton, tree], ?_⟩
  have head : (options ++ sealed.root ++ top ((levels digests).evaluate h) ++ result ++ proof).take (66 + part.indexLength) =
      options ++ sealed.root ++ top ((levels digests).evaluate h) ++ result :=
    List.take_left' (by simp [two, sealLong, length_top h long, indexLong]; omega)
  rw [head]
  try simp only [List.append_assoc] at reads
  simp only [Committed.check, Check.at_bind, Reading.at_whole, Reading.at_bind, List.append_assoc, Reading.at_read_append h two,
    Reading.at_read_append h sealLong, unsealed, Reading.at_read_append h (length_top h long), Reading.at_read_append h indexLong,
    Option.bind_some, Reading.at_liftM, Reading.at_guard, bits, and_self, reduceIte, reads, Reading.at_pure, finished_some,
    Reading.at_read_append h (length_of_littleEndian 4 copy), Reading.at_read_append h copyLong, number_littleEndian few, low, path,
    Reading.at_read_all h valuesLong, linked, rootsOf, List.map_singleton, ← tree]

/-- The same for a part that may be absent. -/
theorem found_optional (finds : SearchesFind h) [DecidableEq Name] (optional : Option (Committed Name Secret)) (prover : ∀ part, optional = some part → part.Prover)
    {string : List Bytes} {copy : ℕ} {next : List (Name × TreeShape × Leaves) → Bytes × Bytes → Prop}
    (absent : optional = none → next [] ([], [])) (present : ∀ part mem, Committed.Found part string (prover part mem) copy next) :
    let release := (optional.pelim (pure {}) fun part mem => part.release string (prover part mem)).evaluate h
    ∃ oracles, next oracles (release.data copy) ∧ release.trees copy = treesOf h oracles ∧
      Check.at h (match optional with
        | some part => part.check string release.commitment release.weightsFile (release.namesFile copy) none
        | none => pure { statement := List.replicate 96 0, roots := [], data := ([], []) }) =
        some ⟨(release.statement copy).evaluate h, rootsOf h oracles, release.data copy⟩ := by
  cases optional with
  | none => exact ⟨[], absent rfl, rfl, rfl⟩
  | some part => exact (present part rfl).check h finds

variable {protocol : Protocol Weights Safeguard Verdict} {committers : protocol.Committers} {prover : protocol.Prover}

theorem Protocol.BatchFound.checkBatch (finds : SearchesFind h) {property : protocol.Outcome → Prop} (accepts : protocol.BatchFound committers prover property)
    (seals : List Bytes) (client : Bytes) :
    let written := (protocol.writeBatch committers prover seals true).evaluate h
    written.2.1 = (levels (seals.map fun sealed => (hash (tagged 22 sealed)).evaluate h)).evaluate h ∧ ∃ outcome, property outcome ∧
      Check.at h (protocol.checkBatch (protocol.commitment h committers, written.1.safeguardCommitment)
        { written.1 with client := client } (none, none)) = some (top written.2.1, outcome) := by
  obtain ⟨free, accepts⟩ := accepts
  obtain ⟨oracles, ⟨plain, guarded⟩, trees, model⟩ := (accepts _ (coins_drawString h _)).check h finds
  rw [Committed.release_commitment] at model
  simp only [Protocol.writeBatch, Protocol.release, evaluate_bind, evaluate_pure, evaluate_mapM, true_and]
  generalize (protocol.model.release _ committers.model).evaluate h = first at *
  obtain ⟨more, batch, trees', safeguard⟩ := found_optional h finds protocol.safeguard committers.safeguard plain guarded
  generalize DeterministicOracleAlgorithm.evaluate h (protocol.safeguard.pelim _ _) = second at *
  generalize hl : seals.map _ = digests
  have long : ∀ d ∈ digests, d.length = 32 := by simp [← hl]
  have written := batch.write h finds protocol.label (protocol.configuration ++ protocol.model.fileHashes.evaluate h ++
    (first.statement prover.copy).evaluate h ++ · ++
    (top ((levels digests).evaluate h) ++ prover.free ++ (second.statement prover.copy).evaluate h)) []
  rw [treesOf, rootsOf, List.map_append, List.map_append, ← treesOf, ← treesOf, ← rootsOf, ← rootsOf, ← trees, ← trees'] at written
  generalize DeterministicOracleAlgorithm.evaluate h (Attempts.write (Name := protocol.Name) _ _ _ _ _) = w at written ⊢
  obtain ⟨two, outcome, holds, reads⟩ := written
  refine ⟨outcome, holds, ?_⟩
  simp only [List.append_assoc, List.append_nil] at reads
  simp only [Protocol.checkBatch, Check.at_bind, Check.at_liftM, Option.bind_some, model]
  refine (congrArg (Option.bind · _) (Eq.trans (congrArg _ ?_) safeguard)).trans ?_
  · generalize protocol.safeguard = optional; cases optional <;> rfl
  simp only [Reading.at_whole, Reading.at_bind, List.append_assoc, Reading.at_read_append h two, Reading.at_read_append h free,
    Reading.at_read_append h (length_top h long), Option.bind_some, Reading.at_liftM, reads, Reading.at_pure, finished_some]

theorem Protocol.BatchFound.prove (finds : SearchesFind h) {property : protocol.Outcome → Prop}
    (accepts : protocol.BatchFound committers prover property) (name : ℕ → Bytes) :
    ∃ (files : ProofFiles) (root : Bytes) (outcome : protocol.Outcome) (path : ℕ → Bytes), property outcome ∧
      (∀ client, Check.at h (protocol.checkBatch (protocol.commitment h committers, files.safeguardCommitment)
        { files with client := client } (none, none)) = some (root, outcome)) ∧
      ∀ slot, let seat := prover.seat slot
        let seals := sealsWhereFound h protocol prover name slot
        (∃ client, ((protocol.prove committers prover name).evaluate h slot).1 = { files with client := client }) ∧
        (slot < protocol.slots → (protocol.prove committers prover name).evaluate h slot =
          ({ files with client := [0] ++ (littleEndian 4 slot ++ (seals.2.1 ++ seals.2.2 ++ (seat.salt ++ (seat.masks ++
              (seat.replySalt ++ (seat.replyMask ++ path slot)))))) },
            littleEndian 4 slot ++ (seals.1 ++ seals.2.1 ++ (seat.verdictSalt ++ (seat.verdictMasks ++ path slot)))) ∧
          Reading.at h (checkPaths protocol.slots root [(slot, (hash (tagged 22 (seals.1 ++ seals.2.1 ++ seals.2.2))).evaluate h)])
            (path slot) = some ((), [])) := by
  simp only [Protocol.prove, evaluate_bind, evaluate_pure, evaluate_mapM]
  generalize hs : List.map (fun x : Bytes × Bytes × Bytes => x.1 ++ x.2.1 ++ x.2.2) _ = seals
  obtain ⟨slots, outcome, holds, checked⟩ := accepts.checkBatch h finds seals []
  refine ⟨_, _, outcome, fun slot => neighbours ((protocol.writeBatch committers prover seals true).evaluate h).2.1 [slot], holds,
    fun _ => checked, fun slot => ⟨⟨_, rfl⟩, fun lt => ⟨?_, ?_⟩⟩⟩
  · simp [List.getD, lt, sealsWhereFound]
  · rw [slots]
    exact checkPaths_one h (by simp [← hs]) (by simp) lt (by simp [← hs, List.getD, lt, sealsWhereFound])

theorem Protocol.SlotFound.checkClient (finds : SearchesFind h) {slot : ℕ} (accepts : protocol.SlotFound committers prover slot)
    (name : ℕ → Bytes) :
    Check.at h (protocol.checkClient false
      ((protocol.model.commit protocol.randomString committers.model.secret committers.model.randomness).evaluate h)
      (prover.seat slot).prompt (prover.seat slot).output ((protocol.prove committers prover name).evaluate h slot).1) = some () := by
  obtain ⟨lt, few, salt, replySalt, replyMask, batch⟩ := accepts
  obtain ⟨files, root, outcome, path, ⟨masks, holds⟩, checked, slots⟩ := batch.prove h finds name
  obtain ⟨made, leads⟩ := (slots slot).2 lt
  obtain ⟨-, a, b⟩ := length_sealsWhereFound h (prover := prover) name slot
  generalize hs : sealsWhereFound h protocol prover name slot = seals at made leads a b
  obtain ⟨request, named, verdict⟩ := seals
  simp only [sealsWhereFound, Protocol.seals, evaluate_bind, evaluate_pure, Prod.mk.injEq] at hs
  obtain ⟨rfl, -, -⟩ := hs
  have other : (named ++ verdict).length = 64 := by simp [a, b]
  rw [List.append_assoc] at leads
  rw [made]
  simp only [Protocol.checkClient, Check.at_bind, checked, Option.bind_some, Reading.at_whole, Reading.at_bind,
    Reading.at_read_append h (show [0].length = 1 from rfl), Reading.at_read_append h (length_of_littleEndian 4 slot),
    Reading.at_read_append h other, Reading.at_read_append h salt, Reading.at_read_append h masks, reduceIte,
    Reading.at_read_append h replySalt, Reading.at_read_append h replyMask, Reading.at_liftM, Reading.at_pure, number_littleEndian few,
    leads, Reading.at_guard, holds, finished_some]

end files

section
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}
  (provers : Provers family Secrets Tape) (claims : ServiceClaims T) (provider : T.Provider) (weights : T.Weights)

/-- **Completeness of the honest provers where searches find**: Provers.Complete with these words. No hash function occurs. -/
def Provers.CompleteFound (property : ∀ mode, (ℕ → Seat) → (family.protocol mode).Outcome → Prop) : Prop :=
  ∀ mode sent, claims.limits.admits mode sent → ∀ randomness tape,
    let requests := sent.map (claims.claimed (claims.claimChoice provider) weights mode)
    let committers := provers.committers mode (provers.secrets provider weights) randomness
    let prover := provers.strategy mode (provers.secrets provider weights) randomness tape (requests.map fun request => (request.prompt, request.output))
    (family.protocol mode).BatchFound committers prover (property mode prover.seat) ∧
    ∀ i request, requests[i]? = some request → let slot := provers.slot tape i
      slot < (family.protocol mode).slots ∧ (claims.relation mode weights request.prompt request.output →
        (prover.seat slot).prompt = request.prompt ∧ (prover.seat slot).output = request.output ∧ (family.protocol mode).SlotFound committers prover slot)

end

namespace Proof
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}
  (provers : Provers family Secrets Tape) (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles family Tape) (provider : T.Provider)

theorem family_acceptsFound {mode : T.Mode} (weights : T.Weights) (randomness : T.Randomness) (tape : Tape mode) (requests names slot) (hash : Hash) (finds : SearchesFind hash)
    (accepts : (family.protocol mode).SlotFound (provers.committers mode (provers.secrets provider weights) randomness)
      (provers.strategy mode (provers.secrets provider weights) randomness tape requests) slot) :
    let service := Protocols.compile family provers nextToken claims other
    let seat := (provers.strategy mode (provers.secrets provider weights) randomness tape requests).seat slot
    let files := (provers.prove mode (provers.secrets provider weights) randomness tape requests names).evaluate hash slot
    service.accepts hash mode ((service.commit mode weights randomness).evaluate hash) seat.prompt seat.output (other.asProof files.1) = true := by
  intro service seat files
  have kept := accepts.checkClient hash finds names
  have commit := commit_congr (family.shared mode) (provers.shared mode (provers.secrets provider weights) randomness)
  rw [(provers.holds provider weights randomness).1, (provers.holds provider weights randomness).2] at commit
  have same : (family.protocol mode).checkClient false ((service.commit mode weights randomness).evaluate hash) seat.prompt seat.output
      ((family.protocol mode).files (family.proof mode (other.asProof files.1))) =
      (family.protocol mode).checkClient false ((service.commit mode weights randomness).evaluate hash) seat.prompt seat.output files.1 := by
    rw [other.readBack]
    split
    · rfl
    · next plain =>
      rw [← family.shared mode] at plain
      exact checkClient_plain (protocol := family.protocol mode) (Option.not_isSome_iff_eq_none.1 plain) ..
  show ((family.protocol mode).verify _ _ _ _).evaluate hash = true
  unfold Protocol.verify
  rw [same]
  have yes : ((family.protocol mode).checkClient false ((service.commit mode weights randomness).evaluate hash) seat.prompt seat.output files.1).run.evaluate hash =
      some () := (congrArg (fun c : DeterministicOracleAlgorithm Commitment =>
        ((family.protocol mode).checkClient false (c.evaluate hash) seat.prompt seat.output files.1).run.evaluate hash) commit).symm.trans kept
  simp only [evaluate_bind, evaluate_pure, yes, Option.isSome_some]

variable {provers claims other provider} {weights : T.Weights}

theorem provedFound {property} (complete : provers.CompleteFound claims provider weights property) {hash randomness mode file shown bitCheck}
    (made : Made provers claims other provider weights hash randomness (mode, file, shown) bitCheck) :
    ∃ sent tape names, claims.limits.admits mode sent ∧ let files := filesOf provers claims provider weights hash randomness mode sent tape names
      let prover := provers.strategy mode (provers.secrets provider weights) randomness tape (texts claims provider weights mode sent)
      bitCheck = ({ (files 0).1 with client := [] }, (List.range (family.protocol mode).slots).map fun slot => (files slot).2) ∧
      (∃ given, file = other.writers.withBatch given (files 0).1.batch) ∧
      ∀ own ∈ shown, ∃ slot < (family.protocol mode).slots, ∃ package, let request := claims.claimed (claims.claimChoice provider) weights mode own.1
        if claims.relation mode weights request.prompt request.output then own.2 = other.writers.withProof package (files slot).1 ∧
          (prover.seat slot).prompt = request.prompt ∧ (prover.seat slot).output = request.output ∧
          (family.protocol mode).SlotFound (provers.committers mode (provers.secrets provider weights) randomness) prover slot
        else own.2 = other.writers.withProof package (receipt ((Compiler.hash (tagged 9 (files 0).1.batch)).evaluate hash) (files slot).1) := by
  obtain ⟨sent, tape, names, admitted, bitCheck, file, packages⟩ := made
  refine ⟨sent, tape, names, admitted, bitCheck, file, fun own listed => ?_⟩
  obtain ⟨i, package, entry, written⟩ := packages own listed
  obtain ⟨claimed, related⟩ := text_at (claims := claims) (provider := provider) (weights := weights) (mode := mode) entry
  obtain ⟨low, seated⟩ := (complete mode sent admitted randomness tape).2 i _ claimed
  refine ⟨_, low, package, ?_⟩
  intro request
  split
  · next yes => exact ⟨written.trans (by rw [if_pos (related.2 yes)]), seated yes⟩
  · next no => exact written.trans (by rw [if_neg fun yes => no (related.1 yes)])

theorem family_completeFound {property} (complete : provers.CompleteFound claims provider weights property) (fit : other.Fit claims) :
    let service := Protocols.compile family provers nextToken claims other
    HoldsInEveryRun (service.service provider weights) claims.limits fun hash view => SearchesFind hash →
      service.ServesClients provider weights hash (view.onRequests (claims.claimed (claims.claimChoice provider) weights)) := by
  intro service run hash view mem finds
  obtain ⟨randomness, bitChecks, commitment, -, batches, -⟩ := kept provers nextToken claims other provider weights run hash view mem
  rw [publish_commitment] at commitment
  refine ⟨⟨randomness, fun _ => commitment⟩, fun mode file packages listed request package own => ?_⟩
  obtain ⟨⟨mode, file, shown⟩, seen, ⟨⟩⟩ := List.mem_map.1 listed
  obtain ⟨sentAs, among, ⟨⟩⟩ := List.mem_map.1 own
  obtain ⟨index, place⟩ := List.getElem?_of_mem seen
  obtain ⟨bitCheck, -, made⟩ := forall₂_at batches place
  obtain ⟨sent, tape, names, admitted, -, ⟨given, rfl⟩, each⟩ := provedFound complete made
  obtain ⟨slot, low, package, is⟩ := each sentAs among
  intro accepted
  split
  · next yes =>
    obtain ⟨written, prompt, output, accepts⟩ := (if_pos yes).mp is
    have batch := congrArg ProofFiles.batch (files_shared (provers.committers mode (provers.secrets provider weights) randomness)
      (provers.strategy mode (provers.secrets provider weights) randomness tape (texts claims provider weights mode sent)) names hash slot)
    refine ⟨?_, ?_⟩
    swap
    · have own := fit.inBatch mode given package (filesOf provers claims provider weights hash randomness mode sent tape names slot).1
      rw [show (filesOf provers claims provider weights hash randomness mode sent tape names slot).1.batch = _ from batch, ← written] at own
      exact own
    have kept := family_acceptsFound provers nextToken claims other provider weights randomness tape _ names slot hash finds accepts
    simp only [prompt, output] at kept
    simp only [accepted, written, show (view.onRequests _).commitment = _ from commitment]
    rwa [← other.written package] at kept
  · next no =>
    have written := (if_neg no).mp is
    have proof : T.proof sentAs.2 = other.asProof _ := written ▸ other.written ..
    refine ⟨verify_empty hash _ _ _ ?_, proof ▸ fit.receipt _ (receipt_length _ _ names hash (complete mode sent admitted randomness tape).1.1 low _)⟩
    exact (congrArg (fun p => ((family.protocol mode).files (family.proof mode p)).weights) proof).trans (files_written other mode _).1

end Proof
end FlashProve.Compiler
