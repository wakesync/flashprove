-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CompileComplete.lean: lemmas for the completeness of the compiled service: invariants of runs and the compiled files of a batch.
-/
import Face.CompileComplete
import FaceProof.CompileSound

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped Classical

namespace FlashProve.Compiler.Proof

theorem run_step {α : Type} (hash : Hash) : ∀ x : DeterministicOracleAlgorithm α, x.asExperimentStep.run hash = PMF.pure (x.evaluate hash)
  | .done _ => rfl
  | .query _ next => run_step hash (next _)

theorem mem_bind {α β : Type} {hash : Hash} {p : RandomizedOracleAlgorithm α} {k : α → RandomizedOracleAlgorithm β} {b : β}
    (mem : b ∈ ((p.bind k).run hash).support) : ∃ a ∈ (p.run hash).support, b ∈ ((k a).run hash).support := by
  rwa [VerifiableInference.run_bind, PMF.mem_support_bind_iff] at mem

theorem mem_step {α β : Type} {hash : Hash} {p : DeterministicOracleAlgorithm α} {k : α → RandomizedOracleAlgorithm β} {b : β}
    (mem : b ∈ ((p.asExperimentStep.bind k).run hash).support) : b ∈ ((k (p.evaluate hash)).run hash).support := by
  rwa [VerifiableInference.run_bind, run_step, PMF.pure_bind] at mem

theorem mem_done {α : Type} {hash : Hash} {a b : α} (mem : b ∈ ((RandomizedOracleAlgorithm.done a).run hash).support) : b = a :=
  (PMF.mem_support_pure_iff _ _).1 mem

/-- An invariant of view and state holds in every run. -/
theorem holds_of_invariant {I : Interface} (S : Service I) (limits : Limits I.Mode) (Inv : Hash → ServiceView I → S.State → Prop)
    (start : ∀ hash, ∀ x ∈ (S.start.run hash).support, Inv hash { commitment := x.1, published := x.2.1 } x.2.2)
    (log : ∀ hash view state queries samples, Inv hash view state → Inv hash { view with queryLog := queries, randomSamples := samples } state)
    (batch : ∀ hash view state (b : Batch I.Mode), limits.admits b.mode (b.members.map (·.1)) → Inv hash view state →
      ∀ made ∈ ((S.batch state b.mode (b.members.map (·.1))).run hash).support, Inv hash { view with batches := view.batches ++
        [(b.mode, made.1, (b.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, made.2.1 member.2))] } made.2.2)
    (part : ∀ hash view state index ask, Inv hash view state → ∀ made ∈ ((S.part state index ask).run hash).support,
      Inv hash { view with parts := view.parts ++ [(index, ask, made.1)] } made.2) :
    HoldsInEveryRun S limits fun hash view => ∃ state, Inv hash view state := by
  intro run hash
  have steps : ∀ (adversary : Adversary I) (n : ℕ) view state, Inv hash view state →
      ∀ last ∈ ((S.world.steps run.scheduler adversary n view state).run hash).support, ∃ state, Inv hash last state := by
    intro adversary
    induction adversary with
    | «stop» => exact fun n view state inv last mem => ⟨state, by rw [World.steps] at mem; exact mem_done mem ▸ inv⟩
    | query input next ih =>
      intro n view state inv last mem
      rw [World.steps] at mem
      exact ih _ _ _ _ (log _ _ _ _ _ inv) last mem
    | sample bound next ih =>
      intro n view state inv last mem
      rw [World.steps] at mem
      obtain ⟨draw, -, mem⟩ := mem_bind mem
      exact ih _ _ _ _ (log _ _ _ _ _ inv) last mem
    | askPart index ask next ih =>
      intro n view state inv last mem
      rw [World.steps] at mem
      obtain ⟨made, source, mem⟩ := mem_bind mem
      exact ih _ _ _ _ (part _ _ _ _ _ inv made source) last mem
    | nextBatch next ih =>
      intro n view state inv last mem
      cases n with
      | zero => exact ⟨state, by rw [World.steps] at mem; exact mem_done mem ▸ inv⟩
      | succ n =>
        rw [World.steps] at mem
        split at mem
        · exact ⟨state, mem_done mem ▸ inv⟩
        · next b e =>
          obtain ⟨shown, source, mem⟩ := mem_bind mem
          obtain ⟨made, inner, same⟩ := mem_bind source
          obtain rfl := mem_done same
          exact ih _ _ _ _ (batch _ _ _ b (run.fits view b e) inv made inner) last mem
  intro view mem
  obtain ⟨started, source, mem⟩ := mem_bind mem
  exact steps _ _ _ _ (start hash started source) view mem

section files
variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} (committers : protocol.Committers) (prover : protocol.Prover)
  (names : ℕ → Bytes) (hash : Hash)

theorem files_shared (slot : ℕ) : let files := (protocol.prove committers prover names).evaluate hash
    { (files slot).1 with client := [] } = { (files 0).1 with client := [] } := by
  simp only [Protocol.prove, evaluate_bind, evaluate_pure]

theorem files_slot {slot : ℕ} (few : slot < 2 ^ 32) :
    number (((((protocol.prove committers prover names).evaluate hash slot).1.client).drop 1).take 4) = slot := by
  simp only [Protocol.prove, evaluate_bind, evaluate_pure, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  rw [List.take_left' (length_of_littleEndian 4 slot), number_littleEndian few]

theorem receipt_length (free : prover.free.length = 32) {slot : ℕ} (low : slot < protocol.slots) (input : Bytes) :
    (receipt ((Compiler.hash input).evaluate hash) ((protocol.prove committers prover names).evaluate hash slot).1).client.length = 100 := by
  have batch : 34 ≤ ((protocol.prove committers prover names).evaluate hash slot).1.batch.length := by
    simp only [Protocol.prove, Protocol.writeBatch, evaluate_bind, evaluate_pure, evaluate_mapM, List.length_append, free]
    rw [length_top hash (by simp)]
    omega
  have client : 37 ≤ ((protocol.prove committers prover names).evaluate hash slot).1.client.length := by
    simp only [Protocol.prove, evaluate_bind, evaluate_pure, evaluate_mapM, List.length_append]
    simp [List.getD, low, Protocol.seals]
    omega
  simp only [receipt, List.length_append, length_hash, List.length_take, List.length_drop]
  omega

theorem verify_empty (commitment prompt output) {proof : protocol.Proof} (empty : (protocol.files proof).weights = []) :
    (protocol.verify commitment prompt output proof).evaluate hash = false := by
  have none : Check.at hash (protocol.checkClient false commitment prompt output (protocol.files proof)) = none := by
    simp [Protocol.checkClient, Protocol.checkBatch, Committed.check, empty, finished]
  simp only [Protocol.verify, evaluate_bind, evaluate_pure]
  exact congrArg Option.isSome none

end files

section service
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}
  (provers : Provers family Secrets Tape) (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles family Tape) (provider : T.Provider) (weights : T.Weights)

/-- The texts of a batch as claimed, and its compiled files. -/
abbrev texts (mode : T.Mode) (sent : List ClientRequest) : List (List Token × List Token) :=
  (sent.map (claims.claimed (claims.claimChoice provider) weights mode)).map fun request => (request.prompt, request.output)

abbrev filesOf (hash : Hash) (randomness : T.Randomness) (mode : T.Mode) (sent : List ClientRequest) (tape : Tape mode) (names : ℕ → Bytes) :=
  (provers.prove mode (provers.secrets provider weights) randomness tape (texts claims provider weights mode sent) names).evaluate hash

/-- A shown batch and its bit check are made of the compiled files of an admitted batch. -/
def Made (hash : Hash) (randomness : T.Randomness) (shown : Shown (T.interface (T.announcement provider))) (bitCheck : ProofFiles × List Bytes) : Prop :=
  ∃ sent tape names, claims.limits.admits shown.1 sent ∧ let files := filesOf provers claims provider weights hash randomness shown.1 sent tape names
    bitCheck = ({ (files 0).1 with client := [] }, (List.range (family.protocol shown.1).slots).map fun slot => (files slot).2) ∧
    (∃ file, shown.2.1 = other.writers.withBatch file (files 0).1.batch) ∧
    ∀ own ∈ shown.2.2, ∃ i package, sent[i]? = some own.1 ∧ own.2 = other.writers.withProof package
      (if ∃ text ∈ (texts claims provider weights shown.1 sent)[i]?, claims.relation shown.1 weights text.1 text.2 then (files (provers.slot tape i)).1
        else receipt ((Compiler.hash (tagged 9 (files 0).1.batch)).evaluate hash) (files (provers.slot tape i)).1)

def Kept (hash : Hash) (view : ServiceView (T.interface (T.announcement provider))) (randomness : T.Randomness) (bitChecks : List (ProofFiles × List Bytes)) : Prop :=
  let made := (family.offline.publish (provers.offline (provers.secrets provider weights) randomness)).evaluate hash
  view.commitment = made.1 ∧ (∃ published, view.published = other.writers.withFiles published made.2) ∧
  List.Forall₂ (Made provers claims other provider weights hash randomness) view.batches bitChecks ∧
  ∀ asked ∈ view.parts, ∀ part ∈ asked.2.2, ∃ given, ∃ bitCheck ∈ bitChecks[asked.1]?, part = other.writers.withBitCheck given bitCheck

theorem kept : HoldsInEveryRun ((Protocols.compile family provers nextToken claims other).service provider weights) claims.limits
    fun hash view => ∃ randomness bitChecks, Kept provers claims other provider weights hash view randomness bitChecks := by
  have all := holds_of_invariant ((Protocols.compile family provers nextToken claims other).service provider weights) claims.limits
    (fun hash view state => Kept provers claims other provider weights hash view state.1 state.2.1) ?_ (fun _ _ _ _ _ => id) ?_ ?_
  · exact fun run hash view mem => let ⟨state, is⟩ := all run hash view mem; ⟨_, _, is⟩
  · intro hash x mem
    obtain ⟨randomness, -, mem⟩ := mem_bind mem
    replace mem := mem_step mem
    obtain ⟨started, -, mem⟩ := mem_bind mem
    obtain rfl := mem_done mem
    exact ⟨rfl, ⟨_, rfl⟩, .nil, nofun⟩
  · rintro hash view ⟨randomness, bitChecks, state⟩ b admitted ⟨commitment, published, batches, parts⟩ made mem
    obtain ⟨tape, -, mem⟩ := mem_bind mem
    obtain ⟨⟨names, file, package, state'⟩, -, mem⟩ := mem_bind mem
    replace mem := mem_step mem
    replace mem := mem_step mem
    obtain rfl := mem_done mem
    refine ⟨commitment, published, List.rel_append batches (.cons ⟨_, tape, names, admitted, rfl, ⟨file, rfl⟩, ?_⟩ .nil), fun asked listed part is => ?_⟩
    · intro own listed
      obtain ⟨member, among, rfl⟩ := List.mem_map.1 listed
      have place := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 among).1
      exact ⟨member.2, package member.2, by simp [place], rfl⟩
    · obtain ⟨given, bitCheck, found, rfl⟩ := parts asked listed part is
      exact ⟨given, bitCheck, by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 found).1]; exact found, rfl⟩
  · rintro hash view ⟨randomness, bitChecks, state⟩ index ask ⟨commitment, published, batches, parts⟩ made mem
    obtain ⟨⟨answer, state'⟩, -, mem⟩ := mem_bind mem
    obtain rfl := mem_done mem
    refine ⟨commitment, published, batches, fun asked listed part is => ?_⟩
    rcases List.mem_append.1 listed with listed | listed
    · exact parts asked listed part is
    · obtain rfl := List.mem_singleton.1 listed
      obtain ⟨bitCheck, found, is⟩ := Option.bind_eq_some_iff.1 is
      obtain ⟨given, -, rfl⟩ := Option.map_eq_some_iff.1 is
      exact ⟨given, bitCheck, found, rfl⟩

theorem publish_commitment (hash : Hash) (randomness : T.Randomness) :
    ((family.offline.publish (provers.offline (provers.secrets provider weights) randomness)).evaluate hash).1 =
      (family.offline.model.commit family.offline.randomString weights (family.randomness randomness)).evaluate hash := by
  simp only [Protocol.publish, Protocol.release, evaluate_bind, evaluate_pure, Committed.release_commitment,
    (provers.holds provider weights randomness).1, (provers.holds provider weights randomness).2]

theorem files_written (mode : T.Mode) (files : ProofFiles) : let read := (family.protocol mode).files (family.proof mode (other.asProof files))
    read.weights = files.weights ∧ read.batch = files.batch ∧ read.client = files.client := by
  rw [other.readBack]
  split <;> exact ⟨rfl, rfl, rfl⟩

variable {provers claims other provider weights}

theorem text_at {mode : T.Mode} {sent : List ClientRequest} {i : ℕ} {request} (entry : sent[i]? = some request) :
    let claimed := claims.claimed (claims.claimChoice provider) weights mode request
    (sent.map (claims.claimed (claims.claimChoice provider) weights mode))[i]? = some claimed ∧
    ((∃ text : List Token × List Token, text ∈ (texts claims provider weights mode sent)[i]? ∧ claims.relation mode weights text.1 text.2) ↔
      claims.relation mode weights claimed.prompt claimed.output) := by
  simp [texts, entry]

theorem forall₂_at {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (all : List.Forall₂ R l m) :
    ∀ {index : ℕ} {a}, l[index]? = some a → ∃ b ∈ m[index]?, R a b := by
  induction all with
  | nil => simp
  | cons head _ ih =>
    rintro (_ | index) a e
    · cases e; exact ⟨_, rfl, head⟩
    · exact ih e

theorem safeguard_congr {Weights : Type} {a b : Protocol Weights Safeguard Verdict} (same : a = b) {x : a.Committers} {y : b.Committers} (held : x ≍ y)
    (part) (mem : b.safeguard = some part) : ∃ (own : Committed a.Name Safeguard) (mine : a.safeguard = some own), own.commit a.randomString (x.safeguard own mine).secret (x.safeguard own mine).randomness =
      part.commit b.randomString (y.safeguard part mem).secret (y.safeguard part mem).randomness := by
  subst same; rw [eq_of_heq held]; exact ⟨part, mem, rfl⟩

theorem publish_safeguard {Weights : Type} {protocol : Protocol Weights Safeguard Verdict} (committers : protocol.Committers) (hash : Hash)
    (some : 0 < protocol.model.copies) (part) (mem : protocol.safeguard = Option.some part) :
    ∃ copy rest, ((protocol.publish committers).evaluate hash).2 = copy :: rest ∧ copy.safeguardCommitment =
      (part.commit protocol.randomString (committers.safeguard part mem).secret (committers.safeguard part mem).randomness).evaluate hash := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero some.ne'
  simp only [Protocol.publish, Protocol.release, evaluate_bind, evaluate_pure, e, List.range'_succ, List.map_cons, ← Committed.release_commitment]
  refine ⟨_, _, rfl, ?_⟩
  generalize committers.safeguard = guards
  revert guards mem
  generalize protocol.safeguard = optional
  rintro rfl guards
  rfl

end service

end FlashProve.Compiler.Proof
