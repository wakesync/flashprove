-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Kept.lean: the release is computed once. Face's compiled service (Honest.service) computes both commitments again inside every
batch; here the same service keeps what the first computation gave (both releases without the names of trees, the string, the hashes of the public
files), and each batch starts from it. Under every hash function the two experiments have the same law (kept_run). On a table that holds the
release's answers a batch's program runs as the program from the kept values (writeBatch_on), also with prescribed values: this serves the simulator.
What a batch still asks of the release: the two heads of each secret (statementsOf), at inputs that are public since the start.
It says nothing of what the kept trees hide.
-/
import Face.CompilerHides
import Hide.Twin2.Replay

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference

local notation "Alg" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm

variable {α β : Type}

/-! ## 1. Algorithms under one hash function -/

theorem evaluate_bind (h : Hash) (f : α → Alg β) : ∀ x : Alg α, (x >>= f).evaluate h = (f (x.evaluate h)).evaluate h
  | .done _ => rfl
  | .query i k => evaluate_bind h f (k (h i))

theorem evaluate_pure (h : Hash) (a : α) : (pure a : Alg α).evaluate h = a := rfl

theorem step_run (h : Hash) : ∀ x : Alg α, x.asExperimentStep.run h = PMF.pure (x.evaluate h)
  | .done _ => rfl
  | .query i k => step_run h (k (h i))

theorem run_bind (h : Hash) (f : α → RA β) : ∀ x : RA α, (x >>= f).run h = (x.run h).bind fun a => (f a).run h
  | .done a => (PMF.pure_bind a fun a => (f a).run h).symm
  | .query _ k => run_bind h f (k _)
  | .sample _ k => by
    show (PMF.uniformOfFintype _).bind (fun d => ((k d) >>= f).run h) = ((PMF.uniformOfFintype _).bind _).bind _
    rw [PMF.bind_bind]; congr 1; funext d; exact run_bind h f (k d)

theorem run_pure (h : Hash) (a : α) : (pure a : RA α).run h = PMF.pure a := rfl

/-! ## 2. A release without names -/

variable {Name Secret Weights Safeguard Verdict : Type}

/-- What a batch takes over of one commitment. The trees stand without names, so the type is the same at all modes. -/
structure Bare where
  commitment : Commitment
  weightsFile : Bytes
  namesFile : ℕ → Bytes
  statement : ℕ → Alg Bytes
  trees : ℕ → List Tree
  data : ℕ → Bytes × Bytes

def bare (release : Release Name) : Bare :=
  ⟨release.commitment, release.weightsFile, release.namesFile, release.statement, fun copy => (release.trees copy).map (·.2), release.data⟩

def Bare.named (kept : Bare) (name : Name) : Release Name :=
  ⟨kept.commitment, kept.weightsFile, kept.namesFile, kept.statement, fun copy => (kept.trees copy).map (name, ·), kept.data⟩

theorem named_bare {release : Release Name} {name : Name} (one : ∀ copy, ∀ tree ∈ release.trees copy, tree.1 = name) :
    (bare release).named name = release := by
  obtain ⟨c, w, n, s, t, d⟩ := release
  simp only [bare, Bare.named, Release.mk.injEq, true_and, and_true, List.map_map]
  funext copy
  conv_rhs => rw [← List.map_id (t copy)]
  exact List.map_congr_left fun tree mem => Prod.ext (one copy tree mem).symm rfl

theorem release_trees [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (prover : part.Prover) (h : Hash) (copy : ℕ) :
    ∀ tree ∈ ((part.release string prover).evaluate h).trees copy, tree.1 = part.copy.1 := by
  simp only [Committed.release, evaluate_bind, evaluate_pure]
  intro tree mem
  rw [List.mem_singleton.1 mem]

theorem pelim_trees [DecidableEq Name] (string : List Bytes) : ∀ (o : Option (Committed Name Secret)) (f : ∀ part, o = some part → part.Prover)
    (h : Hash) (other : Name) (copy : ℕ), ∀ tree ∈ ((o.pelim (pure {}) fun part mem => part.release string (f part mem)).evaluate h).trees copy,
      tree.1 = (o.map (·.copy.1)).getD other
  | none, _, _, _, _ => fun _ mem => absurd mem List.not_mem_nil
  | some part, f, h, _, copy => release_trees part string (f part rfl) h copy

/-! ## 3. A batch from what is kept -/

variable (protocol : Protocol Weights Safeguard Verdict)

/-- What the service keeps of its release. -/
structure Kept where
  (model safeguard : Bare)
  string : List Bytes
  hashes : Bytes

/-- The names under which a batch reads the copies of the two secrets. Without a safeguard the second is not read. -/
def copyNames : protocol.Name × protocol.Name :=
  (protocol.model.copy.1, (protocol.safeguard.map (·.copy.1)).getD protocol.model.copy.1)

/-- The release, and again the string and the hashes of the model's public files, which the release has asked. -/
def keep (committers : protocol.Committers) : Alg Kept := do
  let both ← protocol.release committers
  let string ← drawString protocol.randomString
  let hashes ← protocol.model.fileHashes
  pure ⟨bare both.1, bare both.2, string, hashes⟩

/-- **The questions of a batch at public inputs**: for each secret the hash of the head of the weights file and the hash of the copy's number, root and
values. They are first asked in a batch, and anybody can ask them from the start on. -/
def statementsOf (kept : Kept) (copy : ℕ) : Alg (Bytes × Bytes) := do
  let model ← kept.model.statement copy
  let safeguard ← kept.safeguard.statement copy
  pure (model, safeguard)

/-- The tree of slots. -/
def slotsOf (seals : List Bytes) : Alg (List (List Bytes)) := do levels (← seals.mapM fun sealed => hash (tagged 22 sealed))

/-- The proof of a batch behind all questions on the release. -/
def writeRest (kept : Kept) (prover : protocol.Prover) (retry : Bool) (slots : List (List Bytes)) (statements : Bytes × Bytes) :
    Alg (ProofFiles × List (List Bytes) × protocol.Outcome) := do
  let before := protocol.configuration ++ kept.hashes ++ statements.1
  let after := top slots ++ prover.free ++ statements.2
  let attempts := prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)
  let (options, proof, outcome, _) ← attempts.write retry protocol.label (before ++ · ++ after)
    ((kept.model.trees prover.copy).map ((copyNames protocol).1, ·) ++ (kept.safeguard.trees prover.copy).map ((copyNames protocol).2, ·))
  pure (⟨kept.model.weightsFile, kept.model.namesFile prover.copy, options ++ top slots ++ prover.free ++ proof, [],
    kept.safeguard.commitment, kept.safeguard.weightsFile, kept.safeguard.namesFile prover.copy⟩, slots, outcome)

/-- Protocol.writeBatch from what is kept: slots ; pre ; rest. -/
def writeBatchFrom (kept : Kept) (prover : protocol.Prover) (seals : List Bytes) (retry : Bool) :
    Alg (ProofFiles × List (List Bytes) × protocol.Outcome) := do
  let slots ← slotsOf seals
  let statements ← statementsOf kept prover.copy
  writeRest protocol kept prover retry slots statements

/-- Protocol.prove from what is kept. -/
def proveFrom (kept : Kept) (prover : protocol.Prover) (name : ℕ → Bytes) : Alg (ℕ → ProofFiles × Bytes) := do
  let seals ← (List.range protocol.slots).mapM fun slot => protocol.seals (prover.seat slot) (name slot)
  let (files, slots, _) ← writeBatchFrom protocol kept prover (seals.map fun (request, name, verdict) => request ++ name ++ verdict)
    (retry := true)
  pure fun slot =>
    let seat := prover.seat slot
    let (request, name, verdict) := seals.getD slot default
    let client := [0] ++ littleEndian 4 slot ++ name ++ verdict ++ seat.salt ++ seat.masks ++ seat.replySalt ++ seat.replyMask
    let evidence := littleEndian 4 slot ++ request ++ name ++ seat.verdictSalt ++ seat.verdictMasks
    ({ files with client := client ++ neighbours slots [slot] }, evidence ++ neighbours slots [slot])

/-- Under a hash function the release is its form without names, named again. -/
theorem named_release (committers : protocol.Committers) (h : Hash) :
    ((bare ((protocol.release committers).evaluate h).1).named (copyNames protocol).1,
      (bare ((protocol.release committers).evaluate h).2).named (copyNames protocol).2) = (protocol.release committers).evaluate h := by
  simp only [evaluate_bind, evaluate_pure, Protocol.release]
  refine Prod.ext (named_bare (release_trees _ _ _ h)) (named_bare ?_)
  simp only [copyNames]
  exact pelim_trees _ _ _ h _

/-- Protocol.writeBatch behind its first line, in the text of Face. -/
def writeBatchBehind (both : Release protocol.Name × Release protocol.Name) (prover : protocol.Prover) (seals : List Bytes) (retry : Bool) :
    Alg (ProofFiles × List (List Bytes) × protocol.Outcome) := do
  let (model, safeguard) := both
  let slots ← levels (← seals.mapM fun sealed => hash (tagged 22 sealed))
  let before := protocol.configuration ++ (← protocol.model.fileHashes) ++ (← model.statement prover.copy)
  let after := top slots ++ prover.free ++ (← safeguard.statement prover.copy)
  let attempts := prover.attempts (← drawString protocol.randomString) (model.data prover.copy) (safeguard.data prover.copy)
  let (options, proof, outcome, _) ← attempts.write retry protocol.label (before ++ · ++ after)
    (model.trees prover.copy ++ safeguard.trees prover.copy)
  pure (⟨model.weightsFile, model.namesFile prover.copy, options ++ top slots ++ prover.free ++ proof, [],
    safeguard.commitment, safeguard.weightsFile, safeguard.namesFile prover.copy⟩, slots, outcome)

theorem writeBatch_eq (committers : protocol.Committers) (prover : protocol.Prover) (seals : List Bytes) (retry : Bool) :
    protocol.writeBatch committers prover seals retry = protocol.release committers >>= (writeBatchBehind protocol · prover seals retry) := rfl

theorem writeBatch_evaluate (committers : protocol.Committers) (prover : protocol.Prover) (seals : List Bytes) (retry : Bool) (h : Hash) :
    (protocol.writeBatch committers prover seals retry).evaluate h =
      (writeBatchFrom protocol ((keep protocol committers).evaluate h) prover seals retry).evaluate h := by
  rw [writeBatch_eq, evaluate_bind, ← named_release]
  simp only [writeBatchBehind, writeBatchFrom, writeRest, slotsOf, statementsOf, keep, evaluate_bind, evaluate_pure, Bare.named, bare]

theorem prove_evaluate (committers : protocol.Committers) (prover : protocol.Prover) (name : ℕ → Bytes) (h : Hash) :
    (protocol.prove committers prover name).evaluate h = (proveFrom protocol ((keep protocol committers).evaluate h) prover name).evaluate h := by
  simp only [Protocol.prove, proveFrom, evaluate_bind, writeBatch_evaluate]

/-! ## 4. Two services with the same law under a hash function -/

/-- A service whose state holds more, under an invariant, shows the same. -/
theorem steps_run {I : Interface} (h : Hash) (a b : Service I) (φ : b.State → a.State) (Inv : b.State → Prop)
    (batch : ∀ t, Inv t → ∀ mode requests,
      (a.batch (φ t) mode requests).run h = ((b.batch t mode requests).run h).map fun r => (r.1, r.2.1, φ r.2.2))
    (batchInv : ∀ t, Inv t → ∀ mode requests, ∀ r ∈ ((b.batch t mode requests).run h).support, Inv r.2.2)
    (part : ∀ t, Inv t → ∀ i ask, (a.part (φ t) i ask).run h = ((b.part t i ask).run h).map fun r => (r.1, φ r.2))
    (partInv : ∀ t, Inv t → ∀ i ask, ∀ r ∈ ((b.part t i ask).run h).support, Inv r.2)
    (scheduler : ServiceView I → Option (Batch I.Mode)) : ∀ (adversary : Adversary I) (remaining : ℕ) (view : ServiceView I) (t : b.State), Inv t →
      (a.world.steps scheduler adversary remaining view (φ t)).run h = (b.world.steps scheduler adversary remaining view t).run h
  | .stop, _, _, _, _ => rfl
  | .query x next, n, _, t, inv => steps_run h a b φ Inv batch batchInv part partInv scheduler (next (h x)) n _ t inv
  | .sample _ next, n, _, t, inv => by
    show (PMF.uniformOfFintype _).bind _ = (PMF.uniformOfFintype _).bind _
    congr 1; funext d
    exact steps_run h a b φ Inv batch batchInv part partInv scheduler (next d) n _ t inv
  | .nextBatch _, 0, _, _, _ => rfl
  | .nextBatch next, n + 1, view, t, inv => by
    simp only [World.steps]
    cases scheduler view with
    | none => rfl
    | some members =>
      simp only [Service.world, run_bind, bind_assoc, batch t inv, PMF.bind_map, PMF.bind_bind, run_pure, PMF.pure_bind]
      refine bind_congr_support fun r mem => ?_
      simp only [Function.comp, PMF.pure_bind]
      exact steps_run h a b φ Inv batch batchInv part partInv scheduler _ n _ _ (batchInv t inv _ _ r mem)
  | .askPart i ask next, n, view, t, inv => by
    simp only [World.steps, Service.world, run_bind, part t inv, PMF.bind_map]
    refine bind_congr_support fun r mem => ?_
    exact steps_run h a b φ Inv batch batchInv part partInv scheduler _ n _ _ (partInv t inv _ _ r mem)

theorem experiment_run {I : Interface} (h : Hash) (a b : Service I) (φ : b.State → a.State) (Inv : b.State → Prop)
    (start : a.start.run h = (b.start.run h).map fun r => (r.1, r.2.1, φ r.2.2))
    (startInv : ∀ r ∈ (b.start.run h).support, Inv r.2.2)
    (batch : ∀ t, Inv t → ∀ mode requests,
      (a.batch (φ t) mode requests).run h = ((b.batch t mode requests).run h).map fun r => (r.1, r.2.1, φ r.2.2))
    (batchInv : ∀ t, Inv t → ∀ mode requests, ∀ r ∈ ((b.batch t mode requests).run h).support, Inv r.2.2)
    (part : ∀ t, Inv t → ∀ i ask, (a.part (φ t) i ask).run h = ((b.part t i ask).run h).map fun r => (r.1, φ r.2))
    (partInv : ∀ t, Inv t → ∀ i ask, ∀ r ∈ ((b.part t i ask).run h).support, Inv r.2)
    (scheduler : ServiceView I → Option (Batch I.Mode)) (adversary : Commitment → I.Published → Adversary I) (count : ℕ) :
    (a.world.experiment scheduler adversary count).run h = (b.world.experiment scheduler adversary count).run h := by
  simp only [World.experiment, run_bind]
  show (a.start.run h).bind _ = (b.start.run h).bind _
  rw [start, PMF.bind_map]
  refine bind_congr_support fun r mem => ?_
  exact steps_run h a b φ Inv batch batchInv part partInv scheduler _ _ _ _ (startInv r mem)

/-! ## 5. The service that keeps its release -/

section general

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- What is kept, computed at a mode. -/
def keepAt (mode : T.Mode) (secrets : Secrets) (randomness : T.Randomness) : Alg Kept :=
  keep (protocol mode) (honest.committers mode secrets randomness)

/-- All modes compute the same. -/
theorem keepAt_first {admits sizes} (small : honest.Small admits sizes) (mode : T.Mode) (secrets : Secrets) (randomness : T.Randomness) :
    keepAt honest mode secrets randomness = keepAt honest honest.first secrets randomness :=
  congrArg (fun both : Σ protocol : Protocol T.Weights Safeguard Verdict, protocol.Committers => keep both.1 both.2)
    (small.oneRelease mode secrets randomness)

end general

section service

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- What Strategies.release publishes. -/
def published (copies : ℕ) (kept : Kept) : Commitment × List ProofFiles :=
  (kept.model.commitment, (List.range' 1 copies).map fun copy =>
    ⟨kept.model.weightsFile, kept.model.namesFile copy, [], [], kept.safeguard.commitment, kept.safeguard.weightsFile, kept.safeguard.namesFile copy⟩)

/-- **Honest.service with the release kept**: the text of Face/CompilerHides but for the state's first part and the two lines that use it. -/
def keptService (secrets : Secrets) : Service (proofsOnly T.Mode (List ProofFiles) Report) where
  State := Kept × T.Randomness × List (ProofFiles × List Bytes × List Report)
  start := do
    let randomness ← honest.sample
    let kept ← (keepAt honest honest.first secrets randomness).asExperimentStep
    pure ((published (protocol honest.first).model.copies kept).1, (published (protocol honest.first).model.copies kept).2, kept, randomness, [])
  batch := fun (kept, randomness, bitChecks) mode requests => do
    let tape ← honest.seededTape mode
    let texts := requests.map fun request => (request.prompt, request.output)
    let files ← (proveFrom (protocol mode) kept (honest.strategy mode secrets randomness tape texts) fun _ => littleEndian 32 0).asExperimentStep
    let shared := { (files 0).1 with client := [] }
    let seals (slot : ℕ) := if slot < (protocol mode).slots then
      (digestIn (files slot).2 4, digestIn (files slot).2 36, digestIn (files slot).1.client 37) else default
    let own (i : ℕ) := (honest.slot tape i,
      if ∃ text ∈ texts[i]?, honest.relation secrets mode text.1 text.2 then some (files (honest.slot tape i)).1.client else none)
    let evidence := (List.range (protocol mode).slots).map fun slot => (files slot).2
    pure ((shared, (shared.batch.drop 2).take 32, seals), own, kept, randomness,
      bitChecks ++ [(shared, evidence, honest.reports secrets mode requests (honest.slot tape))])
  part := fun (kept, randomness, bitChecks) batch _ => pure (bitChecks[batch]?, kept, randomness, bitChecks)

/-- **Under every hash function the two services show the same.** -/
theorem kept_run {admits sizes} (small : honest.Small admits sizes) (secrets : Secrets) (h : Hash)
    (scheduler : ServiceView (proofsOnly T.Mode (List ProofFiles) Report) → Option (Batch T.Mode))
    (adversary : Commitment → List ProofFiles → Adversary (proofsOnly T.Mode (List ProofFiles) Report)) (count : ℕ) :
    ((honest.service secrets).world.experiment scheduler adversary count).run h =
      ((keptService honest secrets).world.experiment scheduler adversary count).run h := by
  refine experiment_run h (honest.service secrets) (keptService honest secrets) (fun t => t.2)
    (fun t => t.1 = (keepAt honest honest.first secrets t.2.1).evaluate h) ?_ ?_ ?_ ?_ ?_ ?_ scheduler adversary count
  · simp only [Honest.service, keptService, run_bind, step_run, PMF.pure_bind, run_pure, PMF.map_bind, PMF.pure_map]
    congr 1; funext randomness
    simp only [Strategies.release, keepAt, keep, evaluate_bind, evaluate_pure, published, bare]
  · intro r mem
    simp only [keptService, run_bind, step_run, PMF.pure_bind, run_pure] at mem
    obtain ⟨randomness, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    rw [PMF.support_pure, Set.mem_singleton_iff] at mem
    subst mem
    rfl
  · rintro ⟨kept, randomness, bitChecks⟩ inv mode requests
    simp only at inv
    simp only [Honest.service, keptService, run_bind, step_run, PMF.pure_bind, run_pure, PMF.map_bind, PMF.pure_map]
    congr 1; funext tape
    rw [inv, ← keepAt_first honest small mode, Strategies.prove, prove_evaluate]
    rfl
  · rintro ⟨kept, randomness, bitChecks⟩ inv mode requests r mem
    simp only [keptService, run_bind, step_run, PMF.pure_bind, run_pure] at mem
    obtain ⟨tape, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    rw [PMF.support_pure, Set.mem_singleton_iff] at mem
    subst mem
    exact inv
  · rintro ⟨kept, randomness, bitChecks⟩ inv i ask
    simp only [Honest.service, keptService, run_pure, PMF.pure_map]
  · rintro ⟨kept, randomness, bitChecks⟩ inv i ask r mem
    have mem : r = (bitChecks[i]?, kept, randomness, bitChecks) := (PMF.mem_support_pure_iff _ _).1 mem
    subst mem
    exact inv

theorem kept_probWithValues {admits sizes} (small : honest.Small admits sizes) (secrets : Secrets) (values : BitString → Option Digest)
    (scheduler : ServiceView (proofsOnly T.Mode (List ProofFiles) Report) → Option (Batch T.Mode))
    (adversary : Commitment → List ProofFiles → Adversary (proofsOnly T.Mode (List ProofFiles) Report)) (count : ℕ) :
    ProbWithValues values ((honest.service secrets).world.experiment scheduler adversary count) =
      ProbWithValues values ((keptService honest secrets).world.experiment scheduler adversary count) := by
  funext event
  simp only [ProbWithValues, kept_run honest small]

end service

/-! ## 6. On a table that holds the release's answers -/

theorem evaluate_withValues (values : BitString → Option Digest) (h : Hash) : ∀ p : Alg α, (p.withValues values).evaluate h = p.evaluate (hashWithValues values h)
  | .done _ => rfl
  | .query x next => by
    simp only [DeterministicOracleAlgorithm.withValues, DeterministicOracleAlgorithm.evaluate, hashWithValues]
    cases values x with
    | some d => exact evaluate_withValues values h (next d)
    | none => exact evaluate_withValues values h (next (h x))

/-- **A batch's program on a table that holds the answers of "keep"** runs as the program from the kept values. The values v are prescribed beside the
table (the simulator's "unasked"). -/
theorem writeBatch_on (protocol : Protocol Weights Safeguard Verdict) (committers : protocol.Committers) (prover : protocol.Prover) (seals : List Bytes)
    (retry : Bool) (v : BitString → Option Digest) {T : Table} (asked : Asked T ((keep protocol committers).withValues v)) :
    ((protocol.writeBatch committers prover seals retry).withValues v).asExperimentStep.answeredBy Table.answer T =
      ((writeBatchFrom protocol ((keep protocol committers).evaluate (hashWithValues v (asHash T))) prover seals retry).withValues v).asExperimentStep.answeredBy
        Table.answer T := by
  haveI := lawful
  rw [← run_skipping _ (Within.refl T), ← run_skipping (DeterministicOracleAlgorithm.withValues v (writeBatchFrom _ _ _ _ _)) (Within.refl T)]
  congr 2
  simp only [keep, skip_bind, asked_bind] at asked
  obtain ⟨release, string, hashes, -⟩ := asked
  rw [writeBatch_eq]
  simp only [skip_bind, release.withValues, pure_bind, evaluate_withValues]
  rw [← named_release]
  simp only [writeBatchBehind, writeBatchFrom, writeRest, slotsOf, statementsOf, keep, skip_bind, skip_pure, string.withValues,
    hashes.withValues, pure_bind, bind_assoc, evaluate_withValues, evaluate_bind, evaluate_pure, Bare.named, bare]

end FlashProve.Compiler.Twin2
