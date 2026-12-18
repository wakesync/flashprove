-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexTwoRuns.lean: KL/IndexLinkRuns for several programs: the service with links serves clients and answers bit checks in every run. -/
import KL.IndexTwoLink
import KL.ByMode
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Troupe
open Function FlashProve FlashProve.Compiler VerifiableInference Counted CodeToy.Argument
open Spun (beside_zero held_after on_files)
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {I : Type} (C : Troupe p I) (L : PairLinks) (K : I → PairLinks) (first : C.Mode) (blank : C.Secrets) (V : C.Secrets → Prop) (trees : ℕ)
/-- Both commitments open to the secrets. -/
def Opens (x : C.Secrets) (hash : Hash) (c c' : Commitment) : Prop := let P := C.firstAt first
  (∃ r, c = (P.model.commit P.randomString x.1 r).evaluate hash) ∧ ∀ part ∈ P.safeguard, ∃ r, c' = (part.commit P.randomString x.2 r).evaluate hash
abbrev right (x : C.Secrets) (m : C.Mode) := (C.shift m.1).IsRight m.2 x.1.1 x.2.1
/-- What a run with links shows (KL/LinkRuns), at these secrets. -/
abbrev Shows (x : C.Secrets) (budget : LinkBudget) (hash : Hash) := ServesLinked (C.dressed first blank V trees) (C.later L first blank V trees) x (C.right x) hash budget (C.Opens first x hash)
theorem started (hash x mode) (r : C.S.Both C.H × Salts) : ((C.firstAt mode).release ((C.dressed first blank V trees).committers mode x r)).evaluate hash =
    ((C.firstAt first).release ((C.dressed first blank V trees).committers first x r)).evaluate hash := rfl
variable {C L K V} {w b n : ℕ} {g ε : ℝ≥0∞} (k : C.Steady w b n g ε) (k' : (C.atLink L K).Steady w b n g ε)
include k
theorem Steady.reportIsRight {x} {m : C.Mode} {requests i request} (met : C.Met x m requests) (entry : requests[i]? = some request) (rel : C.relation x.1 m request.prompt request.output) : RightReport (C.reports x m requests) i (C.right x m request.prompt request.output) := fun _ => by
  have lt : i < (C.room m.1).slots := (List.getElem?_eq_some_iff.1 entry).1.trans_le (met []).1
  have text : (System.texts requests).getD i ([], []) = (request.prompt, request.output) := by simp [System.texts, entry]
  have u := k.1 [] x; have z := u.each m.1
  have := ((C.crew [] x).at m.1).verdict_at (C.plan m.1) ((C.crew [] x).wit m.1) z.passes z.rights (u.branch m.1 x.1) (met []) lt (by rw [text]; exact rel)
  have e := (k.2 m.1 (C.S.full x.2.1 (C.W.index [] x)) (clip_clip _ _)).2 m.2 x.1.1
  erw [Guarded.bare_full x.2] at e
  rw [text] at this
  exact ⟨_, List.getElem?_map.trans (congrArg _ (List.getElem?_range lt)), Eq.mp (congrFun₃ e _ _ _).symm this⟩
set_option maxHeartbeats 1000000 in
theorem Steady.written_first (hash) (finds : SearchesFind hash) (x) (mode : C.Mode) (r : C.S.Both C.H × Salts) (tape : C.S.Reel C.H × Salts) (full : r.2.Full 32 ∧ tape.2.Full 40) (requests) (met : C.Met x mode requests) (names setup) :
    let honest := C.dressed first blank V trees; let files := (honest.prove mode x r tape (System.texts requests) names).evaluate hash
    (files 0).1.safeguardCommitment = setup.safeguardCommitment → Written honest (C.later L first blank V trees) x (C.right x) hash
      ((C.firstAt mode).commitment hash (honest.committers mode x r)) setup mode requests id files := by
  intro honest files same
  have all := k.complete ⟨C.Met x, 0, 0, 0⟩ x.2 x.1 (fun _ _ => id) mode requests met r tape
  dsimp only at all
  rw [show requests.map ((C.terms ⟨C.Met x, 0, 0, 0⟩).claimed ((C.terms ⟨C.Met x, 0, 0, 0⟩).claimChoice x.2) x.1 mode) = requests from List.map_id _] at all
  obtain ⟨batch, seated⟩ := all
  have fit slot := k.fitsBare mode x r.1 tape.1 (System.texts requests) slot
  have few : (C.room mode.1).slots < 2 ^ 32 := k.one.slots mode.1
  have marks (i) : (files i).1.weights.head? = some 0 ∧ (files i).1.safeguardWeights.head? = some 0 := ⟨files_mark.1 fun _ _ _ _ => rfl, files_mark.2 _ rfl fun _ _ _ _ => rfl⟩
  obtain ⟨outcome, holds, reads⟩ := (Iop.Proof.laidOutFoundBatch batch (fit 0 (Nat.zero_le _)) full fun _ => id).bitCheck hash finds rfl few.le
    (fun _ _ => ⟨(full.2 _).trans (by simp [zeroSalts, littleEndian]), writeLeaf_length _ _⟩) names 0
  choose! v hv using fun slot lt => (holds slot lt).2
  refine ⟨same, v, ?_, fun i request entry rel => ?_⟩
  · rw [beside_zero (f := { (files 0).1 with client := [] }) (marks 0).1, Protocol.bitCheckLinked, Check.at_bind, resolve_none _ { (files 0).1 with client := [] } (marks 0).1 (marks 0).2, Option.bind_some, ← same]
    have (l : List ℕ) (f : ℕ → Option ℕ) (h : ∀ i ∈ l, f i = some (v i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v i)) := by induction l <;> simp_all
    exact Eq.trans (by exact reads) (this _ _ fun i m => (hv i (List.mem_range.1 m)).1)
  · obtain ⟨a, b, lt, d⟩ := (seated i request entry).2 rel
    refine ⟨lt, ⟨lt.trans few, k.reportIsRight met entry rel⟩, a ▸ b ▸ (hv i lt).2 (a.symm ▸ b.symm ▸ rel), ?_⟩
    have := (Iop.Proof.laidOutFound ⟨lt, d⟩ (fit i lt.le) full).checkClient hash finds names
    rw [id, beside_zero (marks i).1, Protocol.checkLinked, Check.at_bind, resolve_none _ _ (marks i).1 (marks i).2, Option.bind_some, ← a, ← b]
    exact this
include k'
set_option maxHeartbeats 1000000 in
theorem Steady.written_after (hash) (finds : SearchesFind hash) (x) (mode : C.Mode) (j) (r fresh : C.S.Both C.H × Salts) (tape : C.S.Reel C.H × Salts) (full : r.2.Full 32 ∧ fresh.2.Full 32 ∧ tape.2.Full 40) (requests) (met : C.Met x mode requests) (names setup) :
    let honest := C.dressed first blank V trees; let later := C.later L first blank V trees; let made := ((C.firstAt mode).release (honest.committers mode x r)).evaluate hash
    setup.weights = made.1.weightsFile → setup.safeguardWeights = made.2.weightsFile → setup.safeguardCommitment = made.2.commitment →
    Written honest later x (C.right x) hash ((C.firstAt mode).commitment hash (honest.committers mode x r)) setup mode requests id
      (((honest.afterLink later j fresh).prove mode x r tape (System.texts requests) names).evaluate hash) := by
  intro honest later made e e' e''
  let protocol : LinkedProtocol C.S.model.Weights C.S.Bare ℕ := ⟨C.firstAt mode, later.links mode⟩
  let linkers := later.provers mode x r j fresh; let prover := later.strategy mode x r fresh tape (System.texts requests)
  let own := protocol.ownFiles hash (honest.committers mode x r) (some linkers.1, some linkers.2) prover names
  have same : (own 0).1.safeguardCommitment = setup.safeguardCommitment := (ownFiles_safeguardCommitment _ 0 _ rfl).trans (e''.trans (release_commitments.2 _ rfl)).symm
  have held (i client) := held_after (P := protocol) (c := honest.committers mode x r) (a := linkers.1) (b := linkers.2) (q := prover) (names := names) (i := i) (fun _ _ _ _ => rfl) client setup e e'
  obtain ⟨a, v, b, d⟩ := k.servesWithLinks (V := V) first blank trees j k' hash finds x mode r fresh tape full requests met names
  have more (i) : ((protocol.proveAfter (honest.committers mode x r) (some linkers.1, some linkers.2) prover names).evaluate hash i) = _ := proveAfter_eq names i
  change Written honest later x _ hash _ _ mode requests id own
  refine ⟨same, v, ?_, fun i request entry rel => ?_⟩
  · rw [held 0 [], ← same, show (own 0).1.safeguardCommitment = _ from (congrArg (·.1.1.safeguardCommitment) (more 0)).symm, show (fun i => (own i).2) = _ from funext fun i => (congrArg Prod.snd (more i)).symm]
    exact b
  · have lt : i < (C.room mode.1).slots := (List.getElem?_eq_some_iff.1 entry).1.trans_le (met []).1
    refine ⟨lt, ⟨lt.trans (k.one.slots mode.1), k.reportIsRight met entry rel⟩, d i request entry rel, ?_⟩
    have := a i request entry rel
    rw [id, show (own i).1 = { (own i).1 with client := (own i).1.client } from rfl, held i, show (own i).1.client = _ from (congrArg (·.1.1.client) (more i)).symm]
    exact this
/-- **Completeness with links, in every run** whose batches are met, where searches find. -/
theorem Steady.servesFound (x budget) (limits : Limits C.Mode) (met : ∀ m requests, limits.admits m requests → C.Met x m requests) :
    HoldsInEveryRun (((C.dressed first blank V trees).linkingService (C.later L first blank V trees) x).within budget) limits.withLinks fun hash view => SearchesFind hash → C.Shows L first blank V trees x budget hash view := by
  refine (linking_serves (honest := C.dressed first blank V trees) (later := C.later L first blank V trees) (A := fun r => r.2.Full 32) (B := fun r => r.2.Full 32) (C := fun _ r => r.2.Full 40)
    (fun _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) (fun _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) (fun _ _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial)
    (fun h r mode _ _ _ => ⟨on_files rfl rfl rfl, fun _ _ => on_files rfl rfl rfl⟩) fun hash r finds full => ?_)
  have at' mode := started C first blank V trees hash x mode r
  have c mode := (release_commitments (h := hash) (c := (C.dressed first blank V trees).committers mode x r)).imp_right (· _ rfl)
  have one' mode tape full' := k.written_first (L := L) (V := V) first blank trees hash finds x mode r tape ⟨full, full'⟩
  have two mode j fresh tape full' := k.written_after (V := V) first blank trees k' hash finds x mode j r fresh tape full'
  have files mode q names := (prove_files (h := hash) _ ((C.dressed first blank V trees).committers mode x r) q names 0).2.2
  simp only [at'] at c two files
  have start : ((C.dressed first blank V trees).release first x r).evaluate hash = _ := evaluate_bind ..
  generalize DeterministicOracleAlgorithm.evaluate hash ((C.firstAt first).release _) = made at c two files start
  intro made'
  rw [show made' = (made.1.commitment, [⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩]) from start]
  refine ⟨_, rfl, ⟨⟨_, (c first).1⟩, by rintro _ ⟨⟩; exact ⟨_, (c first).2⟩⟩, fun mode tape requests full' admits => ?_⟩
  rw [(c mode).1]
  exact ⟨one' mode tape full' requests (met _ _ admits) _ _ (files ..), fun j fresh full'' => two mode j fresh tape ⟨full, full'', full'⟩ requests (met _ _ admits) _ _ rfl rfl rfl⟩
end KL.Troupe
