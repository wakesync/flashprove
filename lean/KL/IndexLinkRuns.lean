-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexLinkRuns.lean: the service with links serves clients and answers bit checks in every run, and its hash queries are counted. -/
import KL.IndexLink
import KL.LinkRuns
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Spun
open Function FlashProve FlashProve.Compiler VerifiableInference Counted CodeToy.Argument
open _root_.KL.Guarded (sides planSides)
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] (S : Spun p) (H : PairPlans) (W : S.Witnesses) (L : PairLinks) (first : S.Mode) (trees : ℕ)
/-- Both commitments open to the secrets, by the committers of the bit-checked service. -/
def Opens (x : S.Secrets) (hash : Hash) (c c' : Commitment) : Prop := let A := S.bitCheckedService H W 0 0 0
  (∃ r, ∀ mode, c = (A.commit mode x.1 r).evaluate hash) ∧ ∀ mode, ∃ t, c' = (A.commitSafeguard mode x.2 t).evaluate hash
/-- What a run with links shows (KL/LinkRuns), at these secrets. -/
abbrev Shows (x : S.Secrets) (budget : LinkBudget) (hash : Hash) :=
  ServesLinked (S.dressed H W first trees) (S.later H W L first trees) x (fun mode => S.IsRight mode x.1.1 x.2.1) hash budget (S.Opens H W x hash)
variable {S H W L} (yes : S.passes) (plans : H.passes S.toPair) (links : L.passes S.toPair H) (one : S.Settled) (total : S.Meets H W)
  (right : S.Rights) (light : ∀ second, S.toils second 32) (light' : ∀ second, S.atLink.toils second 32)
theorem beside_zero {setup f} (h : f.weights.head? = some 0) : besideSetup setup f = (f, none, none) := if_neg (by rw [h]; decide)
theorem beside_one {setup f} (h : f.weights.head? = some 1) : besideSetup setup f = ({ f with weights := setup.1, safeguardWeights := setup.2 }, some f.weights, some f.safeguardWeights) := if_pos h
include yes plans one total right light
omit one light in
theorem reportIsRight {x : S.Secrets} {mode requests i request} (admits : W.admits mode requests) (entry : requests[i]? = some request) (rel : S.relation x.1 mode request.prompt request.output) : RightReport (S.reports W x mode requests) i (S.IsRight mode x.1.1 x.2.1 request.prompt request.output) := fun _ => by
  have met := total.2.2 [] x mode requests (.inl admits); have lt : i < S.slots := (List.getElem?_eq_some_iff.1 entry).1.trans_le met.1
  have text : (System.texts requests).getD i ([], []) = (request.prompt, request.output) := by simp [System.texts, entry]
  have := (S.at []).verdict_at H _ yes (right.1 []) (S.branch_lt H W plans total x.1) met lt (by rw [text]; exact rel)
  rw [text] at this
  refine ⟨_, List.getElem?_map.trans (congrArg _ (List.getElem?_range lt)), ?_⟩
  rw [← Guarded.bare_full x.2 (W.index [] x), (right.2 (S.full _ _) (clip_clip _ _)).2]; exact this
set_option maxHeartbeats 1000000 in
theorem written_first (hash) (finds : SearchesFind hash) (x mode) (r : S.Both H × Salts) (tape : S.Reel H × Salts) (full : r.2.Full 32 ∧ tape.2.Full 40) (requests) (admits : W.admits mode requests) (names setup) :
    let honest := S.dressed H W first trees; let files := (honest.prove mode x r tape (System.texts requests) names).evaluate hash
    (files 0).1.safeguardCommitment = setup.safeguardCommitment → Written honest (S.later H W L first trees) x (fun mode => S.IsRight mode x.1.1 x.2.1) hash
      ((S.firstAt H mode).commitment hash (honest.committers mode x r)) setup mode requests id files := by
  intro honest files same
  obtain ⟨-, -, batch, seated⟩ := S.complete H W S.bareKinds id id first yes plans one total right x mode r.1 tape.1 requests admits
  have fit slot := S.fitsFound H W S.bareKinds id id yes light mode x r.1 tape.1 (System.texts requests) slot
  have few : S.slots < 2 ^ 32 := (of_decide_eq_true yes).2.1
  have marks (i) : (files i).1.weights.head? = some 0 ∧ (files i).1.safeguardWeights.head? = some 0 := ⟨files_mark.1 fun _ _ _ _ => rfl, files_mark.2 _ rfl fun _ _ _ _ => rfl⟩
  obtain ⟨outcome, holds, reads⟩ := (Iop.Proof.laidOutFoundBatch batch (fit 0 (Nat.zero_le _)) full fun _ => id).bitCheck hash finds rfl few.le
    (fun _ _ => ⟨(full.2 _).trans (by simp [zeroSalts, littleEndian]), writeLeaf_length _ _⟩) names 0
  choose! v hv using fun slot lt => (holds slot lt).2
  refine ⟨same, v, ?_, fun i request entry rel => ?_⟩
  · rw [beside_zero (f := { (files 0).1 with client := [] }) (marks 0).1, Protocol.bitCheckLinked, Check.at_bind, resolve_none _ { (files 0).1 with client := [] } (marks 0).1 (marks 0).2, Option.bind_some, ← same]
    have (l : List ℕ) (f : ℕ → Option ℕ) (h : ∀ i ∈ l, f i = some (v i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v i)) := by induction l <;> simp_all
    exact Eq.trans (by exact reads) (this _ _ fun i m => (hv i (List.mem_range.1 m)).1)
  · obtain ⟨a, b, lt, d⟩ := seated i request entry rel
    refine ⟨lt, ⟨lt.trans few, reportIsRight yes plans total right admits entry rel⟩, a ▸ b ▸ (hv i lt).2 (a.symm ▸ b.symm ▸ rel), ?_⟩
    have := (Iop.Proof.laidOutFound ⟨lt, d⟩ (fit i lt.le) full).checkClient hash finds names
    rw [id, beside_zero (marks i).1, Protocol.checkLinked, Check.at_bind, resolve_none _ _ (marks i).1 (marks i).2, Option.bind_some, ← a, ← b]
    exact this
omit yes plans one total right light in
theorem started (hash x mode) (r : S.Both H × Salts) : ((S.firstAt H mode).release ((S.dressed H W first trees).committers mode x r)).evaluate hash =
    ((S.firstAt H first).release ((S.dressed H W first trees).committers first x r)).evaluate hash := rfl
omit yes plans one total right light in
theorem held_after {W G V : Type} {P : LinkedProtocol W G V} {c : P.Committers} {a b q names h i} (one : Marked a.attempts 1) (client) (setup : ProofFiles)
    (e : setup.weights = ((P.release c).evaluate h).1.weightsFile) (e' : setup.safeguardWeights = ((P.release c).evaluate h).2.weightsFile) :
    let made := ((P.proveAfter c (some a, some b) q names).evaluate h i).1
    besideSetup (setup.weights, setup.safeguardWeights) { (P.ownFiles h c (some a, some b) q names i).1 with client } = ({ made.1 with client }, made.2) := by
  rw [proveAfter_eq, beside_one (f := { (P.ownFiles h c (some a, some b) q names i).1 with client }) (files_mark.1 one), e, e']; rfl
omit yes plans one total right light in
theorem on_files {T : ServiceTypes} {G V X : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} {side : Strategies P X Tape} {first mode x r tape texts names h} (one : (P first).model.copies = 1)
    (copy : (side.strategy mode x r tape texts).copy = 1) (same : let seen {N} (y : Release N × Release N) := (y.1.weightsFile, y.1.namesFile, y.2.commitment, y.2.weightsFile, y.2.namesFile)
      seen (((P mode).release (side.committers mode x r)).evaluate h) = seen (((P first).release (side.committers first x r)).evaluate h)) :
    OnFiles ((side.release first x r).evaluate h).2 ((side.prove mode x r tape texts names).evaluate h 0).1 := by
  simp only [Prod.mk.injEq] at same
  simp only [OnFiles, Strategies.release, Strategies.prove, Protocol.prove, Protocol.writeBatch, evaluate_bind, evaluate_pure, one, copy, same]
  exact ⟨_, rfl, rfl⟩
include links light'
set_option maxHeartbeats 1000000 in
theorem written_after (hash) (finds : SearchesFind hash) (x mode n) (r fresh : S.Both H × Salts) (tape : S.Reel H × Salts) (full : r.2.Full 32 ∧ fresh.2.Full 32 ∧ tape.2.Full 40) (requests) (admits : W.admits mode requests) (names setup) :
    let honest := S.dressed H W first trees; let later := S.later H W L first trees; let made := ((S.firstAt H mode).release (honest.committers mode x r)).evaluate hash
    setup.weights = made.1.weightsFile → setup.safeguardWeights = made.2.weightsFile → setup.safeguardCommitment = made.2.commitment →
    Written honest later x (fun mode => S.IsRight mode x.1.1 x.2.1) hash ((S.firstAt H mode).commitment hash (honest.committers mode x r)) setup mode requests id
      (((honest.afterLink later n fresh).prove mode x r tape (System.texts requests) names).evaluate hash) := by
  intro honest later made e e' e''
  let protocol : LinkedProtocol S.model.Weights S.Bare ℕ := ⟨S.firstAt H mode, later.links mode⟩
  let linkers := later.provers mode x r n fresh; let prover := later.strategy mode x r fresh tape (System.texts requests)
  let own := protocol.ownFiles hash (honest.committers mode x r) (some linkers.1, some linkers.2) prover names
  have same : (own 0).1.safeguardCommitment = setup.safeguardCommitment := (ownFiles_safeguardCommitment _ 0 _ rfl).trans (e''.trans (release_commitments.2 _ rfl)).symm
  have held (i client) := held_after (P := protocol) (c := honest.committers mode x r) (a := linkers.1) (b := linkers.2) (q := prover) (names := names) (i := i) (fun _ _ _ _ => rfl) client setup e e'
  obtain ⟨a, v, b, d⟩ := servesWithLinks first trees n yes plans links one total right light light' hash finds x mode r fresh tape full requests admits names
  have more (i) : ((protocol.proveAfter (honest.committers mode x r) (some linkers.1, some linkers.2) prover names).evaluate hash i) = _ := proveAfter_eq names i
  change Written honest later x _ hash _ _ mode requests id own
  refine ⟨same, v, ?_, fun i request entry rel => ?_⟩
  · rw [held 0 [], ← same, show (own 0).1.safeguardCommitment = _ from (congrArg (·.1.1.safeguardCommitment) (more 0)).symm, show (fun i => (own i).2) = _ from funext fun i => (congrArg Prod.snd (more i)).symm]
    exact b
  · have lt : i < S.slots := (List.getElem?_eq_some_iff.1 entry).1.trans_le (total.few mode requests admits)
    refine ⟨lt, ⟨lt.trans (of_decide_eq_true yes).2.1, reportIsRight yes plans total right admits entry rel⟩, d i request entry rel, ?_⟩
    have := a i request entry rel
    rw [id, show (own i).1 = { (own i).1 with client := (own i).1.client } from rfl, held i, show (own i).1.client = _ from (congrArg (·.1.1.client) (more i)).symm]
    exact this
/-- **Completeness with links, in every run** where searches find. -/
theorem servesInRuns (x budget turns queries bitChecks) : HoldsInEveryRun (((S.dressed H W first trees).linkingService (S.later H W L first trees) x).within budget)
    (Limits.withLinks ⟨W.admits, turns, queries, bitChecks⟩) fun hash view => SearchesFind hash → S.Shows H W L first trees x budget hash view := by
  refine linking_serves (honest := S.dressed H W first trees) (later := S.later H W L first trees) (A := fun r => r.2.Full 32) (B := fun r => r.2.Full 32) (C := fun _ r => r.2.Full 40)
    (fun _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) (fun _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) (fun _ _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial)
    (fun h r mode _ _ _ => ⟨on_files rfl rfl rfl, fun _ _ => on_files rfl rfl rfl⟩) fun hash r finds full => ?_
  have at' mode := started (W := W) first trees hash x mode r
  have c mode := (release_commitments (h := hash) (c := (S.dressed H W first trees).committers mode x r)).imp_right (· _ rfl)
  have one' mode tape full' := written_first (L := L) first trees yes plans one total right light hash finds x mode r tape ⟨full, full'⟩
  have two mode n fresh tape full' := written_after first trees yes plans links one total right light light' hash finds x mode n r fresh tape full'
  have files mode q names := (prove_files (h := hash) _ ((S.dressed H W first trees).committers mode x r) q names 0).2.2
  simp only [at'] at c two files
  have start : ((S.dressed H W first trees).release first x r).evaluate hash = _ := evaluate_bind ..
  generalize DeterministicOracleAlgorithm.evaluate hash ((S.firstAt H first).release _) = made at c two files start
  intro made'
  rw [show made' = (made.1.commitment, [⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩]) from start]
  refine ⟨_, rfl, ⟨⟨r, fun mode => (c mode).1.trans ?_⟩, fun mode => ⟨(_, ⟨_, fun i => (full (4 + i.1, i.2)).trans (by simp [zeroSalts, littleEndian])⟩), (c mode).2⟩⟩, fun mode tape requests full' admits => ?_⟩
  · exact congrArg (fun s => ((S.firstAt H mode).model.commit S.index.pieces x.1 (S.model.tailOf _ r.1.1 0, s)).evaluate hash) (congrArg Subtype.val (dif_pos full : fill 32 r.2 = _)).symm
  · rw [(c mode).1]
    exact ⟨one' mode tape full' requests admits _ _ (files ..), fun n fresh full'' => two mode n fresh tape ⟨full, full'', full'⟩ requests admits _ _ rfl rfl rfl⟩
omit plans links one total right light light'
omit yes in
theorem few_proving {W G V : Type} {P : Protocol W G V} {c : P.Committers} {q : P.Prover} {names a e n Q} (made : Few (P.release c) a fun r => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any)
    (slots : P.slots < 2 ^ 32) (guarded : P.safeguard.isSome) (files : P.model.publicFiles = []) (string : Few (drawString P.randomString) n Q)
    (write : ∀ s d d' label statement trees, Few ((q.attempts s d d').write true label statement trees) e Any) : Few (P.prove c q names) (a + 37 * P.slots + e + n + 6) Any := by
  have high := Nat.mul_le_mul_left P.slots ((Nat.clog_le_iff_le_pow one_lt_two).2 slots.le)
  unfold Protocol.prove Protocol.writeBatch
  refine Counted.step (a := P.slots * 4) (P := (·.length = P.slots)) ?_ (fun seals long => Counted.step (P := Any) ?_ (fun _ _ => done trivial) le_rfl) (by omega)
  · have := few_mapM (c := 4) (l := List.range P.slots) (f := fun slot => P.seals (q.seat slot) (names slot)) fun _ _ => by
      unfold Protocol.seals; rw [if_pos guarded]; exact ⟨four_pos, fun _ => ⟨three_pos, fun _ => ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩⟩⟩
    rwa [List.length_range] at this
  refine Counted.step made ?_ (by omega)
  rintro ⟨model, guard⟩ ⟨few, few'⟩
  refine Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => Counted.step (CodeToy.few_levelsAbove (n := P.slots) _ _ (by simp [long', long])) (fun _ _ =>
    Counted.step (few_files _ (by simp [files])) (fun _ _ => Counted.step (few _) (fun _ _ =>
      Counted.step (few' _) (fun _ _ => Counted.step string (fun _ _ => ?_) ?_) ?_) ?_) ?_) ?_) ?_
  refine Counted.step (write ..) (fun _ _ => done trivial) ?_
  all_goals simp only [*, List.length_map]; omega
omit yes in
theorem runs_once (R : System p) (P V) (y : R.accepts) (w t point second salts) : Runs ((((R.attemptOnce P V false w t second point).dress (R.layoutOf false (R.offline second).moves) 0 0 0 true).answer [dom] [0] false).salted salts)
    (1 + effort (R.offline second).moves) := (((R.once_follows P V y w t second point).runs (work := (R.layoutOf false (R.offline second).moves).work) (i := 0) (j := 0) (k := 0) (found := true)
      fun x => by rw [Nat.zero_add]; rfl).answer (names := [dom]) (places := [0])).salted _
theorem few_start (mode x r) : Few ((S.firstAt H mode).release ((S.dressed H W first trees).committers mode x r)) S.toPair.sizes.start
    fun r => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any := by
  refine Counted.step (S.few_string yes) (fun string _ => ?_) (Nat.le_add_left _ _)
  have a := (sides yes).1; have b := (sides yes).2
  exact Counted.step (few_release _ (small_salted (S.model.sizes a).1) (small_salted (S.model.sizes a true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point => ⟨runs_once _ _ _ a _ _ point false _, runs_once _ _ _ a _ _ point true _⟩)
    (fun _ h => Counted.step (few_release _ (small_salted (S.safe.sizes b).1) (small_salted (S.safe.sizes b true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point =>
      ⟨runs_once (S.at string).safe _ _ b _ _ point false _, runs_once (S.at string).safe _ _ b _ _ point true _⟩) (fun _ h' => And.intro h h') shares.2) shares.1
theorem few_renewed (yes' : S.atLink.passes) (mode x r n fresh) : Few (((S.later' H W L first trees).after mode).release (((S.dressed H W first trees).afterLink (S.later' H W L first trees) n fresh).committers mode x r))
    S.atLink.toPair.sizes.start fun r => (∀ c, Few (r.1.statement c) 2 Any) ∧ ∀ c, Few (r.2.statement c) 2 Any := by
  refine Counted.step (S.few_string yes) (fun string _ => ?_) (Nat.le_add_left _ _)
  have a := (sides yes).1; have b := (sides yes).2; have a' := (sides yes').1; have b' := (sides yes').2
  exact Counted.step (few_release _ (small_salted (S.model.sizes a).1) (small_salted (S.model.sizes a true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point => ⟨runs_once _ _ _ a' _ _ point false _, runs_once _ _ _ a' _ _ point true _⟩)
    (fun _ h => Counted.step (few_release _ (small_salted (S.safe.sizes b).1) (small_salted (S.safe.sizes b true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point =>
      ⟨runs_once (S.atLink.at string).safe _ _ b' _ _ point false _, runs_once (S.atLink.at string).safe _ _ b' _ _ point true _⟩) (fun _ h' => And.intro h h') shares.2) shares.1
theorem few_batch (mode x r tape texts retry s d d' label statement held) : Few (Attempts.write (Name := ℕ) (((S.dressed H W first trees).strategy mode x r tape texts).attempts s d d') retry label statement held)
    (2 + effort (S.online false) + effort (S.online true)) Any := by
  have runs (second) : Runs (((S.dressed H W first trees).strategy mode x r tape texts).attempts s d d' second).2 (effort (S.online second)) := by
    refine (((S.at s).both_follows H (W.at s x) yes mode (W.load s x) r.1 tape.1 texts d.1 d'.1 second).runs' fun x => ?_).salted _
    rw [Nat.zero_add]; cases second <;> rfl
  exact few_write (runs false) (runs true) ..
/-- The hash queries of the service with links: a turn is a batch or a link. -/
theorem asksWithLinks (yes' : S.atLink.passes) (x budget) : (((S.dressed H W first trees).linkingService (S.later H W L first trees) x).within budget).AsksAtMost
    S.toPair.sizes.start (S.toPair.batchEffort + S.atLink.toPair.sizes.start) 0 := by
  have none {α : Type} [Fintype α] [Nonempty α] n : (withSalts (CodeToy.uniform α) trees (2 ^ 35) n).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
  have last {α β : Type} {a : RandomizedOracleAlgorithm α} {f : α → β} {n} (h : a.QueryBound n) : (a.bind fun y => .done (f y)).QueryBound n := Nat.zero_add n ▸ QueryBound.bind' (n := 0) (fun _ => by exact trivial) _ h
  have drawn {α β γ : Type} {a : RandomizedOracleAlgorithm α} {d : α → DeterministicOracleAlgorithm β} {f : α → β → γ} {n m} (h : a.QueryBound 0) (k : ∀ y, Few (d y) n Any) (le : n ≤ m) :
      (a.bind fun y => (d y).asExperimentStep.bind fun z => .done (f y z)).QueryBound m := QueryBound.bind' (fun y => last (few_le (k y) le).queryBound) _ h
  have slots : S.slots < 2 ^ 32 := (of_decide_eq_true yes).2.1
  have e : S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 := rfl
  rw [later_eq]
  refine ⟨fun _ => True, last (last (drawn (none _) (fun r => Counted.step (few_start first trees yes first x r) (fun _ _ => done trivial) le_rfl) le_rfl)), always_true _,
    fun ⟨turns, now, r, bitChecks⟩ _ => ⟨fun move requests => ⟨?_, always_true _⟩, fun turn ask => ⟨?_, always_true _⟩⟩⟩
  · show RandomizedOracleAlgorithm.QueryBound (if budget.Allows turns move then _ else _) _
    split; swap; exact trivial
    rcases move with _ | mode
    · exact last (last (drawn (none _) (fun f => Counted.step (few_renewed first trees yes yes' first x r _ f) (fun _ _ => done trivial) le_rfl) (Nat.le_add_left _ _)))
    rcases now with _ | ⟨n, f⟩
    · exact last (last (drawn (none _) (fun tape => few_proving (few_start first trees yes mode x r) slots rfl rfl (S.few_string yes) (few_batch first trees yes mode x r tape _ _)) (show _ + 37 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)))
    · exact last (last (drawn (none _) (fun tape => few_proving (few_renewed first trees yes yes' mode x r n f) slots rfl rfl (S.few_string yes) (few_batch first trees yes mode x (S.renewBoth H r.1 f.1, r.2) tape _ _))
        (show _ + 37 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)))
  · show RandomizedOracleAlgorithm.QueryBound ((batchAt turns turn).elim _ _) _
    cases batchAt turns turn <;> exact trivial
end KL.Spun
