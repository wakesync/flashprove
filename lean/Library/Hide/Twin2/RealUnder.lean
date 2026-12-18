-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RealUnder.lean: world I at the secrets lies under the drafted world of the service's maker, cut (Hide/Twin2/Cut): real_under_cut. A draft on fresh labels
lies under the batch from what is kept with the service's four cuts (draft_core_cut; options and the bound on questions come from Honest.Small at what the start
ties), the start under the start that keeps the release (start_under_kept). No probability of an abort is bounded here.
-/
import Hide.Twin2.SimUnder
import Hide.Twin2.StringKnown
import Hide.Twin2.StartTied
import Hide.Twin2.SealLaws

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {Weights Safeguard Verdict α β : Type}

/-! ## 1. Tools -/

theorem withValues_none : ∀ p : Alg α, p.withValues (fun _ => none) = p
  | .done _ => rfl
  | .query x next => congrArg (DeterministicOracleAlgorithm.query x) (funext fun d => withValues_none (next d))

theorem bind_underA {A : Type} (p : PMF A) {f g : A → PMF (Option β)} (h : ∀ a, UnderA (f a) (g a)) : UnderA (p.bind f) (p.bind g) := fun b => by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (h a b)

theorem fileU_none (t : Table) : fileU t (PMF.pure none : FileLaw α) = PMF.pure none := by
  unfold fileU obind
  rw [PMF.pure_bind]
  rfl

theorem under_cut {A B : Type} {L : PMF A} {H : A → Option B} {q : PMF B} (h : Under (L.map H) q) (G : B → Option β) :
    UnderA (L.map fun a => (H a).bind G) (q.map G) := by
  have id' : (L.map H).map (Option.map id) = L.map H := by
    rw [show (Option.map id : Option B → Option B) = id from funext fun o => by cases o <;> rfl, PMF.map_id]
  have key := under_then (χ := id) (id'.symm ▸ h) G
  have e : (obind (L.map H) fun r => PMF.pure (G (id r))) = L.map fun a => (H a).bind G := by
    unfold obind
    rw [PMF.bind_map]
    refine congrArg (PMF.bind L) (funext fun a => ?_)
    show (H a).elim _ _ = PMF.pure ((H a).bind G)
    cases H a <;> rfl
  rwa [e] at key

/-! ## 2. The batch in three steps -/

section batch
variable (protocol : Protocol Weights Safeguard Verdict) (kept : Kept) (prover : protocol.Prover) (seals : List Bytes)

/-- The tree of slots, then the first attempt. -/
def inner (statements : Bytes × Bytes) : Alg (List (List Bytes) × Bytes × Bytes × protocol.Outcome × Bool) :=
  slotsOf seals >>= fun slots => restFirst protocol prover kept slots statements >>= fun written => pure (slots, written)

theorem forget_draftA_inner (statements : Bytes × Bytes) : (draftA protocol kept prover seals statements).forget =
    inner protocol kept prover seals statements >>= fun x => pure (restFiles protocol prover kept x.1 x.2, x.2.2.2.2) := by
  haveI := lawful
  simp only [draftA, inner, slotsOf, restFirst, restAttempt, restFiles, levels, forget_bind, forget_pure, forget_writeA, forget_levelsA, write_false, bind_assoc, pure_bind,
    forget_mapM_idx (f := fun (sealed : Bytes) n => ask (Bd.slot n) (tagged 22 sealed)) fun sealed n => forget_ask _ _]

theorem inner_options (statements : Bytes × Bytes) (u : Table) : ∀ r ∈ (onTable (inner protocol kept prover seals statements) u).support,
    r.1.2.1 = (prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy) false).1 := by
  intro r mem
  rw [(asked_after _ u r mem).2.2]
  simp only [inner, restFirst, restAttempt, attempt, evaluate_bind, evaluate_pure]

/-- Where the searches find, the draft's program gives the outcome and the bit of the play. -/
theorem draft_result (statements : Bytes × Bytes) (ω : Bd → Digest) (finds : HashCore.Hide.Twin2.Finds ω Bd.proof (draftPlay protocol kept prover ω).moves 0) :
    (Addr.labRun ω (draftA protocol kept prover seals statements)).1.1.2.2 = (draftPlay protocol kept prover ω).result.1 ∧
      (Addr.labRun ω (draftA protocol kept prover seals statements)).1.2 = (draftPlay protocol kept prover ω).result.2 := by
  have result : ∀ statement trees, (Addr.labRun ω (writeA (fun _ => Bd.proof) (prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy))
      false protocol.label statement trees)).1.2.2 = (draftPlay protocol kept prover ω).result := fun statement trees => by
    rw [(write_blind ω (fun _ => Bd.proof) _ false protocol.label statement trees []).2.1,
      (write_replay ω (fun _ => Bd.proof) _ false protocol.label statement (trees := []) (seen := []) (given := []) .nil finds (fun h => by cases h)).1]
    rfl
  simp only [draftA, labRun_bind, labRun_pure, result, and_self]

end batch

/-! ## 3. A draft under the cut batch -/

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- The batch from what is kept on a table, cut as the service's maker cuts it (Cut.middle, with the draft and what is told). -/
def cutBatch (mode : T.Mode) (kept : Kept) (prover : (protocol mode).Prover) (told : Told Report) (drawn : ℕ → Bytes) (follows : (protocol mode).Outcome → Prop)
    (asks : ℕ) (t : Table) : PMF (Option ((Draft (Σ mode, (protocol mode).Outcome) × Told Report) × Table)) :=
  (onTable (slotsOf (sealLeaves (protocol := protocol) mode drawn)) t).bind fun tree =>
  (onTable (statementsOf kept prover.copy) tree.2).bind fun statements =>
  if ¬ (restFirst (protocol mode) prover kept tree.1 statements.1).asExperimentStep.QueryBound asks then PMF.pure none else
  (onTable (restFirst (protocol mode) prover kept tree.1 statements.1) statements.2).map fun written =>
  if ¬ (written.1.1.length = 2 ∧ written.1.2.2.2 = true ∧ follows (restFiles (protocol mode) prover kept tree.1 written.1).2.2) then none
  else some ((madeDraft mode prover drawn (restFiles (protocol mode) prover kept tree.1 written.1), told), written.2)

theorem cutBatch_eq (mode : T.Mode) (kept : Kept) (prover : (protocol mode).Prover) (told : Told Report) (drawn : ℕ → Bytes) (follows : (protocol mode).Outcome → Prop)
    (asks : ℕ) (t : Table) (two : (prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy) false).1.length = 2)
    (bound : ∀ slots statements, (restFirst (protocol mode) prover kept slots statements).asExperimentStep.QueryBound asks) :
    cutBatch mode kept prover told drawn follows asks t = (onTable (statementsOf kept prover.copy) t).bind fun z =>
      (onTable (draftA (protocol mode) kept prover (sealLeaves (protocol := protocol) mode drawn) z.1).forget z.2).map fun r =>
        if r.1.2 = true ∧ follows r.1.1.2.2 then some ((madeDraft mode prover drawn r.1.1, told), r.2) else none := by
  haveI := lawful
  let F (r : (List (List Bytes) × Bytes × Bytes × (protocol mode).Outcome × Bool) × Table) : Option ((Draft (Σ mode, (protocol mode).Outcome) × Told Report) × Table) :=
    if ¬ (r.1.2.1.length = 2 ∧ r.1.2.2.2.2 = true ∧ follows (restFiles (protocol mode) prover kept r.1.1 r.1.2).2.2) then none
    else some ((madeDraft mode prover drawn (restFiles (protocol mode) prover kept r.1.1 r.1.2), told), r.2)
  have first : cutBatch mode kept prover told drawn follows asks t = (onTable (slotsOf (sealLeaves (protocol := protocol) mode drawn) >>= fun slots =>
      statementsOf kept prover.copy >>= fun statements => restFirst (protocol mode) prover kept slots statements >>= fun written => pure (slots, written)) t).map F := by
    unfold cutBatch
    simp only [bound, not_true, if_false, onTable_bind, onTable_pure, PMF.map_bind, PMF.pure_map]
    rfl
  rw [first, swap, onTable_bind, PMF.map_bind]
  refine congrArg _ (funext fun z => ?_)
  show (onTable (inner (protocol mode) kept prover (sealLeaves (protocol := protocol) mode drawn) z.1) z.2).map F = _
  rw [forget_draftA_inner, onTable_bind (inner _ _ _ _ _)]
  simp only [onTable_pure, PMF.map_bind, PMF.pure_map]
  refine Eq.trans (PMF.map_congr_support (g := fun a => if a.1.2.2.2.2 = true ∧ follows (restFiles (protocol mode) prover kept a.1.1 a.1.2).2.2 then
    some ((madeDraft mode prover drawn (restFiles (protocol mode) prover kept a.1.1 a.1.2), told), a.2) else none) fun r mem => ?_) rfl
  have options := inner_options (protocol mode) kept prover _ z.1 z.2 r mem
  show F r = _
  simp only [F, options, two, true_and, ite_not]

/-- **At fixed prover, told and seals: the draft on fresh labels lies under the cut batch.** -/
theorem draft_core_cut (S : T.Mode → Finset Bd) (v : BitString → Option Digest) (mode : T.Mode) (value : Value protocol Tape) (prover : (protocol mode).Prover)
    (told : Told Report) (drawn : ℕ → Bytes) (follows : (protocol mode).Outcome → Prop) (asks : ℕ) (t : Table)
    (heads : (statementsOf value.kept prover.copy).withValues v = statementsOf value.kept prover.copy)
    (facts : 1 ≤ prover.copy → prover.copy ≤ (protocol mode).model.copies →
      (prover.attempts value.kept.string (value.kept.model.data prover.copy) (value.kept.safeguard.data prover.copy) false).1.length = 2 ∧
      ∀ slots statements, (restFirst (protocol mode) prover value.kept slots statements).asExperimentStep.QueryBound asks) :
    UnderA ((Addr.labLaw (S mode)).bind fun ω => fileU t (PMF.pure (if DraftOk S v mode value.kept prover drawn ω ∧
        follows (draftPlay (protocol mode) value.kept prover ω).result.1 then
        some ((statementsOf value.kept prover.copy).withValues v >>= fun statements => pure (draftFiled mode value prover told drawn ω statements)) else none)))
      (cutBatch mode value.kept prover told drawn follows asks t) := by
  by_cases range : 1 ≤ prover.copy ∧ prover.copy ≤ (protocol mode).model.copies
  swap
  · have none' : ∀ ω, ¬ (DraftOk S v mode value.kept prover drawn ω ∧ follows (draftPlay (protocol mode) value.kept prover ω).result.1) :=
      fun ω h => range ⟨h.1.1, h.1.2.1⟩
    simp only [none', if_false, fileU_none, PMF.bind_const]
    exact UnderA.abort _
  obtain ⟨two, bound⟩ := facts range.1 range.2
  rw [cutBatch_eq mode value.kept prover told drawn follows asks t two bound, heads]
  simp only [fileU_pure]
  rw [PMF.bind_comm]
  refine bind_underA _ fun z => ?_
  have lab := labelled_under (S mode) (draftA (protocol mode) value.kept prover (sealLeaves (protocol := protocol) mode drawn) z.1) (fun _ => none) z.2
  rw [withValues_none] at lab
  refine UnderA.trans (fun b => map_some_le _ (fun ω b e => ?_) b) (under_cut lab _)
  by_cases c : (DraftOk S v mode value.kept prover drawn ω ∧ follows (draftPlay (protocol mode) value.kept prover ω).result.1) ∧
      (draftFiled mode value prover told drawn ω z.1).Goes z.2
  · rw [if_pos c] at e
    obtain ⟨addresses, inside, -⟩ := c.1.1.2.2.2.2.2 z.1
    have perm := split_perm' (draftClass (protocol mode) value.kept prover ω) (draftRun mode value.kept prover drawn ω z.1).2
    have cl : Clean (S mode) (fun _ => none) z.2 (draftRun mode value.kept prover drawn ω z.1).2 := ⟨addresses, inside, c.2.1.perm perm, fun _ _ => rfl⟩
    obtain ⟨outcome, bit⟩ := draft_result (protocol mode) value.kept prover (sealLeaves (protocol := protocol) mode drawn) z.1 ω c.1.1.2.2.2.1
    rw [if_pos (show Clean (S mode) (fun _ => none) z.2 (Addr.labRun ω (draftA (protocol mode) value.kept prover (sealLeaves (protocol := protocol) mode drawn) z.1)).2 from cl),
      Option.bind_some, if_pos ⟨bit.trans c.1.1.2.2.1, outcome ▸ c.1.2⟩, ← e]
    refine congrArg some (Prod.ext rfl ?_)
    exact (add_perm perm c.2.1.1 z.2).symm
  · rw [if_neg c] at e
    cases e

/-! ## 4. The start under the kept start -/

theorem skip_hash {v : BitString → Option Digest} {x : Bytes} (free : v (bits x) = none) : (Compiler.hash x).withValues v = Compiler.hash x := by
  show DeterministicOracleAlgorithm.withValues v (.query (bits x) fun d => .done (digestBytes d)) = .query (bits x) fun d => .done (digestBytes d)
  simp only [DeterministicOracleAlgorithm.withValues, free]

theorem skip_mapM {v : BitString → Option Digest} {f : α → Alg β} (each : ∀ a, (f a).withValues v = f a) : ∀ l : List α, (l.mapM f).withValues v = l.mapM f
  | [] => by haveI := lawful; rw [List.mapM_nil]; rfl
  | a :: l => by
    haveI := lawful
    simp only [List.mapM_cons, skip_bind, each, skip_mapM each l, skip_pure]

theorem skip_fileHashes {Name Secret : Type} (part : Committed Name Secret) : part.fileHashes.withValues unasked = part.fileHashes := by
  simp only [Committed.fileHashes, skip_bind, skip_pure, skip_mapM fun file => skip_hash (v := unasked) (x := tagged 9 file) (unasked_quiet _ (quiet_tagged (by decide) (by decide) file))]

theorem skip_preOf (one : Protocol Weights Safeguard Verdict) : (preOf one).withValues unasked = preOf one := by
  unfold preOf
  cases one.safeguard with
  | none => simp only [skip_bind, skip_pure, skip_fileHashes, Option.elim]
  | some part => simp only [skip_bind, skip_pure, skip_fileHashes, Option.elim]

theorem startLaw_none (S : Finset At) (ok cls) (secrets : Secrets) (string : List Bytes) :
    startLaw honest S unasked ok cls secrets string = startLaw honest S (fun _ => none) ok cls secrets string := by
  unfold startLaw
  rw [skip_preOf, withValues_none]

/-- What the start gives, read off its law. -/
theorem startLaw_support {S : Finset At} {v : BitString → Option Digest} {ok cls} {secrets : Secrets} {string : List Bytes} {t : Table} {x}
    (mass : fileU t (startLaw honest S v ok cls secrets string) (some x) ≠ 0) :
    ∃ r ∈ (lawOf honest.sample).support, ∃ ω hashes, ok r ω ∧ x.1 = (startFiled honest (cls r ω) secrets string r ω hashes).result := by
  obtain ⟨program, drawn, mass⟩ := obind_support mass
  obtain ⟨r, hr, drawn⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 drawn)
  obtain ⟨ω, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 drawn
  split at e
  · next o =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 mass)
    rw [show (DeterministicOracleAlgorithm.asExperimentStep _).answeredBy Table.answer t = onTable _ t from rfl, onTable_bind] at hy
    obtain ⟨z, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    split at e
    · obtain rfl := Option.some.inj e
      exact ⟨r, hr, ω, z.1, o, rfl⟩
    · cases e
  · cases e

/-- **The start on fresh labels lies under the start that keeps the release.** -/
theorem start_under_kept (S : Finset At) (ok cls) (secrets : Secrets) {t : Table}
    (known : Asked t ((drawString (protocol honest.first).randomString).withValues fun _ => none))
    (clean : CleanStart honest S (fun _ => none) ok secrets (stringAt honest (fun _ => none) t)) :
    Under ((fileU t (startLaw honest S (fun _ => none) ok cls secrets (stringAt honest (fun _ => none) t))).map
        (Option.map fun r => ((r.1.1, r.1.2.1, (r.1.2.2.kept, r.1.2.2.randomness)), r.2)))
      ((lawOf honest.sample).bind fun randomness => (onTable (keepAt honest honest.first secrets randomness) t).map fun k =>
        (((published (protocol honest.first).model.copies k.1).1, (published (protocol honest.first).model.copies k.1).2, (k.1, randomness)), k.2)) := by
  haveI := lawful
  have key := Under.via (start_under honest S (fun _ => none) ok cls secrets known clean)
    (f := fun r => PMF.pure (some ((r.1.1, r.1.2.1, (r.1.2.2.kept, r.1.2.2.randomness)), r.2)))
    (g := fun y => (onTable (keepAt honest honest.first secrets y.1.2.2) y.2).map fun k =>
      (((published (protocol honest.first).model.copies k.1).1, (published (protocol honest.first).model.copies k.1).2, (k.1, y.1.2.2)), k.2)) fun x mass => by
      have holds := started honest S (fun _ => none) ok cls secrets known clean x mass
      have asked := holds.asked
      have value := holds.value
      rw [withValues_none] at asked value
      obtain ⟨r, -, ω, hashes, -, e⟩ := startLaw_support honest mass
      have shown : x.1.1 = (published (protocol honest.first).model.copies x.1.2.2.kept).1 ∧ x.1.2.1 = (published (protocol honest.first).model.copies x.1.2.2.kept).2 := by
        rw [e]; exact ⟨rfl, rfl⟩
      show Under _ ((onTable (keepAt honest honest.first secrets x.1.2.2.randomness) x.2).map _)
      rw [show onTable (keepAt honest honest.first secrets x.1.2.2.randomness) x.2 = _ from asked.run, PMF.pure_map, ← value, ← shown.1, ← shown.2]
      exact Under.pure _
  have left : ∀ {A B : Type} (p : PMF (Option A)) (k : A → B), (obind p fun r => PMF.pure (some (k r))) = p.map (Option.map k) := fun p k => by
    unfold obind
    refine congrArg (PMF.bind p) (funext fun o => ?_)
    cases o <;> rfl
  rw [left, PMF.bind_bind] at key
  refine le_of_eq_of_under (congrArg _ (funext fun randomness => ?_)) key
  rw [withValues_none, startProgram_eq, onTable_bind, PMF.bind_bind]
  simp only [onTable_pure, PMF.pure_bind]
  rw [← PMF.map_bind, ← onTable_bind ((protocol honest.first).release (honest.committers honest.first secrets randomness)) fun _ => keepAt honest honest.first secrets randomness]
  exact congrArg _ (Absorbs.here _ _ t)

/-! ## 5. The service's maker, cut -/

theorem bind_underA' {A : Type} (p : PMF A) {f g : A → PMF (Option β)} (h : ∀ a ∈ p.support, UnderA (f a) (g a)) : UnderA (p.bind f) (p.bind g) := fun b => by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases zero : p a = 0
  · simp [zero]
  · exact mul_le_mul' le_rfl (h a ((PMF.mem_support_iff _ _).mpr zero) b)

theorem drawn_beyond {count : ℕ} {drawn : ℕ → Bytes} (mem : drawn ∈ (lawOf (drawList count 32)).support) {i : ℕ} (le : count ≤ i) : drawn i = [] := by
  rw [Seals.lawOf_drawList] at mem
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
  have := Seals.eachN_length hl
  exact List.getD_eq_default _ _ (by omega)

variable (secrets : Secrets)

theorem cutFrom_eq (b : Batch T.Mode) (asks : ℕ) (kept : Kept) (deal : Seals.Dealt protocol b) (t : Table) :
    Seals.cutFrom honest secrets b asks kept deal t = (lawOf (drawList (4 * (protocol b.mode).slots) 32)).bind fun drawn =>
      cutBatch b.mode kept deal.1 (Seals.toldAt honest secrets b deal.2) drawn (Seals.FollowsAt honest secrets b deal) asks t := by
  unfold Seals.cutFrom
  rw [← Seals.seals_law, PMF.bind_map]
  refine VerifiableInference.bind_congr_support fun drawn mem => ?_
  have leaves : ((List.range (protocol b.mode).slots).map (Seals.labelsAt (protocol b.mode).safeguard.isSome drawn)).map Seals.leafOf =
      sealLeaves (protocol := protocol) b.mode drawn := by
    rw [List.map_map]
    refine List.map_congr_left fun slot _ => ?_
    simp only [Function.comp, Seals.leafOf, Seals.labelsAt_sealAt]
    simp [List.range_succ]
  have label : (fun slot => ((List.range (protocol b.mode).slots).map (Seals.labelsAt (protocol b.mode).safeguard.isSome drawn)).getD slot default) =
      fun slot (kind : Fin 4) => sealAt (protocol := protocol) b.mode drawn slot kind.val := by
    funext slot kind
    by_cases inside : slot < (protocol b.mode).slots
    · rw [List.getD_eq_getElem _ _ (by simpa using inside), List.getElem_map, List.getElem_range, Seals.labelsAt_sealAt]
    · rw [List.getD_eq_default _ _ (by simpa using inside)]
      unfold sealAt
      split
      · rfl
      · rw [drawn_beyond mem (by omega)]
        funext bit
        simp [digestIn, number]
  show (Seals.middle honest secrets b asks kept deal _ t).map _ = _
  unfold Seals.middle cutBatch
  rw [leaves, label, PMF.map_bind]
  refine congrArg _ (funext fun tree => ?_)
  rw [PMF.map_bind]
  refine congrArg _ (funext fun statements => ?_)
  dsimp only
  by_cases bound : (restFirst (protocol b.mode) deal.1 kept tree.1 statements.1).asExperimentStep.QueryBound asks
  · rw [if_neg (not_not_intro bound), if_neg (not_not_intro bound), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun written => ?_)
    simp only [Function.comp]
    split <;> rfl
  · rw [if_pos bound, if_pos bound]
    exact PMF.pure_map _ _

/-- What the start ties: the string, the randomness, kept one-time proofs, the data of the copies, and the heads' inputs. -/
structure Tied (string : List Bytes) (k : KeptI T) : Prop where
  pieces : k.kept.string = string
  drawn : k.randomness ∈ (lawOf honest.sample).support
  kept : ∀ mode, honest.KeptOffline mode secrets string (coinsAt honest k.labels) k.randomness
  data : ∀ mode copy, 1 ≤ copy → copy ≤ (protocol mode).model.copies →
    let data := (honest.offline mode secrets string (coinsAt honest k.labels) k.randomness).map (·.data copy)
    k.kept.model.data copy = data.getD 0 ([], []) ∧ k.kept.safeguard.data copy = data.getD 1 ([], [])
  heads : ∀ copy, (statementsOf k.kept copy).withValues unasked = statementsOf k.kept copy

/-- The service's side. -/
def cutSide : Side protocol Report :=
  ⟨fun batch => batch.members.map fun member => (member.1.prompt, member.1.output), fun batch slot => PMF.pure (Seals.toldAt honest secrets batch slot),
    Seals.FollowsAt honest secrets⟩

theorem draft_under_cut {admits sizes} (small : honest.Small admits sizes) (valid : honest.Valid secrets) {string : List Bytes}
    (pieces : Coins (protocol honest.first).randomString.length string) (S : T.Mode → Finset Bd) (k : KeptI T) (tied : Tied honest secrets string k) (t : Table)
    (b : Batch T.Mode) (ok : admits b.mode (b.members.map (·.1))) :
    UnderA (fileU t (draftLaw honest S unasked (cutSide honest secrets) (valueOf honest secrets k) b))
      ((Seals.serviceCut honest secrets sizes.batch).draft (k.kept, k.randomness) b t) := by
  show UnderA _ (((honest.seededTape b.mode).answeredBy Table.answer t).bind _)
  rw [answeredBy_quiet Table.answer (fun _ _ => false) _ _ (small.draws.2 _), PMF.bind_map]
  unfold draftLaw draftFrom seatedAt
  rw [PMF.bind_map, fileU_bind]
  refine bind_underA' _ fun tape drawnTape => ?_
  show UnderA (fileU t ((PMF.pure (Seals.toldAt honest secrets b (honest.slot tape))).bind _))
    (Seals.cutFrom honest secrets b sizes.batch k.kept (Seals.dealt honest secrets b k.randomness tape) t)
  rw [PMF.pure_bind, cutFrom_eq, fileU_bind]
  refine bind_underA _ fun drawn => ?_
  rw [fileU_map]
  let before : Before T Secrets := ⟨secrets, string, b, coinsAt honest k.labels, k.randomness⟩
  have runs : honest.Runs before admits := ⟨Or.inl ⟨valid, ok⟩,
    (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => x.1.randomString.length) (small.oneRelease b.mode secrets k.randomness) :) ▸ pieces,
    tied.drawn, tied.kept b.mode⟩
  obtain ⟨⟨two, -⟩, bound⟩ := small.online before runs tape drawnTape
  refine draft_core_cut S unasked b.mode (valueOf honest secrets k) (Seals.dealt honest secrets b k.randomness tape).1 _ drawn
    (Seals.FollowsAt honest secrets b (Seals.dealt honest secrets b k.randomness tape)) sizes.batch t (tied.heads _) fun one le => ?_
  obtain ⟨model, safeguard⟩ := tied.data b.mode _ one le
  have same : (Seals.dealt honest secrets b k.randomness tape).1.attempts k.kept.string (k.kept.model.data (Seals.dealt honest secrets b k.randomness tape).1.copy)
      (k.kept.safeguard.data (Seals.dealt honest secrets b k.randomness tape).1.copy) = honest.attempts before tape := by
    rw [tied.pieces, model, safeguard]
    rfl
  refine ⟨?_, fun slots statements => ?_⟩
  · show ((Seals.dealt honest secrets b k.randomness tape).1.attempts k.kept.string (k.kept.model.data _) (k.kept.safeguard.data _) false).1.length = 2
    rw [same]; exact two
  · show (attempt ((Seals.dealt honest secrets b k.randomness tape).1.attempts k.kept.string (k.kept.model.data _) (k.kept.safeguard.data _)) _ _ _ false).asExperimentStep.QueryBound _
    rw [same, ← write_false]
    exact bound _ _

/-- **The maker of world I at the secrets lies under the service's maker, cut.** -/
def makerUnderCut {admits sizes} (small : honest.Small admits sizes) (valid : honest.Valid secrets) {string : List Bytes}
    (pieces : Coins (protocol honest.first).randomString.length string) (drawn : Drawn (protocol honest.first).randomString string) (S : T.Mode → Finset Bd)
    {table : Table} (le : Within (stringValues (protocol honest.first).randomString string) table) :
    MakerUnder (honest.makerI (startLetters honest (box (startBound sizes (protocol honest.first).model.copies)) S unasked (startOk honest) secrets string) secrets string
      (cutSide honest secrets)) (Seals.serviceCut honest secrets sizes.batch) table fun b => admits b.mode (b.members.map (·.1)) where
  kept k := (k.kept, k.randomness)
  holds k _ := Tied honest secrets string k
  lasts _ _ _ _ h := h
  start := by
    obtain ⟨known, same⟩ := string_known drawn le (v := fun _ => none) fun _ _ => rfl
    have e : stringAt honest (fun _ => none) table = string := same
    have h := start_under_kept honest (box (startBound sizes (protocol honest.first).model.copies)) (fun r ω => startOk honest ω (heldOf honest secrets string ω r).1)
      (fun r ω => classOf honest ω (heldOf honest secrets string ω r).1) secrets known
      (by rw [e]; exact cleanStart honest small ⟨Or.inl valid, pieces⟩ drawn.evaluate (fun _ _ => rfl) fun _ _ h => h)
    rw [e, ← startLaw_none] at h
    refine le_of_eq_of_under ?_ h
    show _ = RandomizedOracleAlgorithm.answeredBy Table.answer (honest.sample.bind _) table
    rw [answeredBy_quiet_bind _ small.draws.1]
    refine congrArg _ (funext fun randomness => ?_)
    rw [VerifiableInference.answeredBy_bind]
    exact (PMF.bind_pure_comp _ _).symm
  started x mass := by
    obtain ⟨r, hr, ω, hashes, o, e⟩ := startLaw_support honest mass
    obtain ⟨kept, data, heads⟩ := startRun_tied honest small ⟨Or.inl valid, pieces⟩ hr ω hashes o
    rw [e]
    exact ⟨rfl, hr, kept, data, heads⟩
  draft k t b ok tied := draft_under_cut honest secrets small valid pieces S k tied t b ok

/-- **World I at the secrets lies under the drafted world of the service's maker, cut.** -/
theorem real_under_cut {limits : Limits T.Mode} {sizes} (small : honest.Small limits.admits sizes) (valid : honest.Valid secrets) {string : List Bytes}
    (pieces : Coins (protocol honest.first).randomString.length string) (drawn : Drawn (protocol honest.first).randomString string) (S : T.Mode → Finset Bd)
    {table : Table} (le : Within (stringValues (protocol honest.first).randomString string) table) (run : Run (proofsOnly T.Mode (List ProofFiles) Report) limits) :
    UnderA ((draftedI honest.drafter (HasUse [6, 23, 24, 26])
        (honest.makerI (startLetters honest (box (startBound sizes (protocol honest.first).model.copies)) S unasked (startOk honest) secrets string) secrets string
          (cutSide honest secrets)) table (fun mode => (protocol mode).slots) (protocol honest.first).slots).experiment run.scheduler run.adversary run.batchCount).run
      ((draftedA (Seals.tailer honest) (Seals.serviceCut honest secrets sizes.batch) table (fun mode => (protocol mode).slots) (protocol honest.first).slots).experiment
        run.scheduler run.adversary run.batchCount).run :=
  (draftedI_underA (makerUnderCut honest secrets small valid pieces drawn S le) (programs_drafter honest) _ _).experiment run.fits run.adversary run.batchCount

end FlashProve.Compiler.Twin2
