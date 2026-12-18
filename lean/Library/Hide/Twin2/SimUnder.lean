-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SimUnder.lean: the maker of world I lies under the maker of both sides (Hide/Twin2/Sim), file by file, on one table that holds the answers of "keep":
draft_under. With start_under and started this ties the two makers (makerUnder), so world I at the blank secrets lies under the simulator's ideal
world (blank_under_simulator). No probability of an abort is bounded here.
-/
import Hide.Twin2.MakerI

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

local notation "Alg" => DeterministicOracleAlgorithm

variable {Weights Safeguard Verdict α β : Type}

/-- **Without the addresses and the bit, a draft is the batch from what is kept**, behind the heads. -/
theorem forget_draftA (protocol : Protocol Weights Safeguard Verdict) (kept : Kept) (prover : protocol.Prover) (seals : List Bytes) (statements : Bytes × Bytes) :
    ((draftA protocol kept prover seals statements).forget >>= fun r => pure r.1) =
      slotsOf seals >>= fun slots => writeRest protocol kept prover false slots statements := by
  haveI := lawful
  simp only [draftA, slotsOf, writeRest, levels, forget_bind, forget_pure, forget_writeA, forget_levelsA, bind_assoc, pure_bind,
    forget_mapM_idx (f := fun (sealed : Bytes) n => ask (Bd.slot n) (tagged 22 sealed)) fun sealed n => forget_ask _ _]

/-! ## 1. Files on one table, piece by piece -/

theorem fileU_bind {γ : Type} (t : Table) (p : PMF γ) (f : γ → FileLaw α) : fileU t (p.bind f) = p.bind fun c => fileU t (f c) := by
  unfold fileU obind
  rw [PMF.bind_bind]

theorem fileU_map {γ : Type} (t : Table) (p : PMF γ) (g : γ → Option (Alg (Filed α))) : fileU t (p.map g) = p.bind fun c => fileU t (PMF.pure (g c)) := by
  unfold fileU obind
  rw [PMF.bind_map]
  refine congrArg _ (funext fun c => ?_)
  rw [PMF.pure_bind]
  rfl

/-- A file behind a program of questions, cut or not, on one table. -/
theorem fileU_pure (t : Table) (ok : Prop) [Decidable ok] (pre : Alg β) (file : β → Filed α) :
    fileU t (PMF.pure (if ok then some (pre >>= fun x => pure (file x)) else none)) = (onTable pre t).bind fun z => PMF.pure
      (if ok ∧ (file z.1).Goes z.2 then some ((file z.1).result, add z.2 ((file z.1).now ++ (file z.1).shut)) else none) := by
  unfold fileU obind
  rw [PMF.pure_bind]
  by_cases o : ok
  · rw [if_pos o]
    show (onTable (pre >>= fun x => pure (file x)) t).map _ = _
    rw [onTable_bind]
    simp only [onTable_pure, PMF.map_bind, PMF.pure_map, o, true_and]
  · simp only [if_neg o, Option.elim, o, false_and, if_false, PMF.bind_const]

theorem split_perm' {A : Type} (cls : A → Class) (log : List (Addr.Entry A)) :
    (logEntries (log.filter fun e => cls e.1 = .now) ++ logEntries (log.filter fun e => ¬ cls e.1 = .now)).Perm (logEntries log) := by
  rw [logEntries, logEntries, logEntries, ← List.map_append]
  refine List.Perm.map _ ?_
  have := List.filter_append_perm (fun e : Addr.Entry A => decide (cls e.1 = .now)) log
  simpa only [decide_not] using this

theorem le_of_eq_of_under {p : PMF (Option α)} {q q' : PMF α} (e : q = q') (h : Under p q) : Under p q' := e ▸ h

/-! ## 2. A draft -/

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- The draft that Honest.drafter makes of what Protocol.writeBatch gives. -/
def madeDraft (mode : T.Mode) (prover : (protocol mode).Prover) (drawn : ℕ → Bytes) (made : ProofFiles × List (List Bytes) × (protocol mode).Outcome) :
    Draft (Σ mode, (protocol mode).Outcome) :=
  ⟨made.1, top made.2.1, ⟨mode, made.2.2⟩, fun slot => ⟨sealAt (protocol := protocol) mode drawn slot 0, sealAt (protocol := protocol) mode drawn slot 1,
    sealAt (protocol := protocol) mode drawn slot 2, sealAt (protocol := protocol) mode drawn slot 3,
    (prover.seat slot).salt, (prover.seat slot).replySalt, neighbours made.2.1 [slot]⟩⟩

/-- The batch from what is kept, on a table: the heads first, then the draft's program. -/
theorem writeBatchFrom_on (mode : T.Mode) (kept : Kept) (prover : (protocol mode).Prover) (seals : List Bytes) (v : BitString → Option Digest) (t : Table) :
    onTable ((writeBatchFrom (protocol mode) kept prover seals false).withValues v) t =
      (onTable ((statementsOf kept prover.copy).withValues v) t).bind fun z =>
        (onTable ((draftA (protocol mode) kept prover seals z.1).forget.withValues v) z.2).map fun r => (r.1.1, r.2) := by
  haveI := lawful
  have first : (writeBatchFrom (protocol mode) kept prover seals false).withValues v =
      (slotsOf seals).withValues v >>= fun slots => (statementsOf kept prover.copy).withValues v >>= fun statements =>
        (writeRest (protocol mode) kept prover false slots statements).withValues v := by
    unfold writeBatchFrom
    rw [skip_bind]
    exact congrArg _ (funext fun slots => skip_bind v _ _)
  rw [first, swap, onTable_bind]
  refine congrArg _ (funext fun z => ?_)
  have e := congrArg (DeterministicOracleAlgorithm.withValues v) (forget_draftA (protocol mode) kept prover seals z.1)
  rw [skip_bind, skip_bind] at e
  rw [← e, onTable_bind]
  exact PMF.bind_pure_comp _ _

/-- **At fixed prover, told and seals: the draft on fresh labels lies under the batch from what is kept.** -/
theorem draft_core (S : T.Mode → Finset Bd) (v : BitString → Option Digest) (mode : T.Mode) (value : Value protocol Tape) (prover : (protocol mode).Prover)
    (told : Told Report) (drawn : ℕ → Bytes) (more : (Bd → Digest) → Prop) (t : Table) :
    Under ((Addr.labLaw (S mode)).bind fun ω => fileU t (PMF.pure (if DraftOk S v mode value.kept prover drawn ω ∧ more ω then
        some ((statementsOf value.kept prover.copy).withValues v >>= fun statements => pure (draftFiled mode value prover told drawn ω statements)) else none)))
      ((onTable ((writeBatchFrom (protocol mode) value.kept prover (sealLeaves (protocol := protocol) mode drawn) false).withValues v) t).map fun r =>
        ((madeDraft mode prover drawn r.1, told), r.2)) := by
  simp only [fileU_pure]
  rw [PMF.bind_comm, writeBatchFrom_on, PMF.map_bind]
  refine under_bind_same _ fun z => ?_
  intro b
  rw [PMF.map_comp]
  refine le_trans ?_ (((labelled_under (S mode) (draftA (protocol mode) value.kept prover (sealLeaves (protocol := protocol) mode drawn) z.1) v z.2).map fun r =>
    ((madeDraft mode prover drawn r.1.1, told), r.2)) b)
  rw [PMF.map_comp]
  refine map_some_le _ (fun ω b e => ?_) b
  by_cases c : (DraftOk S v mode value.kept prover drawn ω ∧ more ω) ∧ (draftFiled mode value prover told drawn ω z.1).Goes z.2
  · rw [if_pos c] at e
    obtain ⟨addresses, inside, free⟩ := c.1.1.2.2.2.2.2 z.1
    have perm := split_perm' (draftClass (protocol mode) value.kept prover ω) (draftRun mode value.kept prover drawn ω z.1).2
    have cl : Clean (S mode) v z.2 (draftRun mode value.kept prover drawn ω z.1).2 := ⟨addresses, inside, c.2.1.perm perm, free⟩
    simp only [Function.comp]
    rw [if_pos (show Clean (S mode) v z.2 (Addr.labRun ω (draftA (protocol mode) value.kept prover (sealLeaves (protocol := protocol) mode drawn) z.1)).2 from cl),
      Option.map_some, ← e]
    refine congrArg some (Prod.ext rfl ?_)
    exact (add_perm perm c.2.1.1 z.2).symm
  · rw [if_neg c] at e
    cases e

theorem draftProgram_eq (secrets : Secrets) (randomness : T.Randomness) (mode : T.Mode) (texts : List (List Token × List Token)) (tape : Tape mode)
    (drawn : ℕ → Bytes) : draftProgram honest secrets randomness mode texts tape drawn =
      (protocol mode).writeBatch (honest.committers mode secrets randomness) (honest.strategy mode secrets randomness tape texts)
        (sealLeaves (protocol := protocol) mode drawn) false >>= fun made => pure (madeDraft mode (honest.strategy mode secrets randomness tape texts) drawn made) := rfl

/-- **A draft of world I lies under the draft of the maker of both sides**, on a table that holds the answers of "keep". -/
theorem draft_under {admits sizes} (small : honest.Small admits sizes) (S : T.Mode → Finset Bd) (v : BitString → Option Digest) (secrets : Secrets)
    (side : Side protocol Report) (told : ∀ batch : Batch T.Mode, Tape batch.mode → PMF (Told Report))
    (same : ∀ batch tape, told batch tape = side.told batch (honest.slot tape)) (k : KeptI T) (t : Table) (b : Batch T.Mode)
    (holds : Holding honest v secrets k t) :
    Under (fileU t (draftLaw honest S v side (valueOf honest secrets k) b)) ((honest.maker v secrets side.texts told).draft k.randomness b t) := by
  unfold draftLaw draftFrom seatedAt
  rw [PMF.bind_map, fileU_bind]
  refine under_bind_same _ fun tape => ?_
  show Under (fileU t ((side.told b (honest.slot tape)).bind _)) ((told b tape).bind _)
  rw [same, fileU_bind]
  refine under_bind_same _ fun said => ?_
  rw [fileU_bind]
  refine under_bind_same _ fun drawn => ?_
  rw [fileU_map]
  have asked : Asked t ((keep (protocol b.mode) (honest.committers b.mode secrets k.randomness)).withValues v) := by
    have := holds.asked
    rw [← keepAt_first honest small b.mode] at this
    exact this
  have value : (keep (protocol b.mode) (honest.committers b.mode secrets k.randomness)).evaluate (hashWithValues v (asHash t)) = k.kept := by
    rw [holds.value, evaluate_withValues, ← keepAt_first honest small b.mode]
    rfl
  have right : (onTable ((draftProgram honest secrets k.randomness b.mode (side.texts b) tape drawn).withValues v) t).map (fun made => ((made.1, said), made.2)) =
      (onTable ((writeBatchFrom (protocol b.mode) k.kept (honest.strategy b.mode secrets k.randomness tape (side.texts b))
        (sealLeaves (protocol := protocol) b.mode drawn) false).withValues v) t).map fun r =>
          ((madeDraft b.mode (honest.strategy b.mode secrets k.randomness tape (side.texts b)) drawn r.1, said), r.2) := by
    rw [draftProgram_eq, skip_bind, onTable_bind, show onTable (((protocol b.mode).writeBatch _ _ _ false).withValues v) t = _ from writeBatch_on _ _ _ _ _ v asked,
      value, PMF.map_bind]
    simp only [skip_pure, onTable_pure, PMF.pure_map]
    exact PMF.bind_pure_comp _ _
  refine le_of_eq_of_under right.symm ?_
  exact draft_core S v b.mode (valueOf honest secrets k) (honest.strategy b.mode secrets k.randomness tape (side.texts b)) said drawn
    (fun ω => side.follows b (honest.strategy b.mode secrets k.randomness tape (side.texts b), honest.slot tape)
      (draftPlay (protocol b.mode) k.kept (honest.strategy b.mode secrets k.randomness tape (side.texts b)) ω).result.1) t

/-! ## 3. The two makers -/

/-- A maker, read as one whose drafts may abort. -/
def Maker.lift {Mode Published Outcome Report : Type} (maker : Maker Mode Published Outcome Report) : MakerA Mode Published Outcome Report :=
  ⟨maker.Kept, maker.start, fun k b t => (maker.draft k b t).map some⟩

/-- The string that a table gives. -/
def stringAt (v : BitString → Option Digest) (table : Table) : List Bytes :=
  ((drawString (protocol honest.first).randomString).withValues v).evaluate (asHash table)

/-- **The maker of world I lies under the maker of both sides.** -/
def makerUnder {admits sizes} (small : honest.Small admits sizes) (L : Letters T) (secrets : Secrets) (side : Side protocol Report)
    (told : ∀ batch : Batch T.Mode, Tape batch.mode → PMF (Told Report)) (same : ∀ batch tape, told batch tape = side.told batch (honest.slot tape))
    {table : Table} (known : Asked table ((drawString (protocol honest.first).randomString).withValues L.values))
    (clean : CleanStart honest L.atStart L.values L.ok secrets (stringAt honest L.values table)) :
    MakerUnder (honest.makerI L secrets (stringAt honest L.values table) side) (honest.maker L.values secrets side.texts told).lift table fun _ => True where
  kept k := k.randomness
  holds := Holding honest L.values secrets
  lasts _ _ _ le h := h.lasts honest le
  start := start_under honest L.atStart L.values L.ok L.cls secrets known clean
  started := started honest L.atStart L.values L.ok L.cls secrets known clean
  draft k t b _ h := toA (draft_under honest small L.atBatch L.values secrets side told same k t b h)

/-! ## 4. The points of the second half -/

section points
variable {Mode Published Outcome : Type} {verdictOf : Report → Option Verdict} (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

theorem mem_of_lookup' {K V : Type} [BEq K] [LawfulBEq K] : ∀ (l : List (K × V)) (k : K) (x : V), l.lookup k = some x → (k, x) ∈ l
  | [], _, _, h => by simp at h
  | (y, c) :: rest, k, x, h => by
    rw [List.lookup_cons] at h
    by_cases e : k = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have e' : (k == y) = false := by simpa using e
      rw [e'] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup' rest k x h)

theorem batchPoints_use (slots : ℕ) (mode : Mode) (requests : List ClientRequest) (now : List Bool × List (Fin slots)) (draft : Draft Outcome) :
    ∀ point ∈ batchPoints drafter slots mode requests now draft, HasUse [6, 23, 24, 26] (bits point.1) := by
  intro point mem
  obtain ⟨slot, -, mem⟩ := List.mem_flatMap.mp mem
  cases hl : (fitted drafter slots mode requests now draft).lookup slot with
  | none => rw [hl] at mem; simp at mem
  | some o =>
    rw [hl] at mem
    obtain ⟨⟨⟨request, passes⟩, seat⟩, -, e⟩ := List.mem_map.mp (mem_of_lookup' _ _ _ hl)
    obtain ⟨-, e⟩ := Prod.mk.inj e
    cases o with
    | none => simp at mem
    | some made =>
      have mem : point ∈ made.2 := by simpa using mem
      split at e
      · unfold Drafter.fit at e
        cases hm : drafter.masks mode draft.outcome seat request.prompt request.output with
        | none => rw [hm] at e; cases e
        | some masks =>
          rw [hm] at e
          obtain rfl := Option.some.inj e
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨23, by simp, _, rfl⟩
          · obtain rfl := List.mem_singleton.mp mem
            exact ⟨6, by simp, _, rfl⟩
      · cases e

theorem opened_use (slots : ℕ) (draft : Draft Outcome) (salt : ℕ → Bytes) (reports : List Report) :
    ∀ point ∈ (opened drafter slots draft salt reports).map (·.2), HasUse [6, 23, 24, 26] (bits point.1) := by
  intro point mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  obtain ⟨slot, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨24, by simp, _, rfl⟩

end points

/-- **The compiler's drafter programs inputs of the four seals only**, and draws the salts of a bit check without a question. -/
theorem programs_drafter : Programs (HasUse [6, 23, 24, 26]) honest.drafter where
  batch := batchPoints_use _
  bitCheck n draft reports salted mem point hp := by
    rcases List.mem_append.mp hp with hp | hp
    · exact opened_use _ _ _ _ _ point hp
    · have mem : salted ∈ (((drawList (protocol draft.outcome.1).slots 32).bind fun salts => (drawList (protocol draft.outcome.1).slots 32).bind fun unshown => RandomizedOracleAlgorithm.done
          (salts, (List.range (protocol draft.outcome.1).slots).map fun slot => (tagged 26 (unshown slot ++ littleEndian 32 0), (draft.slot slot).nameSeal))).run fun _ _ => false).support := mem
      rw [VerifiableInference.ManyProofsKit.run_bind] at mem
      obtain ⟨salts, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
      rw [VerifiableInference.ManyProofsKit.run_bind] at mem
      obtain ⟨unshown, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
      obtain ⟨slot, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨26, by simp, _, rfl⟩
  quiet draft := by
    refine quiet_bind (fun salts => ?_) _ (drawList_quiet _ _)
    refine quiet_bind (fun unshown => ?_) _ (drawList_quiet _ _)
    exact trivial

/-! ## 5. World I at the blank secrets lies under the simulator -/

/-- The simulator's side: no texts, what is told drawn from the leak, no further cut. -/
def blankSide (leak : Batch T.Mode → PMF (Told Report)) : Side protocol Report := ⟨fun _ => [], fun batch _ => leak batch, fun _ _ _ => True⟩

/-- **World I at the blank secrets lies under the simulator's ideal world**, from any table that holds the string. -/
theorem blank_under_simulator {admits sizes} (small : honest.Small admits sizes) (L : Letters T) (values : L.values = unasked)
    (leak : Batch T.Mode → PMF (Told Report)) {table : Table} (known : Asked table ((drawString (protocol honest.first).randomString).withValues L.values))
    (clean : CleanStart honest L.atStart L.values L.ok honest.blank (stringAt honest L.values table))
    (scheduler : ServiceView (proofsOnly T.Mode (List ProofFiles) Report) → Option (Batch T.Mode))
    (adversary : Commitment → List ProofFiles → Adversary (proofsOnly T.Mode (List ProofFiles) Report)) (count : ℕ) :
    Under ((draftedI honest.drafter (HasUse [6, 23, 24, 26])
        (honest.makerI L honest.blank (stringAt honest L.values table) (blankSide leak)) table (fun mode => (protocol mode).slots) (protocol honest.first).slots).experiment
          scheduler adversary count).run
      (((honest.simulator table).world leak count).experiment scheduler adversary count) := by
  rw [simulator_drafted honest small.draws, ← values]
  refine UnderA.under ((draftedI_underA (makerUnder honest small L honest.blank (blankSide leak) (fun batch _ => leak batch) (fun _ _ => rfl) known clean)
    (programs_drafter honest) _ _).experiment (fun _ _ _ => trivial) adversary count) ?_
  exact (draftedA_world honest.drafter _ _ _ (fun _ => True) (fun _ _ _ _ => Under.of_map _) table _ _).experiment
    (fun _ _ _ => trivial) adversary count

end FlashProve.Compiler.Twin2
