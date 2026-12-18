-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/GuessI.lean: a batch's step of the marked world (Hide/Twin2/MarkedI) at a draft of world I's maker, as an image of the law of Hide/Twin2/HitsDraft; so what the step shows and keeps
guesses an input that it hides no better than draft_hits allows. About definitions, not programs.
-/
import Hide.Twin2.MarkedI
import Hide.Twin2.HitsDraft
import Hide.Twin2.DraftClean
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {α β : Type}

theorem runL_map (f : α → β) : ∀ (p : DeterministicOracleAlgorithm α) (t : Table), runL (p >>= fun a => pure (f a)) t = (runL p t).map fun z => (f z.1, z.2)
  | .done a, t => (PMF.pure_map (fun z : α × Table × List BitString => (f z.1, z.2)) (a, t, [])).symm
  | .query x next, t => by
    show (t.answer x).bind _ = ((t.answer x).bind _).map _
    rw [PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    show (runL (next r.1 >>= fun a => pure (f a)) r.2).map _ = _
    rw [runL_map f (next r.1) r.2, PMF.map_comp, PMF.map_comp]
    rfl

/-- A table with a set of entries added. -/
def addAll (t : Table) (entries : Set (BitString × Digest)) : Table := fun x => (t x).or (if h : ∃ d, (x, d) ∈ entries then some h.choose else none)

theorem add_eq_addAll {entries : Entries} (functional : Functional entries) (t : Table) : add t entries = addAll t {y | y ∈ entries} := by
  funext x
  rw [add_apply, addAll]
  refine congrArg (t x).or ?_
  by_cases h : ∃ d, (x, d) ∈ ({y | y ∈ entries} : Set (BitString × Digest))
  · rw [dif_pos h]
    obtain ⟨d, hd⟩ := lookup_some_of_mem (show (x, h.choose) ∈ entries from h.choose_spec)
    rw [hd]
    exact congrArg some (functional _ (mem_of_lookup _ _ _ hd) _ h.choose_spec rfl)
  · rw [dif_neg h]
    cases hd : entries.lookup x with
    | none => rfl
    | some d => exact absurd ⟨d, mem_of_lookup _ _ _ hd⟩ h

theorem sum_event {X Y : Type} (p : PMF X) (f : X → Option Y) (bad : Y → Prop) :
    (∑' y, if bad y then (p.map f) (some y) else 0) = eventProbability p {x | ∃ y, f x = some y ∧ bad y} := by
  rw [eventProbability, PMF.toOuterMeasure_apply]
  have : ∀ y, (if bad y then (p.map f) (some y) else 0) = ∑' x, if some y = f x ∧ bad y then p x else 0 := fun y => by
    by_cases h : bad y
    · rw [if_pos h, PMF.map_apply]; exact tsum_congr fun x => by simp [h]
    · simp [h]
  rw [tsum_congr this, ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  cases hf : f x with
  | none => simp [Set.indicator, hf]
  | some y => rw [tsum_eq_single y fun y' ne => by simp [ne]]; simp [Set.indicator, hf]

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report Outcome : Type} {Tape : T.Mode → Type} {verdictOf : Report → Option Verdict}

/-- What a batch shows and what the marked world keeps, from the table after the file's public entries, the draft and what is told. -/
def outAt (drafter : Drafter T.Mode (List ProofFiles) Outcome Verdict Report verdictOf) (slotsOf : T.Mode → ℕ) (p : PubL Outcome Report) (batch : Batch T.Mode) (t : Table)
    (made : Draft Outcome × Told Report) : Shown (proofsOnly T.Mode (List ProofFiles) Report) × PubL Outcome Report :=
  let now := (made.2.1.1, inside (slotsOf batch.mode) made.2.1.2)
  let shown := batchShown drafter (slotsOf batch.mode) batch.mode batch.corrupted now made.1
  ((batch.mode, shown.1, batch.corrupted.zipIdx.map fun member => (member.1, shown.2 member.2)),
    ⟨programAll t (batchPoints drafter (slotsOf batch.mode) batch.mode batch.corrupted now made.1), [], bareDrafts (p.drafts ++ [(made.1, none)]), p.reports ++ [made.2.2], [], [], False⟩)

theorem outAt_trim (drafter : Drafter T.Mode (List ProofFiles) Outcome Verdict Report verdictOf) (slotsOf : T.Mode → ℕ) (p : PubL Outcome Report) (batch : Batch T.Mode) (t : Table)
    (draft : Draft Outcome) (told : Told Report) : outAt drafter slotsOf p batch t (trim (slotsOf batch.mode) draft, told) = outAt drafter slotsOf p batch t (draft, told) := by
  simp only [outAt, batchShown, batchPoints, fitted_trim, bareDrafts, List.map_append, List.map_cons, trim_trim]
  rfl

variable {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report} {admits sizes} (form : honest.Form admits sizes)
  {string secrets coins randomness} {value : Value protocol Tape} {shelf : Shelf} (h : Shelved honest value shelf secrets string coins randomness) (S : T.Mode → Finset Bd) (v)
  (side : Side protocol Report) (b : Batch T.Mode) {members : List (ClientRequest × Bool)} (texts : side.texts b = members.map fun member => (member.1.prompt, member.1.output))

include form h texts in
theorem seated_fresh : seatedAt honest side value b = (lawOf (honest.seededTape b.mode)).bind fun tape => (saltLaw sizes.oracles (protocol b.mode).slots).map fun σ =>
    (Twin.salted sizes.oracles σ (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ tape), honest.slot tape) := by
  rw [seatedAt, h.provers, texts]
  exact salted_law sizes.oracles _ _ (form.saltsOnline b.mode secrets randomness _)

/-- The draws of a draft: tape, salts, what is told, seals, labels, and the run of the heads on the table. -/
def batchDraws (before : Before T Secrets) (told : (ℕ → ℕ) → PMF (Told Report)) (pre : ℕ → PMF ((Bytes × Bytes) × Table × List BitString)) (oracles : ℕ) (S : T.Mode → Finset Bd) :=
  (lawOf (honest.seededTape before.batch.mode)).bind fun z => (saltLaw oracles (protocol before.batch.mode).slots).bind fun σ => (told (honest.slot z)).bind fun t =>
    (lawOf (drawList (4 * (protocol before.batch.mode).slots) 32)).bind fun d => (Addr.labLaw (S before.batch.mode)).bind fun ω => (pre (honest.prover before z).copy).map fun x => (z, σ, t, d, ω, x)

include form h texts in
/-- **A draft's file on the table, from its draws.** -/
theorem fileO_draws (t : Table) : let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩
    fileO t (draftLaw honest S v side value b) =
      (batchDraws (honest := honest) before (side.told b) (fun copy => runL ((statementsOf value.kept copy).withValues v) t) sizes.oracles S).map fun (z, σ, told, d, ω, x) =>
        let P := Twin.salted sizes.oracles σ (honest.prover before z)
        if DraftOk S v b.mode value.kept P d ω ∧ side.follows b (P, honest.slot z) (draftPlay (protocol b.mode) value.kept P ω).result.1 then
          some (draftFiled b.mode value P told d ω x.1, x.2) else none := by
  intro before
  rw [draftLaw, seated_fresh form h side b texts, fileO, draftFrom, batchDraws]
  simp only [obind, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun z => congrArg _ (funext fun σ => congrArg _ (funext fun told => congrArg _ (funext fun d => congrArg _ (funext fun ω => ?_)))))
  split_ifs with ok
  · simp only [Option.elim]
    rw [runL_map, PMF.map_comp, (salted_copy ..).1]
    rfl
  · exact (PMF.map_const _ _).symm

include form h texts in
/-- A draft that isn't cut asks at most twice the slots and the first attempt's questions. -/
theorem seated_few (runs : honest.Runs ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ admits) : ∀ P ∈ (seatedAt honest side value b).support, ∀ d ω statements,
    DraftOk S v b.mode value.kept P.1 d ω → (draftRun b.mode value.kept P.1 d ω statements).2.length ≤ 2 * sizes.slots + sizes.batch := by
  intro P m d ω statements ok
  rw [seatedAt, h.provers, texts] at m
  obtain ⟨tape, drawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  obtain ⟨a, c⟩ := h.data _ _ ok.1 ok.2.1
  have same : draftAttempts (protocol b.mode) value.kept (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ tape) =
      honest.attempts ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ tape := by
    unfold draftAttempts
    rw [h.drawn]
    exact congrArg₂ _ a c
  refine (draft_length (protocol b.mode) value.kept _ ω _ statements (asks := sizes.batch) fun statement trees => ?_).trans ?_
  · exact same ▸ (form.online _ runs tape drawn).2 statement trees
  · have := (form.slots b.mode).2
    simp only [sealLeaves, List.length_map, List.length_range]
    omega

include form h texts in
/-- **What a batch's step shows and keeps guesses what it hides no better than draft_hits allows.** -/
theorem batch_guess {leak bounds} (hides : honest.Hides leak admits bounds) (runs : honest.Runs ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ admits)
    (told' : Told Report → PMF (Told Report)) (tells : ∀ tape, side.told b (honest.slot tape) = told' (honest.told ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ tape)) {N : ℕ}
    (few : ∀ P ∈ (seatedAt honest side value b).support, ∀ d ω statements, DraftOk S v b.mode value.kept P.1 d ω → (draftRun b.mode value.kept P.1 d ω statements).2.length ≤ N)
    (drafter : Drafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report verdictOf) (programmed) (M : MakerI T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Report)
    (table slots) (s : (markedI drafter programmed M table (fun mode => (protocol mode).slots) slots).State) (draft : M.draft s.2.1 b = draftLaw honest S v side value b)
    (guess : Shown (proofsOnly T.Mode (List ProofFiles) Report) × (markedI drafter programmed M table (fun mode => (protocol mode).slots) slots).State → BitString) :
    (∑' x, if guess x.1 ∈ x.2.2 then (markedI drafter programmed M table (fun mode => (protocol mode).slots) slots).batch s b (some x) else 0) ≤
      sizes.oracles / 2 ^ 256 + N / 2 ^ 512 + 3 * sizes.oracles * N * bounds.guess := by
  refine le_trans ?_ (draft_hits (before := ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩) hides form.toSmall runs h S v told' tells
    (fun copy => runL ((statementsOf value.kept copy).withValues v) s.1.table) (·.1) N fun y =>
      let out := outAt drafter (fun mode => (protocol mode).slots) s.1 b (addAll y.1.2.1 (y.2.2.1 ∪ y.2.2.2)) y.2.1
      guess (out.1, out.2, s.2))
  have step : (markedI drafter programmed M table (fun mode => (protocol mode).slots) slots).batch s b = (fileB s.1.table (M.draft s.2.1 b)).map _ := rfl
  rw [draft, fileB, fileO_draws form h S v side b texts, PMF.map_comp, PMF.map_comp] at step
  rw [step]
  refine (sum_event _ _ _).le.trans (event_mono fun ⟨z, σ, told, d, ω, x⟩ nz ⟨y, e, hit⟩ => ?_)
  simp only [Function.comp] at e
  split_ifs at e with ok
  swap
  · cases e
  simp only [Option.bind_some] at e
  split_ifs at e with functional
  swap
  · cases e
  simp only [Option.bind_some] at e
  split_ifs at e with fit
  obtain rfl := Option.some.inj e
  have seated : (Twin.salted sizes.oracles σ (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ z), honest.slot z) ∈ (seatedAt honest side value b).support := by
    rw [seated_fresh form h side b texts]
    simp only [batchDraws, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at nz
    obtain ⟨_, m, _, m', _, -, _, -, _, -, _, -, rfl, rfl, -⟩ := nz
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, m, (PMF.mem_support_map_iff _ _ _).2 ⟨_, m', rfl⟩⟩
  obtain ⟨dg, hd⟩ := Option.ne_none_iff_exists'.1 hit
  refine ⟨ok.1, few _ seated d ω x.1 ok.1, _, mem_of_lookup _ _ _ hd, congrArg guess ?_⟩
  have sets : ∀ a c : Entries, ({y | y ∈ a} ∪ {y | y ∈ c} : Set (BitString × Digest)) = {y | y ∈ a ++ c} := fun a c => Set.ext fun _ => List.mem_append.symm
  simp only [sets, ← add_eq_addAll functional]
  rw [outAt_trim drafter (fun mode => (protocol mode).slots) s.1 b]
  rfl

end FlashProve.Compiler.Twin2
