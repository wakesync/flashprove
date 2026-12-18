-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/HitsDraft.lean: the hidden entries of a draft in world I against a guess from the render of its view.
About definitions, not programs.
-/
import Hide.Twin2.HitsOne
import Hide.Twin2.DraftView
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin
variable {Safeguard Verdict : Type} {T : ServiceTypes} {Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}

theorem event_mono {X : Type} {p : PMF X} {E E' : Set X} (h : ∀ x ∈ p.support, x ∈ E → x ∈ E') : eventProbability p E ≤ eventProbability p E' :=
  p.toOuterMeasure_mono fun x m => h x m.2 m.1

theorem draft_log {mode : T.Mode} (kept : Kept) (prover : (protocol mode).Prover) (drawn ω statements) (finds : HashCore.Hide.Twin2.Finds ω Bd.proof (draftPlay (protocol mode) kept prover ω).moves 0) :
    ∃ replay : List (Addr.Entry Bd), (∀ e ∈ replay, ∃ a, e.1 = Bd.proof a ∧ ∀ k (l : Loc), a ≠ l.ad k) ∧ ∃ log, (draftRun mode kept prover drawn ω statements).2 =
      (Addr.labRun ω (slotsA (sealLeaves (protocol := protocol) mode drawn))).2 ++ log ∧ log.Perm (replay ++ treeLogs ω Bd.proof (draftPlay (protocol mode) kept prover ω).sent 0) := by
  have w := fun statement => (write_replay ω (fun _ => Bd.proof) (prover.attempts kept.string (kept.model.data prover.copy) (kept.safeguard.data prover.copy)) false (protocol mode).label statement
    .nil finds nofun).2
  simp only [draftRun, draftA, slotsA, labRun_bind, labRun_pure, List.append_nil, List.append_assoc]
  rw [(write_blind ω _ _ _ _ _ _ []).2.2]
  exact ⟨_, attempt_states ω Bd.proof _ _ _ _ _, _, rfl, w _⟩

/-- A hidden entry of a draft is a shut entry of one of its proof's trees; these have room in the log. -/
theorem draft_shut {S v} {mode : T.Mode} {value : Value protocol Tape} {prover : (protocol mode).Prover} {drawn ω} (ok : DraftOk S v mode value.kept prover drawn ω) (told : Told Report) (statements) {O N : ℕ}
    (few : (draftRun mode value.kept prover drawn ω statements).2.length ≤ N) : let play := draftPlay (protocol mode) value.kept prover ω
    Room Bd.proof (S mode) O N play.moves ∧ ∀ x ∈ (draftFiled mode value prover told drawn ω statements).shut,
      ∃ k, ∃ o ∈ play.sent[k]?, ∃ e ∈ (TL.of ω Bd.proof k).shut o.2.1 o.2.2 (FlashProve.Compiler.opened play.moves o.1), e.2 = x := by
  intro play
  obtain ⟨replay, states, log, e, perm⟩ := draft_log value.kept prover drawn ω statements ok.2.2.2.1
  have sub : ∀ x ∈ treeLogs ω Bd.proof play.sent 0, x.1 ∈ S mode := fun x m => (ok.2.2.2.2.2 statements).2.1 x (e ▸ List.mem_append_right _ (perm.symm.subset (List.mem_append_right _ m)))
  have len : (treeLogs ω Bd.proof play.sent 0).length ≤ N := by
    refine le_trans ?_ few
    rw [e, List.length_append, perm.length_eq, List.length_append]; exact le_add_self.trans le_add_self
  refine ⟨⟨le_trans ?_ len, fun k s hs a ha => ?_⟩, fun x m => ?_⟩
  · have : ∀ (sent : Oracles (protocol mode).Name) j O, ∑ k ∈ Finset.range O, ((sent[k]?).elim 0 fun o => (addrs o.2.1).length) ≤ (treeLogs ω Bd.proof sent j).length := fun sent => by
      induction sent with
      | nil => simp
      | cons o l ih =>
        intro j O
        obtain _ | O := O
        · simp
        have := ih (j + 1) O
        rw [treeLogs_eq] at this ⊢
        rw [Finset.sum_range_succ', List.zipIdx_cons, List.flatMap_cons, List.length_append, Nat.add_comm]
        exact Nat.add_le_add (by rw [lift, List.length_map, ← List.length_map (·.1), log_addrs]; rfl) this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (this play.sent 0 O)
    rw [pubOf, ← show play.sent.map _ = oraclesOf play.moves from play_sent _ _ _ [] [] rfl, List.getElem?_map]
    cases play.sent[k]? <;> rfl
  · obtain ⟨o, ho, rfl⟩ := pubOf_play hs
    obtain ⟨e', b, rfl⟩ := List.mem_map.1 (log_addrs (TL.of ω Bd.proof k) _ o.2.2 ▸ ha)
    exact sub (_, e'.2) (treeLogs_eq ω _ _ _ ▸ List.mem_flatMap.2 ⟨(o, k), List.mem_zipIdx_iff_getElem?.2 ho, List.mem_map_of_mem b⟩)
  · obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨m, no⟩ := List.mem_filter.1 m'
    have no : ¬ draftClass (protocol mode) value.kept prover ω y.1 = .now := by simpa using no
    rcases List.mem_append.1 (e ▸ m) with m | m
    · exact absurd (slotsA_now ω _ _ _ _ y m) no
    · exact (log_split (now := fun a => draftClass (protocol mode) value.kept prover ω a = .now) (fun _ => Iff.rfl) perm states).2 y m no

/-- **No guess from the render of a draft meets its hidden entries**, but for the error. The tape gives the prover, its first attempt over the given copies and the view; pre stands for the answers at the heads. -/
theorem draft_guess {Ω W X : Type} {S v} {mode : T.Mode} (value : Value protocol Tape) (shelf : Shelf) (law : PMF Ω) (prover : Ω → (protocol mode).Prover)
    (strat : Ω → Strategy (protocol mode).Name ((protocol mode).Outcome × Bool)) (given : Ω → Oracles (protocol mode).Name) (view : Ω → Tosses → ℕ × Shared (protocol mode) × W)
    (link : ∀ z, 1 ≤ (prover z).copy → (prover z).copy ≤ (protocol mode).model.copies →
      ((prover z).attempts value.kept.string (value.kept.model.data (prover z).copy) (value.kept.safeguard.data (prover z).copy) false).2 = strat z)
    (sees : ∀ z τ, (view z τ).1 = (prover z).copy ∧ (view z τ).2.1.2.2.1 = ((strat z).play τ (given z) [] []).moves)
    {told : Ω → PMF (Told Report)} (told' : W → PMF (Told Report)) (tells : ∀ z τ, told z = told' (view z τ).2.2) (pre : ℕ → PMF X) (st : X → Bytes × Bytes) {O N : ℕ} {δ : ℝ≥0∞}
    (reg : ∀ z, law z ≠ 0 → (strat z).Regular ((given z).map fun o => (o.1, o.2.1)) 0 ∧ ∀ τ, ((strat z).play τ (given z) [] []).sent.length ≤ O)
    (shut : ∀ τ y (g : ℕ × Shared (protocol mode) × W → Bytes), eventProbability law {z | ((strat z).play τ (given z) [] []).result.2 = true ∧
      ¬ ((strat z).play τ (given z) [] []).Opens y ∧ ((strat z).play τ (given z) [] []).part y = some (g (view z τ))} ≤ δ)
    (guess : X × Told Report × (ℕ × Shared (protocol mode) × W) × Draft (Σ mode, (protocol mode).Outcome) × Entries → BitString) :
    eventProbability (law.bind fun z => (saltLaw O (protocol mode).slots).bind fun σ => (told z).bind fun t => (lawOf (drawList (4 * (protocol mode).slots) 32)).bind fun d =>
        (Addr.labLaw (S mode)).bind fun ω => (pre (prover z).copy).map fun x => (z, σ, t, d, ω, x))
      {(z, σ, t, d, ω, x) | let o := view z (tossesAt ω Bd.proof)
        DraftOk S v mode value.kept (Twin.salted O σ (prover z)) d ω ∧ (draftRun mode value.kept (Twin.salted O σ (prover z)) d ω (st x)).2.length ≤ N ∧
        ∃ e ∈ (draftFiled mode value (Twin.salted O σ (prover z)) t d ω (st x)).shut, e.1 = guess (x, t, o, draftOf mode shelf ω σ o.1 o.2.1 d (st x),
          nowOf (protocol mode) shelf ω σ.1 o.1 o.2.1 (sealLeaves (protocol := protocol) mode d) (st x))} ≤
      O / 2 ^ 256 + N / 2 ^ 512 + 3 * O * N * δ := by
  let q := draws (lawOf (drawBytes 40)) (List.range (protocol mode).slots)
  let k' (o : ℕ × Shared (protocol mode) × W) := both q (both q (both (told' o.2.2) (both (lawOf (drawList (4 * (protocol mode).slots) 32)) (pre o.1))))
  let k (z : Ω) := both q (both q (both (told z) (both (lawOf (drawList (4 * (protocol mode).slots) 32)) (pre (prover z).copy))))
  let slots (d : ℕ → Bytes) (ω : Bd → Digest) := Addr.labRun ω (slotsA (sealLeaves (protocol := protocol) mode d))
  have off : ∀ d ω ω', (∀ a, (∀ b, a ≠ Bd.proof b) → ω' a = ω a) → slots d ω' = slots d ω := fun d ω ω' h => labRun_congr _ fun e m => h _ fun b c => by
    simp only [slotsA, labRun_bind, labRun_mapM, labRun_ask, List.mem_append, List.mem_flatMap, List.mem_singleton] at m
    rcases m with ⟨_, -, rfl⟩ | m
    · cases c
    · obtain ⟨a, q⟩ := levelsA_at ω _ _ _ _ _ e m
      rw [q] at c; cases c
  have main := proof_guess (law.bind fun z => (k z).map (z, ·)) (i := Bd.proof) (fun _ _ e => by cases e; rfl) (S mode) (O := O) (N := N) (δ := δ) (fun z => strat z.1) (fun z => given z.1)
    (fun z τ => (view z.1 τ, z.2)) (fun z τ => ((strat z.1).play τ (given z.1) [] []).result.2 = true) (fun o => o.1.2.1.2.2.1) (fun z τ => (sees z.1 τ).2)
    (fun z nz => reg z.1 (by
      obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 (show z ∈ PMF.support _ from nz)
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact u))
    (fun τ y g => guess_kernel (view := fun z => view z τ) (E := fun z b => let play := (strat z).play τ (given z) [] []
      play.result.2 = true ∧ ¬ play.Opens y ∧ play.part y = some b) (shut τ y) k' (fun z _ _ _ => by dsimp only [k, k']; rw [tells z τ, (sees z τ).1]) fun o x => g (o, x))
    (protocol mode).label (fun o ω => (protocol mode).configuration ++ shelf.kept.hashes ++ (st o.2.2.2.2.2).1 ++ o.1.2.1.2.1 ++ (top (slots o.2.2.2.2.1 ω).1 ++ o.1.2.1.1 ++ (st o.2.2.2.2.2).2))
    (fun o => seenOf (protocol mode) shelf o.1.1) (fun o ω => (o, slots o.2.2.2.2.1 ω)) (fun _ _ _ _ _ => ⟨by rw [off _ _ _ fun a h => dif_neg (h _)], by rw [off _ _ _ fun a h => dif_neg (h _)]⟩)
    fun (⟨o, s⟩, bytes, now) => guess (o.2.2.2.2.2, o.2.2.2.1, o.1, trim (protocol mode).slots ⟨⟨shelf.kept.model.weightsFile, shelf.kept.model.namesFile o.1.1, o.1.2.1.2.1 ++ top s.1 ++ o.1.2.1.1 ++ bytes, [],
      shelf.kept.safeguard.commitment, shelf.kept.safeguard.weightsFile, shelf.kept.safeguard.namesFile o.1.1⟩, top s.1, ⟨mode, o.1.2.1.2.2.2⟩, fun slot =>
      ⟨sealAt (protocol := protocol) mode o.2.2.2.2.1 slot 0, sealAt (protocol := protocol) mode o.2.2.2.2.1 slot 1, sealAt (protocol := protocol) mode o.2.2.2.2.1 slot 2,
        sealAt (protocol := protocol) mode o.2.2.2.2.1 slot 3, o.2.1 slot, o.2.2.1 slot, neighbours s.1 [slot]⟩⟩, logEntries s.2 ++ now)
  refine le_trans ?_ main
  have same : (law.bind fun z => (saltLaw O (protocol mode).slots).bind fun σ => (told z).bind fun t => (lawOf (drawList (4 * (protocol mode).slots) 32)).bind fun d =>
      (Addr.labLaw (S mode)).bind fun ω => (pre (prover z).copy).map fun x => (z, σ, t, d, ω, x)) =
      (Twin.drawn (law.bind fun z => (k z).map (z, ·)) (treeKeys O) (S mode)).map fun u => (u.1.1, (u.2.1, u.1.2.1, u.1.2.2.1), u.1.2.2.2.1, u.1.2.2.2.2.1, u.2.2, u.1.2.2.2.2.2) := by
    simp only [Twin.drawn, k, q, both, saltLaw, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg _ (funext fun z => ?_)
    iterate 4 (rw [PMF.bind_comm]; refine congrArg _ (funext fun _ => ?_))
    rw [PMF.bind_comm (pre _)]
    exact congrArg _ (funext fun _ => PMF.bind_comm ..)
  rw [same, event_map, event_eq, event_eq]
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases nz : Twin.drawn (law.bind fun z => (k z).map (z, ·)) (treeKeys O) (S mode) u = 0
  · simp [nz]
  refine mul_le_mul' le_rfl (Set.indicator_apply_le' (fun ⟨ok, few, e, he, x⟩ => le_of_eq (Set.indicator_of_mem ?_ _).symm) fun _ => zero_le)
  obtain ⟨⟨z, b, c, t, d, r⟩, σ, ω⟩ := u
  have rg := reg z (by
    obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 (show _ ∈ PMF.support _ from (both_ne nz).1)
    obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
    cases e; exact u)
  obtain ⟨room, sh⟩ := draft_shut (O := O) ok t (st r) few
  have pl : draftPlay (protocol mode) value.kept (Twin.salted O (σ, b, c) (prover z)) ω = { (strat z).play (tossesAt ω Bd.proof) [] [] [] with
      sent := sentAll (treeKeys O) σ ((strat z).play (tossesAt ω Bd.proof) [] [] []).sent } := by
    rw [draftPlay, (salted_copy ..).1, salted_attempt, link z ((salted_copy ..).1 ▸ ok.1) ((salted_copy ..).1 ▸ ok.2.1)]; exact play_saltAll ..
  obtain ⟨m1, m2, m3⟩ := play_blind (tossesAt ω Bd.proof) [] (given z) (strat z) [] [] [] rfl
  have op : ∀ n, FlashProve.Compiler.opened ((strat z).play (tossesAt ω Bd.proof) [] [] []).moves n = FlashProve.Compiler.opened ((strat z).play (tossesAt ω Bd.proof) (given z) [] []).moves n :=
    fun n => by rw [← opened_blind, m1, opened_blind]
  have kp := ok.2.2.1
  rw [pl] at room sh kp
  obtain ⟨j, o, ho, e', he', rfl⟩ := sh e he
  rw [Option.mem_def, sentAll_get, Option.map_eq_some_iff] at ho
  obtain ⟨o, ho, rfl⟩ := ho
  have ho : ((strat z).play (tossesAt ω Bd.proof) (given z) [] []).sent[j]? = some o := m3 ▸ ho
  have pub : pubOf ((strat z).play (tossesAt ω Bd.proof) [] [] []).moves = pubOf ((strat z).play (tossesAt ω Bd.proof) (given z) [] []).moves :=
    funext fun j => by simp only [pubOf, ← play_sent _ _ _ [] [] rfl, m3, op]
  refine ⟨m2 ▸ kp, by unfold Room at room ⊢; rwa [← pub], j, o, ho, e', ?_, x.trans (congrArg guess ?_)⟩
  · have car := regular_sent _ _ _ _ _ [] [] rg.1 nofun o (List.mem_of_getElem? ho)
    rw [TL.shut, ← op, log_salts _ _ (leaf' := (saltsAt (treeKeys O) σ j o).2.2) fun p lt => by
      have := mem_treeKeys ((List.getElem?_eq_some_iff.1 ho).1.trans_le (rg.2 _)) (lt.trans_le car.2.1)
      simp only [saltsAt]; split_ifs <;> simp_all]
    exact he'
  · simp only [draftOf, filesOf, nowOf, proofOf, Twin.nowOf, treesNow, logEntries, List.map_append, List.append_assoc, List.map_flatMap, lift, List.map_map, Function.comp_def, slots, (sees z _).2]

/-- **The same at the honest provers**: the guess reads the draft as it is kept (trimmed), what is told, the answers at the heads, and the sets of public entries. -/
theorem draft_hits {Secrets X : Type} {honest : Honest protocol Secrets Tape Report} {leak admits bounds sizes} (hides : honest.Hides leak admits bounds) (small : honest.Small admits sizes)
    {before : Before T Secrets} (runs : honest.Runs before admits) {value : Value protocol Tape} {shelf : Shelf}
    (h : Shelved honest value shelf before.secrets before.string before.coins before.randomness) (S v) {told : (ℕ → ℕ) → PMF (Told Report)} (told' : Told Report → PMF (Told Report))
    (tells : ∀ tape, told (honest.slot tape) = told' (honest.told before tape)) (pre : ℕ → PMF X) (st : X → Bytes × Bytes) (N : ℕ)
    (guess : X × (Draft (Σ mode, (protocol mode).Outcome) × Told Report) × Set (BitString × Digest) × Set (BitString × Digest) → BitString) :
    eventProbability ((lawOf (honest.seededTape before.batch.mode)).bind fun z => (saltLaw sizes.oracles (protocol before.batch.mode).slots).bind fun σ => (told (honest.slot z)).bind fun t =>
        (lawOf (drawList (4 * (protocol before.batch.mode).slots) 32)).bind fun d => (Addr.labLaw (S before.batch.mode)).bind fun ω => (pre (honest.prover before z).copy).map fun x => (z, σ, t, d, ω, x))
      {(z, σ, t, d, ω, x) | let P := Twin.salted sizes.oracles σ (honest.prover before z); let file := draftFiled before.batch.mode value P t d ω (st x)
        DraftOk S v before.batch.mode value.kept P d ω ∧ (draftRun before.batch.mode value.kept P d ω (st x)).2.length ≤ N ∧
        ∃ e ∈ file.shut, e.1 = guess (x, (trim (protocol before.batch.mode).slots file.result.1, file.result.2), {y | y ∈ file.now}, {y | y ∈ file.again})} ≤
      sizes.oracles / 2 ^ 256 + N / 2 ^ 512 + 3 * sizes.oracles * N * bounds.guess := by
  refine le_trans ?_ (draft_guess (S := S) (v := v) value shelf _ (honest.prover before) (fun z => (honest.attempt before z).2) (honest.copies before) (honest.view before)
    (fun z one le => by obtain ⟨a, b⟩ := h.data _ _ one le; rw [h.drawn, a, b]; rfl) (fun _ _ => ⟨rfl, rfl⟩) (told := fun z => told (honest.slot z)) told' (fun z _ => tells z) pre st
    (fun z nz => ⟨(small.online before runs z nz).1.2.1, fun τ => ((small.online before runs z nz).1.2.2 τ).2.2⟩) (fun τ y g => (hides.leavesOnline before τ runs).shut y g)
    fun (x, t, o, d, now) => guess (x, (d, t), {y | y ∈ now}, {y | y ∈ copiesNow _ shelf o.1 o.2.1.2.2.1}))
  refine event_mono fun ⟨z, σ, t, d, ω, x⟩ nz ⟨ok, few, e, he, y⟩ => ?_
  have tape : z ∈ (lawOf (honest.seededTape before.batch.mode)).support := by
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at nz
    obtain ⟨_, m, _, -, _, -, _, -, _, -, _, -, rfl, -⟩ := nz
    exact m
  obtain ⟨-, a, b, c⟩ := filed_render small runs h tape rfl ok t (st x)
  exact ⟨ok, few, e, he, y.trans (congrArg guess (Prod.ext rfl (Prod.ext (Prod.ext a rfl) (Prod.ext (Set.ext b) (Set.ext c)))))⟩

end FlashProve.Compiler.Twin2
