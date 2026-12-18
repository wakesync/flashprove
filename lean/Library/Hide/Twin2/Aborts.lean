-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Aborts.lean: the aborts of the marked world: the maker's cut and the misfits.
-/
import Hide.Twin2.CountsAt
import Hide.Twin2.DraftMisfit
import Hide.Twin2.DraftCut

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {α β : Type}

/-- The file misfits. -/
def Misfit (programmed : BitString → Prop) (first : Entries) : Set (Option (Filed α × Table × List BitString)) :=
  {o | ∃ r, o = some r ∧ ¬ (Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf first)) ∧ r.1.Dark programmed)}

theorem fileO_none (t : Table) (law : FileLaw α) : fileO t law none = law none := by
  rw [fileO, lost_obind, ENNReal.tsum_eq_zero.2 fun _ => by simp [PMF.map_apply], add_zero]

/-- A step that aborts at the cut, at entries with two answers, or at a misfit. -/
theorem cut_or_misfit {programmed : BitString → Prop} {first : Entries} {t : Table} {law : FileLaw α} {G : Filed α × Table × List BitString → Option β}
    (goes : ∀ r, Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf first)) ∧ r.1.Dark programmed → G r ≠ none)
    (fine : ∀ r, fileO t law (some r) ≠ 0 → Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf first)) → Functional (r.1.now ++ r.1.again)) :
    ((fileB t law).map fun o => o.bind G) none ≤
      law none + eventProbability (fileO t law) (Misfit programmed first) := by
  rw [fileB, PMF.map_comp, PMF.map_apply, tsum_opt, event_eq_avg, avg, tsum_opt, ← fileO_none t, ← add_assoc]
  refine add_le_add (le_trans (by simp) le_self_add) (ENNReal.tsum_le_tsum fun r => ?_)
  by_cases zero : fileO t law (some r) = 0
  · simp [zero]
  by_cases bad : ¬ (Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf first)) ∧ r.1.Dark programmed)
  · rw [if_pos (show some r ∈ Misfit programmed first from ⟨r, rfl, bad⟩), mul_one]
    split_ifs <;> simp
  · simp only [Function.comp, Option.bind_some, if_pos (fine r zero (not_not.1 bad).1), if_neg (goes r (not_not.1 bad)).symm]
    exact zero_le

theorem fileO_some {t : Table} {law : FileLaw α} {r} (h : fileO t law (some r) ≠ 0) : ∃ program, law (some program) ≠ 0 ∧ runL program t r ≠ 0 := by
  obtain ⟨program, a, m⟩ := obind_support h
  obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  exact ⟨program, a, Option.some.inj e ▸ hz⟩

section
variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict} {drafter : Drafter Mode Published Outcome Verdict Report verdictOf}
  {programmed : BitString → Prop} {maker : MakerI Mode Published Outcome Report} {table : Table} {slotsOf : Mode → ℕ} {slots : ℕ} {rowsOf : maker.Kept → Entries}
  (rows : RowsOf drafter programmed maker rowsOf)
include rows

theorem marked_start_le : (markedI drafter programmed maker table slotsOf slots).start none ≤ maker.start none + eventProbability (fileO table maker.start) (Misfit programmed []) :=
  cut_or_misfit (fun _ fits e => nomatch (if_neg (not_not.2 fits)).symm.trans e) fun r ne fits => by
    obtain ⟨program, a, b⟩ := fileO_some ne
    rw [List.eq_nil_iff_forall_not_mem.2 fun e m => List.not_mem_nil (rows.first.runL a b e m), List.append_nil]
    exact fun e m e' m' same => congrArg Prod.snd (List.inj_on_of_nodup_map fits.1 (List.mem_append_left _ m) (List.mem_append_left _ m') same)

theorem marked_batch_le {good most t s} (knows : Knows maker rowsOf good most t s) (functional : Functional (rowsOf s.2.1)) (b) :
    (markedI drafter programmed maker table slotsOf slots).batch s b none ≤ maker.draft s.2.1 b none + eventProbability (fileO s.1.table (maker.draft s.2.1 b)) (Misfit programmed s.2.2) :=
  cut_or_misfit (fun _ fits e => nomatch (if_neg (not_not.2 fits)).symm.trans e) fun r ne fits => by
    obtain ⟨program, a, run⟩ := fileO_some ne
    have row := (rows.draft _ b).runL a run
    have old (e) (m : e ∈ r.1.again) : layer r.2.1 (tableOf s.2.2) e.1 ≠ none := by
      have := knows.2.1 e (row e m)
      rw [layer_ne] at this ⊢
      exact this.imp_left fun h => (runL_ne _ _ _ run _).2 (.inl h)
    intro e m e' m' same
    rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 m' with m' | m'
    · exact congrArg Prod.snd (List.inj_on_of_nodup_map fits.1 (List.mem_append_left _ m) (List.mem_append_left _ m') same)
    · exact (old e' m' (same ▸ fits.2 e (List.mem_append_left _ m))).elim
    · exact (old e m (same ▸ fits.2 e' (List.mem_append_left _ m'))).elim
    · exact functional e (row e m) e' (row e' m') same

end

/-! ## At the maker with explicit salts -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}
  {leak admits bounds} (hides : honest.Hides leak admits bounds) {sizes} (form : honest.Form admits sizes) {secrets : Secrets} {string} (starts : honest.Starts secrets string)
  {v : BitString → Option Digest} (quiet : ∀ x, Quiet4 x → v x = none) (side : Side protocol Report)
include hides form starts

theorem copies_pos (mode : T.Mode) : 0 < (protocol mode).model.copies := by
  obtain ⟨r, hr⟩ := (lawOf honest.sample).support_nonempty
  obtain ⟨-, -, -, pos, same, -⟩ := (form.offline secrets string (fun _ => ⟨default, default, default⟩) starts r hr).2 _ List.mem_cons_self
  rw [(at_first string secrets form.toSmall mode (fun _ => ⟨default, default, default⟩) r).2.1, ← same]
  exact pos

include quiet in
/-- The cut of a draft, at the listed addresses. -/
theorem draft_cut_at {coins randomness} {value : Value protocol Tape} {shelf : Shelf} (h : Shelved honest value shelf secrets string coins randomness) (b : Batch T.Mode) {members}
    (texts : side.texts b = members.map fun member : ClientRequest × Bool => (member.1.prompt, member.1.output))
    (runs : honest.Runs ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ admits)
    (follows : let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩
      ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        side.follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1) :
    draftLaw honest (fun _ => draftAddrs sizes) v side value b none ≤ hides.abort string + sizes.states / 2 ^ 369 := by
  refine (draft_cut hides form.toSmall h _ v side b texts runs (copies_pos hides form starts _) (cells_listed sizes) (tries_listed sizes) follows (ε := 0) ?_).trans_eq (add_zero _)
  refine avg_le _ fun tape mem => avg_le _ fun drawn _ => avg_le _ fun ω _ => (if_neg fun ⟨kept, finds, no⟩ => no ?_).le
  obtain ⟨one, le⟩ := copy_inside hides runs mem kept
  have pos := copies_pos hides form starts b.mode
  replace le : (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ tape).copy ≤ (protocol b.mode).model.copies := by dsimp only at le; omega
  refine (draftOk_clean form.toSmall runs mem ?_ quiet drawn ω one le kept finds).2.2.2.2.2
  obtain ⟨x, y⟩ := h.data _ _ one le
  unfold draftAttempts
  rw [h.drawn, x, y]
  rfl

variable {keys : List HeldKey} (nodup : keys.Nodup) (table : Table) (slots : ℕ) (programmed : BitString → Prop)

include nodup in
/-- **(1) The start's abort.** -/
theorem start_abort (S') {rowsOf} (rows : RowsOf honest.drafter programmed (makerS honest (box (startBound sizes (protocol honest.first).model.copies)) S' v (startOk honest) secrets string side keys) rowsOf)
    {ε : ℝ≥0∞} (misfit : eventProbability (fileO table (makerS honest (box (startBound sizes (protocol honest.first).model.copies)) S' v (startOk honest) secrets string side keys).start)
      (Misfit programmed []) ≤ ε) :
    (markedI honest.drafter programmed (makerS honest (box (startBound sizes (protocol honest.first).model.copies)) S' v (startOk honest) secrets string side keys) table
      (fun mode => (protocol mode).slots) slots).start none ≤ hides.abort string + 2 * (sizes.states / 2 ^ 369) + ε :=
  (marked_start_le rows).trans (add_le_add (start_cut_salted hides form starts _ S' v side nodup
    (fun i two k lt j lt' => mem_box ⟨by unfold startBound; omega, by unfold startBound; omega, by unfold startBound; omega⟩)
    fun i two k lt j lt' => mem_box ⟨by unfold startBound; omega, by unfold startBound; omega, by unfold startBound; omega⟩) misfit)

include quiet in
/-- **(2) A batch's abort.** -/
theorem batch_abort (S) (members : Batch T.Mode → List (ClientRequest × Bool)) (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
    (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])
    (follows : ∀ b coins randomness, let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      honest.Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        side.follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1)
    {rowsOf} (rows : RowsOf honest.drafter programmed (makerS honest S (fun _ => draftAddrs sizes) v (startOk honest) secrets string side keys) rowsOf)
    {good most t s} (shelved : ∀ k, good k → GoodS honest keys v string S (fun _ => draftAddrs sizes) secrets side k)
    (knows : Knows (makerS honest S (fun _ => draftAddrs sizes) v (startOk honest) secrets string side keys) rowsOf good most t s) (functional : Functional (rowsOf s.2.1)) {b} (okb : ok b)
    {ε : ℝ≥0∞} (misfit : eventProbability (fileO s.1.table (draftLaw honest (fun _ => draftAddrs sizes) v side s.2.1.2 b)) (Misfit programmed s.2.2) ≤ ε) :
    (markedI honest.drafter programmed (makerS honest S (fun _ => draftAddrs sizes) v (startOk honest) secrets string side keys) table
      (fun mode => (protocol mode).slots) slots).batch s b none ≤ hides.abort string + sizes.states / 2 ^ 369 + ε :=
  have fine := shelved _ knows.1
  have runs := runs_of form starts members ok may fine.2.1 fine.2.2 okb
  (marked_batch_le rows knows functional b).trans (add_le_add (draft_cut_at hides form starts quiet side fine.1 b (texts b) runs (follows b _ _ runs)) misfit)

omit hides form starts in
theorem runL_only {P : BitString → Prop} (v : BitString → Option Digest) : ∀ (p : DeterministicOracleAlgorithm α), p.asExperimentStep.AsksOnly P → ∀ t x, runL (p.withValues v) t x ≠ 0 → ∀ y ∈ x.2.2, P y
  | .done _, _, _, _, ne, _, m => by obtain rfl := pure_mass ne; cases m
  | .query q next, only, t, x, ne, y, m => by
    unfold DeterministicOracleAlgorithm.withValues at ne
    split at ne
    · exact runL_only v _ (only.2 _) t x ne y m
    · obtain ⟨r, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 ne
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
      rcases List.mem_append.1 m with here | later
      · obtain rfl : y = q := by split_ifs at here <;> simp_all
        exact only.1
      · exact runL_only v _ (only.2 _) _ z hz y later

omit hides form starts in
theorem HeadsOf.only {kept : Kept} (h : HeadsOf kept) (c : ℕ) : (statementsOf kept c).asExperimentStep.AsksOnly fun y => ∃ b, y = HashCore.Hide.Twin2.bits (tagged 9 b) := by
  unfold statementsOf
  rcases h c with ⟨⟨a, e⟩ | ⟨a, x, y, e⟩, ⟨a', e'⟩ | ⟨a', x', y', e'⟩⟩ <;> rw [e, e']
  · trivial
  · exact ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => trivial⟩⟩
  · exact ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => trivial⟩⟩
  · exact ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, fun _ => trivial⟩⟩⟩⟩

include quiet in
/-- **(2), in the form of lost_at's premise "abort".** -/
theorem batch_abort_at (S) (members : Batch T.Mode → List (ClientRequest × Bool)) (texts : ∀ b, side.texts b = (members b).map fun member => (member.1.prompt, member.1.output)) (ok : Batch T.Mode → Prop)
    (may : ∀ b, ok b → honest.Valid secrets ∧ admits b.mode ((members b).map (·.1)) ∨ secrets = honest.blank ∧ members b = [])
    (follows : ∀ b coins randomness, let before : Before T Secrets := ⟨secrets, string, ⟨b.mode, members b⟩, coins, randomness⟩
      honest.Runs before admits → ∀ tape ∈ (lawOf (honest.seededTape b.mode)).support, ∀ tosses, (honest.play before tape tosses).result.2 = true →
        side.follows b (honest.prover before tape, honest.slot tape) (honest.play before tape tosses).result.1)
    (dark : ∀ x, programmed x → v x ≠ none) {rowsOf}
    (rows : RowsOf honest.drafter programmed (makerS honest S (fun _ => draftAddrs sizes) v (startOk honest) secrets string side keys) rowsOf) {most} (t s b)
    (knows : Knows (makerS honest S (fun _ => draftAddrs sizes) v (startOk honest) secrets string side keys) rowsOf (GoodH honest keys v string S (fun _ => draftAddrs sizes) secrets side) most t s)
    (functional : Functional (rowsOf s.2.1)) (okb : ok b) :
    (markedI honest.drafter programmed (makerS honest S (fun _ => draftAddrs sizes) v (startOk honest) secrets string side keys) table (fun mode => (protocol mode).slots) slots).batch s b none ≤
      (hides.abort string + sizes.states / 2 ^ 369 + draftApart sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess) +
        t * draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess := by
  obtain ⟨l, len, all⟩ := knows.few
  have fine := knows.1.1
  rw [add_assoc]
  refine batch_abort hides form starts quiet side table slots programmed S members texts ok may follows rows (fun _ h => h.1) knows functional okb
    ((draft_misfit hides form fine.1 _ v side b (texts b) (runs_of form starts members ok may fine.2.1 fine.2.2 okb) dark s.1.table s.2.2 l (fun x h => all x (layer_ne.2 h))
      fun copy => runL_only v _ (knows.1.2.only copy) _).trans ?_)
  gcongr

end FlashProve.Compiler.Twin2
