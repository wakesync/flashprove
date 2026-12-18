-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DraftMisfit.lean: how often a draft's file misfits the table: its new entries repeat an input, meet an input that the table or the start's hidden entries hold,
or hide an input that may be programmed. At most (known inputs) times draft_new's bound, and draft_apart's.
About definitions, not programs.
-/
import Hide.Twin2.DraftNew
import Hide.Twin2.GuessI
import Hide.Twin2.Counts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}

/-- draft_new's bound. -/
def draftNew (states oracles slots N : ℕ) (guess : ℝ≥0∞) : ℝ≥0∞ := (states + oracles + slots + 2 : ℕ) / 2 ^ 256 + N / 2 ^ 512 + 3 * oracles * N * guess

/-- draft_apart's bound. -/
def draftApart (states oracles slots N : ℕ) (guess : ℝ≥0∞) : ℝ≥0∞ :=
  (slots * slots + (states + 1) + (states + 1) * (states + 1) + N * oracles : ℕ) / 2 ^ 256 + 2 * N * N / 2 ^ 512 + ((3 * oracles * N).choose 2 : ℕ) * guess

/-- **No input of a draft has use 9**, the use of the heads. -/
theorem draft_nine {Ω X : Type} {S : T.Mode → Finset Bd} {v} {mode : T.Mode} {value : Value protocol Tape} {law : PMF Ω} {prover : Ω → (protocol mode).Prover} {strat given}
    (told : Ω → PMF (Told Report)) (pre : ℕ → PMF X) (st : X → Bytes × Bytes) {O N n : ℕ} {δ : ℝ≥0∞} (h : Firsts value law prover strat given O n δ) {z σ t d ω x}
    (nz : draftDraws law prover told pre (S mode) O (z, σ, t, d, ω, x) ≠ 0) (ok : DraftOk S v mode value.kept (Twin.salted O σ (prover z)) d ω)
    (few : (draftRun mode value.kept (Twin.salted O σ (prover z)) d ω (st x)).2.length ≤ N) (b : Bytes) :
    HashCore.Hide.Twin2.bits (tagged 9 b) ∉ (draftRun mode value.kept (Twin.salted O σ (prover z)) d ω (st x)).2.map (·.2.1) := fun m => by
  rw [draws_eq] at nz
  obtain ⟨u, nu, e⟩ := (PMF.mem_support_map_iff ..).1 (show _ ∈ PMF.support _ from nz)
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  have a := draft_laid (S := S) (v := v) (st := st) u.1.2.2.2.1 (h.link _) (h.reg _ (kernel_pos (both_pos nu).1)) ok few
  have no : ∀ {w : ℕ} {c : Bytes}, w < 128 → w ≠ 9 → HashCore.Hide.Twin2.bits (tagged 9 b) ≠ HashCore.Hide.Twin2.bits (tagged w c) := fun lt ne e =>
    ne (tagged_use (by norm_num) lt (bits_inj e)).1.symm
  have m := a.perm.subset m
  simp only [List.mem_append] at m
  rcases m with ((m | m) | m) | m
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨_, -, e⟩ := List.mem_map.1 m
      exact no (by norm_num) (by norm_num) e.symm
    · exact no (w := 2) (by norm_num) (by norm_num) (List.mem_singleton.1 m)
  · obtain ⟨_, -, -, -, o⟩ := a.owned _ m
    rw [owner_other (by norm_num) (by simp [stateUses])] at o
    cases o
  · rcases fixed_form (h.grove (N := N) told pre) nu a.kept m with ⟨c, ev, e⟩ | ⟨w, hw, c, e⟩
    · exact tagged_even ev (bits_inj e)
    · exact no (by simp at hw; omega) (by simp at hw; omega) e
  · obtain ⟨y, -, e⟩ := List.mem_map.1 m
    obtain ⟨c, ev, f | f⟩ := y.2.input_form y.1.1 (tl fun l => u.2.2 (y.1.2 l))
    · exact tagged_even ev (bits_inj (e.symm.trans f))
    · exact no (by norm_num) (by norm_num) (e.symm.trans f)

variable {honest : Honest protocol Secrets Tape Report} {leak admits bounds sizes}

/-- **Firsts, from Hides and Small.** -/
theorem firsts_of (hides : honest.Hides leak admits bounds) (small : honest.Small admits sizes) {before : Before T Secrets} (runs : honest.Runs before admits)
    {value : Value protocol Tape} {shelf : Shelf} (h : Shelved honest value shelf before.secrets before.string before.coins before.randomness) :
    Firsts value (lawOf (honest.seededTape before.batch.mode)) (honest.prover before) (fun z => (honest.attempt before z).2) (honest.copies before) sizes.oracles sizes.states bounds.guess where
  slots := (small.slots _).1
  link z one le := by obtain ⟨a, b⟩ := h.data _ _ one le; rw [h.drawn, a, b]; rfl
  reg z nz := ⟨(small.online before runs z nz).1.2.1, fun τ => ⟨((small.online before runs z nz).1.2.2 τ).2.2, ((small.online before runs z nz).1.2.2 τ).2.1⟩⟩
  new τ y b := (hides.leavesOnline before τ runs).new y b
  apart τ y y' ne := (hides.leavesOnline before τ runs).apart y y' ne

theorem filed_inputs {mode : T.Mode} (value : Value protocol Tape) (prover : (protocol mode).Prover) (told : Told Report) (d ω st) :
    (((draftFiled mode value prover told d ω st).now ++ (draftFiled mode value prover told d ω st).shut).map (·.1)).Perm ((draftRun mode value.kept prover d ω st).2.map (·.2.1)) := by
  have := (List.filter_append_perm (fun e : Entry Bd => decide (draftClass (protocol mode) value.kept prover ω e.1 = .now)) (draftRun mode value.kept prover d ω st).2).map (·.2.1)
  simpa only [draftFiled, logEntries, List.map_append, List.map_map, Function.comp_def, decide_not] using this

theorem meets_of {entries first : Entries} {log l asked : List BitString} (perm : (entries.map (·.1)).Perm log) (nd : log.Nodup)
    (nine : ∀ c, HashCore.Hide.Twin2.bits (tagged 9 c) ∉ log) {t mid : Table} (known : ∀ x, t x ≠ none ∨ tableOf first x ≠ none → x ∈ l) (grown : ∀ y, mid y ≠ none ↔ t y ≠ none ∨ y ∈ asked)
    (heads : ∀ y ∈ asked, ∃ c, y = HashCore.Hide.Twin2.bits (tagged 9 c)) (bad : ¬ Fits entries (layer mid (tableOf first))) : ∃ y ∈ log, y ∈ l := by
  by_contra no
  refine bad ⟨perm.nodup_iff.2 nd, fun e me => ?_⟩
  have mi := perm.subset (List.mem_map_of_mem (f := (·.1)) me)
  have nl : e.1 ∉ l := fun c => no ⟨_, mi, c⟩
  have a : mid e.1 = none := not_not.1 fun c => ((grown e.1).1 c).elim (fun c => nl (known _ (.inl c))) fun c => by
    obtain ⟨k, ek⟩ := heads _ c
    exact nine k (ek ▸ mi)
  have a' : tableOf first e.1 = none := not_not.1 fun c => nl (known _ (.inr c))
  simp only [layer, a, a', Option.or_none]

/-- **A draft's file rarely misfits.** l lists the inputs that the table or the start's hidden entries hold; the heads ask at use 9 alone; what may be programmed has a prescribed value. -/
theorem draft_misfit (hides : honest.Hides leak admits bounds) (form : honest.Form admits sizes) {string secrets coins randomness} {value : Value protocol Tape} {shelf : Shelf}
    (h : Shelved honest value shelf secrets string coins randomness) (S : T.Mode → Finset Bd) (v) (side : Side protocol Report) (b : Batch T.Mode) {members : List (ClientRequest × Bool)}
    (texts : side.texts b = members.map fun member => (member.1.prompt, member.1.output)) (runs : honest.Runs ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ admits)
    {programmed : BitString → Prop} (dark : ∀ x, programmed x → v x ≠ none) (t : Table) (first : Entries) (l : List BitString) (known : ∀ x, t x ≠ none ∨ tableOf first x ≠ none → x ∈ l)
    (heads : ∀ copy x, runL ((statementsOf value.kept copy).withValues v) t x ≠ 0 → ∀ y ∈ x.2.2, ∃ c, y = HashCore.Hide.Twin2.bits (tagged 9 c)) :
    eventProbability (fileO t (draftLaw honest S v side value b)) {o | ∃ r, o = some r ∧ ¬ (Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf first)) ∧ r.1.Dark programmed)} ≤
      draftApart sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess +
        l.length * draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess := by
  have F := firsts_of (before := ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩) hides form.toSmall runs h
  have sl := (form.slots b.mode).2
  rw [fileO_draws form h S v side b texts, event_map]
  refine (event_or _ (E' := {(z, σ, _, d, ω, x) | ∃ m < l.length,
      DraftOk S v b.mode value.kept (Twin.salted sizes.oracles σ (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ z)) d ω ∧
      (draftRun b.mode value.kept (Twin.salted sizes.oracles σ (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ z)) d ω x.1).2.length ≤ 2 * sizes.slots + sizes.batch ∧
      l.getD m [] ∈ (draftRun b.mode value.kept (Twin.salted sizes.oracles σ (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ z)) d ω x.1).2.map (·.2.1)})
    fun w hw nz => ?_).trans (add_le_add ((draft_apart (S := S) (v := v) (N := 2 * sizes.slots + sizes.batch) (fun z => side.told b (honest.slot z))
      (fun copy => runL ((statementsOf value.kept copy).withValues v) t) (·.1) F).trans ?_) ?_)
  · obtain ⟨z, σ, told, d, ω, x⟩ := w
    obtain ⟨r, e, bad⟩ := hw
    simp only at e
    split_ifs at e with ok
    obtain rfl := Option.some.inj e
    have sup := (show _ ∈ PMF.support _ from nz)
    simp only [batchDraws, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at sup
    obtain ⟨z', m, σ', m', _, -, _, -, _, -, x', mx, rfl, rfl, -, -, -, rfl⟩ := sup
    have few := seated_few form h S v side b texts runs (_, _) (by
      rw [seated_fresh form h side b texts]
      exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, m, (PMF.mem_support_map_iff _ _ _).2 ⟨_, m', rfl⟩⟩) d ω x'.1 ok.1
    have nine := draft_nine (S := S) (v := v) (fun z => side.told b (honest.slot z)) (fun copy => runL ((statementsOf value.kept copy).withValues v) t) (·.1) F
      (z := z') (σ := σ') (t := told) (d := d) (ω := ω) (x := x') nz ok.1 few
    have perm := filed_inputs value (Twin.salted sizes.oracles σ' (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ z')) told d ω x'.1
    have lit : (draftFiled b.mode value (Twin.salted sizes.oracles σ' (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ z')) told d ω x'.1).Dark programmed := fun e me pr => by
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 me
      exact dark _ pr ((ok.1.2.2.2.2.2 x'.1).2.2 y (List.mem_filter.1 my).1)
    by_cases nd : ((draftRun b.mode value.kept (Twin.salted sizes.oracles σ' (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ z')) d ω x'.1).2.map (·.2.1)).Nodup
    swap
    · exact .inl ⟨ok.1, few, nd⟩
    refine .inr ?_
    have ex : ∃ y ∈ (draftRun b.mode value.kept (Twin.salted sizes.oracles σ' (honest.prover ⟨secrets, string, ⟨b.mode, members⟩, coins, randomness⟩ z')) d ω x'.1).2.map (·.2.1), y ∈ l :=
      meets_of perm nd nine known (runL_ne _ _ _ mx) (heads _ _ mx) fun fits => bad ⟨fits, lit⟩
    obtain ⟨y, a, c⟩ := ex
    obtain ⟨k, lt, rfl⟩ := List.mem_iff_getElem.1 c
    exact ⟨k, lt, ok.1, few, by simpa [lt] using a⟩
  · unfold draftApart
    gcongr
  · refine event_cover _ _ _ (fun w hw _ => hw) fun m _ => (draft_new (S := S) (v := v) (N := 2 * sizes.slots + sizes.batch) (fun z => side.told b (honest.slot z))
      (fun copy => runL ((statementsOf value.kept copy).withValues v) t) (·.1) F (l.getD m [])).trans ?_
    unfold draftNew
    push_cast
    gcongr

end FlashProve.Compiler.Twin2
