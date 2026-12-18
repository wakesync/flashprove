-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/AgainHolds.lean: what a file shows again is known. If the start's entries hold a list of rows, and each draft shows again rows of that list only,
then in every state of world I the two tables hold the rows (Rows, an invariant of all steps), so a file's test «the entries shown again are known» never
fails: a draft is cut only by Fits and Dark (fileI_rows). With the instance for the maker of world I (rows = the start's log).
-/
import Hide.Twin2.CutDraft

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

/-- Every file of the law has the property. -/
def YieldsFile (law : FileLaw α) (Q : Filed α → Prop) : Prop :=
  ∀ program, law (some program) ≠ 0 → ∀ hidden t r, runI hidden program t (some r) ≠ 0 → Q r.1

/-- A file of world I without the test on the entries shown again. -/
def fileFits (programmed : BitString → Prop) (t : Table) (hidden : Entries) (law : FileLaw α) : PMF (Option (α × Table × Entries)) :=
  obind law fun program => obind (runI hidden program t) fun r => PMF.pure <|
    if Fits (r.1.now ++ r.1.shut) (layer r.2 (tableOf hidden)) ∧ r.1.Dark programmed then
      some (r.1.result, add r.2 (r.1.now ++ r.1.again), hidden ++ r.1.shut) else none

theorem obind_congr_mass {β : Type} {p : PMF (Option α)} {f g : α → PMF (Option β)} (h : ∀ a, p (some a) ≠ 0 → f a = g a) : obind p f = obind p g := by
  unfold obind
  refine VerifiableInference.bind_congr_support fun o ho => ?_
  cases o with
  | none => rfl
  | some a => exact h a ((PMF.mem_support_iff _ _).mp ho)

theorem Holds.grow {t u : Table} {entries : Entries} (h : Holds t entries) (le : t.Within u) : Holds u entries := fun e he => le _ _ (h e he)

/-- **If the tables hold the rows and the file shows rows again, only Fits and Dark cut it.** -/
theorem fileI_rows {programmed : BitString → Prop} {t : Table} {hidden rows : Entries} {law : FileLaw α} (held : Holds (layer t (tableOf hidden)) rows)
    (again : YieldsFile law fun file => ∀ e ∈ file.again, e ∈ rows) : fileI programmed t hidden law = fileFits programmed t hidden law := by
  refine obind_congr_mass fun program hp => obind_congr_mass fun r hr => congrArg PMF.pure ?_
  have holds : Holds (layer r.2 (tableOf hidden)) r.1.again := fun e he =>
    (held.grow (runI_grows hidden program t r hr)) e (again program hp hidden t r hr e he)
  exact if_congr ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, holds⟩, h.2⟩⟩ rfl rfl

variable {drafter : Drafter Mode Published Outcome Verdict Report verdictOf} {programmed : BitString → Prop} {M : MakerI Mode Published Outcome Report}

/-- The tables hold the rows of what is kept, and no hidden input is one that may be programmed. -/
def Rows (programmed : BitString → Prop) {Kept : Type} (rowsOf : Kept → Entries) (s : StateI Kept Outcome Report) : Prop :=
  Holds s.full (rowsOf s.kept) ∧ ∀ e ∈ s.hidden, ¬ programmed e.1

variable {rowsOf : M.Kept → Entries} {table : Table} {slotsOf : Mode → ℕ} {slots : ℕ}

theorem rows_started (start : YieldsFile M.start fun file => ∀ e ∈ rowsOf file.result.2.2, e ∈ file.now ++ file.shut)
    (x) (hx : (draftedI drafter programmed M table slotsOf slots).start.run (some x) ≠ 0) : Rows programmed rowsOf x.2.2 := by
  obtain ⟨made, hm, rfl⟩ := map_support hx
  refine ⟨?_, (fileI_grows hm fun e he => absurd he List.not_mem_nil).2⟩
  obtain ⟨program, hp, mass⟩ := obind_support hm
  obtain ⟨z, hz, mass⟩ := obind_support mass
  have e := pure_mass mass
  split at e
  · next goes =>
    obtain rfl := Option.some.inj e
    intro row mem
    show layer (add z.2 (z.1.now ++ z.1.again)) (tableOf ([] ++ z.1.shut)) row.1 = some row.2
    rw [add_goes _ _ _ goes.1]
    exact add_holds goes.1.1 row (start program hp [] table z hz row mem)
  · cases e

theorem rows_queried (s : StateI M.Kept Outcome Report) (hs : Rows programmed rowsOf s) (input x)
    (hx : ((draftedI drafter programmed M table slotsOf slots).query s input).run (some x) ≠ 0) : Rows programmed rowsOf x.2 := by
  obtain ⟨r, hr, rfl⟩ := map_support hx
  exact ⟨hs.1.grow (askI_grows hr), hs.2⟩

theorem rows_batched (programs : Programs programmed drafter) (s : StateI M.Kept Outcome Report) (hs : Rows programmed rowsOf s) (b x)
    (hx : ((draftedI drafter programmed M table slotsOf slots).batch s b).run (some x) ≠ 0) : Rows programmed rowsOf x.2 := by
  obtain ⟨made, hm, rfl⟩ := map_support hx
  have g := fileI_grows hm hs.2
  refine ⟨hs.1.grow (g.1.trans ?_), g.2⟩
  show Table.Within _ (layer (programAll made.2.1 _) (tableOf made.2.2))
  rw [← programAll_layer _ _ _ g.2 (programs.batch _ _ _ _ _)]
  exact within_programAll _ _

theorem rows_bitCheck (programs : Programs programmed drafter) {Kept : Type} {rowsOf : Kept → Entries} (s : StateI Kept Outcome Report) (hs : Rows programmed rowsOf s)
    (n : ℕ) (later : List Report) (y) (hy : y ∈ (bitCheckI drafter slots s n later).support) : Rows programmed rowsOf y.2 := by
  rcases hd : s.drafts[n]? with _ | ⟨draft, _ | files⟩
  · rw [bitCheckI_none drafter slots n later s hd] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact hs
  · rw [bitCheckI_new drafter slots n later s hd] at hy
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    refine ⟨hs.1.grow ?_, hs.2⟩
    show Table.Within _ (layer (programAll s.table _) (tableOf s.hidden))
    rw [← programAll_layer _ _ _ hs.2 (programs.bitCheck _ _ _ a ha)]
    exact within_programAll _ _
  · rw [bitCheckI_old drafter slots n later s hd] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact hs

theorem rows_parted (programs : Programs programmed drafter) (s : StateI M.Kept Outcome Report) (hs : Rows programmed rowsOf s) (n ask x)
    (hx : ((draftedI drafter programmed M table slotsOf slots).part s n ask).run (some x) ≠ 0) : Rows programmed rowsOf x.2 := by
  have hx : (match s.reports[n]? with | none => PMF.pure (some (none, s)) | some later => (bitCheckI drafter slots s n later).map some : PMF _) (some x) ≠ 0 := hx
  cases hr : s.reports[n]? with
  | none =>
    rw [hr] at hx
    obtain rfl := Option.some.inj (pure_mass hx)
    exact hs
  | some later =>
    rw [hr] at hx
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hx)
    obtain rfl := Option.some.inj e
    exact rows_bitCheck programs s hs n later _ hy

/-! ## The maker of world I -/

section honest
open HashCore.Hide.Twin2

variable {T : ServiceTypes} {Safeguard Secrets : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- A draft shows again entries of the value's log only. -/
theorem draftFrom_again (S : T.Mode → Finset Bd) (v : BitString → Option Digest) (side : Side protocol Report) (value : Value protocol Tape) (batch : Batch T.Mode)
    (seated : PMF (Seated protocol batch.mode)) : YieldsFile (draftFrom S v side value batch seated) fun file => ∀ e ∈ file.again, e ∈ logEntries value.log := by
  intro program hp hidden t r hr
  obtain ⟨one, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hp)
  obtain ⟨told, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨drawn, -, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨ω, -, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  split at e
  · obtain rfl := Option.some.inj e
    have hr : runI hidden (DeterministicOracleAlgorithm.bind _ fun statements => .done (draftFiled batch.mode value one.1 told drawn ω statements)) t (some r) ≠ 0 := hr
    rw [runI_map] at hr
    obtain ⟨z, -, rfl⟩ := map_support hr
    intro entry mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact List.mem_map_of_mem (List.mem_of_mem_filter hx)
  · cases e

end honest

end FlashProve.Compiler.Twin2
