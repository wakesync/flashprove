-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LostI.lean: how often world I aborts, from the four kinds (Hide/Twin2/LooseI). Over letters: a maker whose files are counted (Hide/Twin2/Counts), bounds on the marked world's start
and batches, and on the two kinds of questions at the start's hidden inputs. About definitions, not programs.
-/
import Hide.Twin2.GuessI
import Hide.Twin2.Counts
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
  {drafter : Drafter Mode Published Outcome Verdict Report verdictOf} {programmed : BitString → Prop} {maker : MakerI Mode Published Outcome Report} {table : Table}
  {slotsOf : Mode → ℕ} {slots : ℕ} {rowsOf : maker.Kept → Entries} {good : maker.Kept → Prop} {ok : Batch Mode → Prop} {start pre entries most n₀ : ℕ} {δ₀ δ ε : ℝ≥0∞}

/-- A start that fits gives each input of its rows one answer. -/
theorem rows_functional (rows : RowsOf drafter programmed maker rowsOf) {x} (hx : (markedI drafter programmed maker table slotsOf slots).start (some x) ≠ 0) :
    Functional (rowsOf x.1.2.2.2.1) := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ ((markedI drafter programmed maker table slotsOf slots).start).support from hx)
  cases o with
  | none => cases e
  | some r =>
    simp only [Option.bind_some] at e
    split at e
    · cases e
    · next fit =>
      obtain rfl := Option.some.inj e
      obtain ⟨program, a, b⟩ := fileB_some ho
      have sub := rows.start.runL a b
      have once : ((r.1.now ++ r.1.shut).map (·.1)).Nodup := (not_not.1 fit).1.1
      exact fun y hy y' hy' same => congrArg (·.2) (List.inj_on_of_nodup_map once (sub y hy) (sub y' hy') same)

/-- The marked world's bounds, from the counts, its aborts at states that know t inputs, and the guesses. -/
theorem counted_of (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most) (few : Sparse n₀ table)
    (first : (markedI drafter programmed maker table slotsOf slots).start none ≤ δ₀)
    (abort : ∀ t s b, Knows maker rowsOf good most t s → Functional (rowsOf s.2.1) → ok b → (markedI drafter programmed maker table slotsOf slots).batch s b none ≤ δ + t * ε)
    (guess : ∀ (s : (markedI drafter programmed maker table slotsOf slots).State) b, good s.2.1 → ok b → ∀ guess : Shown _ × (markedI drafter programmed maker table slotsOf slots).State → BitString,
      (∑' x, if guess x.1 ∈ x.2.2 then (markedI drafter programmed maker table slotsOf slots).batch s b (some x) else 0) ≤ ε) :
    (markedI drafter programmed maker table slotsOf slots).Counted (fun _ t s => Knows maker rowsOf good most t s ∧ Functional (rowsOf s.2.1)) ok (pre + entries) (pre + entries + 4 * most) (n₀ + start) δ₀ ε δ where
  start := first
  dark x hx := by
    obtain ⟨o, -, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ ((markedI drafter programmed maker table slotsOf slots).start).support from hx)
    cases o with
    | none => cases e
    | some r =>
      simp only [Option.bind_some] at e
      split at e
      · cases e
      · rw [← Option.some.inj e]
  started _ x hx := ⟨knows_start rows sizes few hx, rows_functional rows hx⟩
  queried _ _ _ _ y h step := ⟨knows_query h.1 step, by
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show y ∈ ((markedI drafter programmed maker table slotsOf slots).query _ _).support from step)
    exact h.2⟩
  parted _ _ _ _ _ y h step := ⟨knows_part sizes h.1 step, by
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show y ∈ ((markedI drafter programmed maker table slotsOf slots).part _ _ _).support from step)
    cases o <;> exact h.2⟩
  batch _ t s b h okb := ⟨abort t s b h.1 h.2 okb, guess s b h.1.1 okb, fun _ step => (knows_batch rows sizes h.1 okb step).2⟩
  batched _ _ s b h okb x step := ⟨(knows_batch rows sizes h.1 okb step).1, by
    obtain ⟨o, -, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ ((markedI drafter programmed maker table slotsOf slots).batch s b).support from step)
    cases o with
    | none => cases e
    | some r =>
      simp only [Option.bind_some] at e
      split at e
      · cases e
      · rw [← Option.some.inj e]; exact h.2⟩
  le := Nat.le_add_right _ _

/-- **World I's abort from the kinds**: the marked world's, and what the two tests on the start's hidden inputs cost beside the loose world. -/
theorem lost_kinds (rows : RowsOf drafter programmed maker rowsOf) (cls : maker.Kept → BitString → Prop)
    {scheduler : ServiceView (proofsOnly Mode Published Report) → Option (Batch Mode)} {adversary : Commitment → Published → Adversary (proofsOnly Mode Published Report)} {n : ℕ}
    {later e₁ e₂ : ℝ≥0∞} (h₀ : ((World.tested _ (laterTest drafter programmed maker table slotsOf slots)).experiment scheduler adversary n).run none ≤ later)
    (h₁ : ((World.tested _ (firstTest drafter programmed maker table slotsOf slots cls)).experiment scheduler adversary n).run none ≤
      ((looseI drafter programmed maker table slotsOf slots).experiment scheduler adversary n).run none + e₁)
    (h₂ : ((World.tested _ (firstTest drafter programmed maker table slotsOf slots fun k x => ¬ cls k x)).experiment scheduler adversary n).run none ≤
      ((looseI drafter programmed maker table slotsOf slots).experiment scheduler adversary n).run none + e₂) :
    ((draftedI drafter programmed maker table slotsOf slots).experiment scheduler adversary n).run none ≤ later + e₁ + e₂ := by
  have fin : 2 * ((looseI drafter programmed maker table slotsOf slots).experiment scheduler adversary n).run none ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (PMF.apply_ne_top _ _)
  refine (ENNReal.add_le_add_iff_right fin).1 ((lost_split drafter programmed maker table slotsOf slots cls adversary n rows).trans ((add_le_add h₀ (add_le_add h₁ h₂)).trans_eq ?_))
  ring

end FlashProve.Compiler.Twin2
