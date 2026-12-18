-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Notion
import KL.PickedGame
import Proofs.Steps.SoundGames

/-! The games with a picker fall to the implementation's game after any first stage. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core
open Statements Proofs.Games KL.Picked
open VerifiableInference.RandomizedOracleAlgorithm

theorem log_support {α : Type} {h : Hash} {a : RandomizedAlgorithm α} : ∀ {x}, x ∈ (a.withTrace.run h).support → x.1 ∈ (a.run h).support := by
  induction a with
  | done => exact fun m => (PMF.mem_support_pure_iff ..).2 (congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 m))
  | query i k ih =>
    intro x m
    replace m : x ∈ (((k (h i)).withTrace >>= _).run h).support := m
    rw [RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨y, m, e⟩ := m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 e
    exact ih _ (x := y) m
  | sample b k ih => exact fun m => let ⟨d, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (PMF.mem_support_bind_iff ..).2 ⟨d, u, ih d m⟩

theorem bind_le_on {α β γ : Type} (p : PMF α) {f : α → PMF β} {g : α → PMF γ} {s t} (le : ∀ a ∈ p.support, (f a).toOuterMeasure s ≤ (g a).toOuterMeasure t) :
    (p.bind f).toOuterMeasure s ≤ (p.bind g).toOuterMeasure t := by
  simp only [PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases z : p a = 0; exacts [by simp [z], mul_le_mul' le_rfl (le a z)]

variable {R} {Parameters : Type} {A : Parameters → PreprocessingArgument R}

theorem fooled_of_game {X : Type} {Wins δ} (game : KL.Picked.Game 8 (X := X) Wins δ) {loud all} (index : ∀ pp, Asks (A pp).index.toSrc.asExperimentStep loud all)
    {ε : ℕ → ℝ≥0∞} (le : ∀ n, δ (n + loud) (n + all) ≤ ε n) (name : ∀ pp, (A pp).Commitment → Commitment) {E : ∀ pp, (A pp).Extractor} {Answer : Parameters → Type}
    {check : ∀ pp, (A pp).Keys → (C C' : (A pp).Commitment) → Answer pp → DeterministicAlgorithm Bool} {Wrong : ∀ pp, Option R.Model → Option R.Constraints → Answer pp → Prop}
    (sends : ∀ pp keys C C' (a : Answer pp), ∃ x : Option X, ∀ h Q, keys ∈ (A pp).index.evaluate h → DeterministicAlgorithm.evaluate h (check pp keys C C' a) = true →
      Wrong pp ((E pp).model C Q) ((E pp).constraints C' Q) a → ∃ y ∈ x, Wins h [name pp C, name pp C'] Q y) :
    PreprocessingArgument.RarelyFooled E ε check Wrong := by
  intro n₀ n₁ n₂ picker
  choose sent wins using sends
  let Out := Option (Σ pp, (A pp).Keys × (((A pp).Commitment × (A pp).Commitment) × Bounded n₂ (Answer pp)))
  let first : RandomizedAlgorithm Out := picker.1 >>= fun x => (A x.1).index.toRandomized >>= fun made =>
    made.elim (pure none) fun keys => (x.2 keys).1 >>= fun c => pure (some ⟨x.1, keys, c⟩)
  have run : (picker.run fun pp => (A pp).index) = first.withTrace := congrArg RandomizedAlgorithm.withTrace (bind_congr fun ⟨_, _⟩ => bind_congr fun | none | some _ => rfl)
  rw [run]
  let prover (c : Out) : RandomizedAlgorithm (Option X) := c.elim (pure none) fun c => sent c.1 c.2.1 c.2.2.1.1 c.2.2.1.2 <$> c.2.2.2.1
  have few {α n} {a : RandomizedAlgorithm α} (k : a.QueryBound n) : Asks a.toSrc n n := .of ((RandomizedAlgorithm.queryBound_toSrc ..).2 k)
  have bind {α β l n l' n'} {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} (u : Asks a.toSrc l n) (v : ∀ x, Asks (f x).toSrc l' n') : Asks (a >>= f).toSrc (l + l') (n + n') := by
    rw [RandomizedAlgorithm.toSrc_bind]; exact u.bind v
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) ((game (n₀ + (loud + (n₁ + 0)) + 0) (n₀ + (all + (n₁ + 0)) + 0) n₂ Out Unit _ ((·, ()) <$> first).toSrc.toCommitAndProve
    (fun c => (prover c.1).toSrc.toCommitAndProve) ?_ (fun c => (queryBound_toCommitAndProve ..).2 ((RandomizedAlgorithm.queryBound_toSrc ..).2 ?_))
    (fun c => c.1.elim [] fun c => [name _ c.2.2.1.1, name _ c.2.2.1.2]) (fun _ a => a) fun c => ?_).trans (le_of_eq_of_le (congrArg₂ δ (by omega) (by omega)) (le _)))
  · rw [KL.Keyed.Proof.Sound.stages, run_toCommitAndProve_withTrace, RandomizedAlgorithm.run_withTrace_toSrc, Steps.logged_map, PMF.bind_map, RandomizedAlgorithm.run_bind]
    refine bind_le_on (first.withTrace.run h) fun ⟨c, Q⟩ m => ?_
    replace m : c ∈ (first.run h).support := log_support m
    obtain _ | ⟨pp, keys, ⟨C, C'⟩, next⟩ := c
    · simp
    have made : keys ∈ (A pp).index.evaluate h := by
      simp only [first, RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff, DeterministicAlgorithm.run_toRandomized, PMF.mem_support_pure_iff, exists_eq_left] at m
      obtain ⟨⟨pp', next⟩, -, m⟩ := m
      dsimp only at m
      cases e : (A pp').index.evaluate h <;> rw [e] at m
      · cases (PMF.mem_support_pure_iff ..).1 m
      simp only [Option.elim_some, RandomizedAlgorithm.run_bind, PMF.mem_support_bind_iff, RandomizedAlgorithm.run_pure, PMF.mem_support_pure_iff] at m
      obtain ⟨_, -, ⟨⟩⟩ := m; exact e
    simp only [prover, Function.comp, Option.elim_some, run_toCommitAndProve, RandomizedAlgorithm.run_toSrc, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_map, PMF.bind_map,
      DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure]
    refine outer_bind_le _ fun a => ?_
    simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
    split
    · next k => rw [if_pos (by exact wins pp keys C C' a h Q made k.1 k.2)]
    · exact bot_le
  · rw [ofCommitAndProve_toCommitAndProve]
    refine bind (bind (few picker.2) fun ⟨pp, next⟩ => bind (DeterministicAlgorithm.toSrc_toRandomized _ ▸ index pp) ?_) fun _ => .done _
    rintro (_ | keys)
    exacts [(Asks.done _).mono (Nat.zero_le _) (Nat.zero_le _), bind (few (next keys).2) fun _ => .done _]
  · obtain ⟨_ | c, _⟩ := c
    exacts [by cases n₂ <;> trivial, (queryBound_map ..).2 c.2.2.2.2]
  · obtain ⟨_ | c, _⟩ := c <;> simp

end Proofs.Core
