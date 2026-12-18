-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.PickedDescriptions
import Proofs.Picked.Files
import Proofs.Picked.Game

open scoped Proofs.Conditions

/-! The games for picked files follow from the implementation's, with the same errors. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical ENNReal
namespace Proofs.Picked
open Statements

theorem evaluate_filterM {α : Type} (h : Hash) (f : α → DeterministicAlgorithm Bool) (l : List α) :
    (l.filterM f).evaluate h = l.filter fun x => (f x).evaluate h := by
  have k (found) : (List.filterAuxM f l found).evaluate h = (l.filter fun x => (f x).evaluate h).reverse ++ found := by
    induction l generalizing found with
    | nil => rfl
    | cons x l ih => cases e : (f x).evaluate h <;> simp [List.filterAuxM, e, ih]
  simp [List.filterM, k]

theorem evaluate_checkEach (h : Hash) (check l) : (VerifiableInference.checkEach check l).evaluate h = l.map fun p => (p, (check p).evaluate h) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [VerifiableInference.checkEach, Src.evaluate_bind, ih]; rfl

/-- Binding for any files follows from the implementation's form of it, if whatever passes the page's test has a counterpart. -/
theorem binds_of {Files Files' : Type} {Secret Randomness : Files → Type} {Secret' Randomness' : Files' → Type} {test tie}
    {commit : ∀ F, Secret F → Randomness F → DeterministicAlgorithm Commitment} {extractor : ∀ F, Commitment → Trace → Option (Secret F)}
    {commit' : ∀ F, Secret' F → Randomness' F → _} {extractor' ε} (source : KL.Final.BindsAtTied tie commit' extractor' ε)
    (same : ∀ F s r, (∃ h, DeterministicAlgorithm.evaluate h (test F) = true) → ∃ F' s' r',
      (∀ h, (test F).evaluate h = true → (tie F').evaluate h = true ∧ (commit F s r).evaluate h = (commit' F' s' r').evaluate h) ∧
      ∀ C Q, extractor' F' C Q = some s' → extractor F C Q = some s) : BindsForAnyVerifierDescription test commit extractor ε := by
  intro n n' State committer opener few few'
  by_cases some : Nonempty (Σ F, Secret' F × Randomness' F); swap
  · refine le_trans (le_of_eq (MeasureTheory.lintegral_eq_zero_of_ae_eq_zero (.of_forall fun h => ?_))) zero_le
    simp only [Pi.zero_apply, RandomizedAlgorithm.run_bind, PMF.toOuterMeasure_bind_apply, ENNReal.tsum_eq_zero, mul_eq_zero]
    refine fun _ => .inr fun ⟨F, s, r⟩ => .inr fun passed => ?_
    cases passed
    · simp
    · have : (test F).evaluate h ≠ true := fun yes => let ⟨F', s', r', _⟩ := same F s r ⟨h, yes⟩; some ⟨⟨F', s', r'⟩⟩
      simp [this]
  have (x : Σ F, Secret F × Randomness F) : ∃ y : Σ F, Secret' F × Randomness' F, ∀ h, (test x.1).evaluate h = true →
      ((tie y.1).evaluate h = true ∧ (commit x.1 x.2.1 x.2.2).evaluate h = (commit' y.1 y.2.1 y.2.2).evaluate h) ∧
      ∀ C Q, extractor' y.1 C Q = .some y.2.1 → extractor x.1 C Q = .some x.2.1 := by
    by_cases passes : ∃ h, (test x.1).evaluate h = true
    · obtain ⟨F', s', r', a, b⟩ := same x.1 x.2.1 x.2.2 passes
      exact ⟨⟨F', s', r'⟩, fun h yes => ⟨a h yes, b⟩⟩
    · exact ⟨some.some, fun h yes => absurd ⟨h, yes⟩ passes⟩
  choose f k using this
  have bound {α β : Type} (f : α → β) (a : RandomizedAlgorithm α) (n) (b : a.QueryBound n) : (f <$> a).QueryBound n := by
    induction a generalizing n with
    | done => exact True.intro
    | query i next ih => cases n; exacts [b, fun x => ih x _ (b x)]
    | sample m next ih => exact fun x => ih x _ (b x)
  refine le_trans (prob_le_src fun h => ?_) (source n n' State committer.toSrc ((RandomizedAlgorithm.queryBound_toSrc ..).2 few)
    (fun s => (f <$> opener s).toSrc) fun s => (RandomizedAlgorithm.queryBound_toSrc ..).2 (bound _ _ _ (few' s)))
  rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_withTrace_toSrc]
  refine bind_le _ fun ⟨⟨C, state⟩, Q⟩ => ?_
  dsimp only
  rw [RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_toSrc, RandomizedAlgorithm.run_map, PMF.bind_map]
  refine bind_le _ fun x => ?_
  simp only [Function.comp, RandomizedAlgorithm.run_bind, Src.run_bind, RandomizedAlgorithm.run_pure, Src.run_pure, Src.run_step,
    DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i won
  obtain ⟨⟨a, b⟩, c⟩ := k x h won.1
  exact (if_pos ⟨a, b ▸ won.2.1, mt (c C Q) won.2.2⟩).ge

theorem weights_bind : BindsForAnyVerifierDescription PickedVerifierDescription.validateDigests (·.iop.commit) extractors.weights Picked.fixedBindingError :=
  binds_of later_bind.1 fun F w r _ =>
    let ⟨r', e⟩ := commit_eq F w r
    ⟨picked F, looseOf F w, r', fun h yes => ⟨(validateDigests_eq F h).symm.trans yes, e h⟩, fun _ _ m => (mem_weights F).2 (Option.map_eq_some_iff.2 ⟨_, m, rfl⟩)⟩

theorem safeguard_bind : BindsForAnyVerifierDescription PickedVerifierDescription.validateDigests (·.iop.commitSafeguard) extractors.safeguard Picked.fixedBindingError :=
  binds_of later_bind.2 fun F g r _ =>
    let ⟨r', e⟩ := commitSafeguard_eq F g r
    ⟨picked F, safeguardEquiv F g, r', fun h yes => ⟨(validateDigests_eq F h).symm.trans yes, e h⟩, fun _ _ m => (mem_safeguard F).2 m⟩

theorem error_eq : errorForAnyProtocol = KL.Final.Keyed.errorForAnyFiles := by
  funext n k
  simp only [errorForAnyProtocol, KL.Final.Keyed.errorForAnyFiles, KL.setupError, FlashProve.Compiler.collisionError, Nat.mul_comm k, div_eq_mul_inv]
  ring

theorem bindingError_eq : bindingErrorForAnyProtocol = Picked.fixedBindingError := by
  funext n
  simp only [bindingErrorForAnyProtocol, Picked.fixedBindingError, FlashProve.Compiler.collisionError, div_eq_mul_inv]
  ring

end Proofs.Picked
