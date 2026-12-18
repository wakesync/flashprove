-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Face.Final.Basics
import Proofs.Base.Algorithms
import Proofs.Earlier.Argument
import Proofs.Games.OneProof

/-! Every game in which a committer and then an adversary move once has the normal form `Rare`,
on the page and in the implementation. -/

noncomputable section
open scoped ENNReal
open Statements
namespace Proofs.Games
variable {α β γ C Out Out' : Type} {ε ε' : ℕ → ℝ≥0∞}

/-- The chance, over the hash function too, that a random proposition is true. -/
def chance (p : Hash → PMF Prop) : ℝ≥0∞ :=
  ∫⁻ h, (p h).toOuterMeasure {q | q} ∂VerifiableInference.uniformRandomOracle

theorem prob_eq (a : RandomizedAlgorithm α) (s) : Prob a s = chance fun h => (a.run h).map (· ∈ s) := by
  simp only [chance, PMF.toOuterMeasure_map_apply]; rfl

theorem src_prob_eq (a : VerifiableInference.RandomizedOracleAlgorithm α) (s) : VerifiableInference.Prob a s = chance fun h => (a.run h).map (· ∈ s) := by
  simp only [chance, PMF.toOuterMeasure_map_apply]; rfl

theorem outer_bind_le (p : PMF α) {f : α → PMF β} {g : α → PMF γ} {s t}
    (le : ∀ a, (f a).toOuterMeasure s ≤ (g a).toOuterMeasure t) : (p.bind f).toOuterMeasure s ≤ (p.bind g).toOuterMeasure t := by
  simp only [PMF.toOuterMeasure_bind_apply]; gcongr with a; exact le a

theorem queryBound_map (f : α → β) (a : RandomizedAlgorithm α) (n) : (f <$> a).QueryBound n ↔ a.QueryBound n := by
  induction a generalizing n with
  | done x => exact iff_of_true (show (RandomizedAlgorithm.done (f x)).QueryBound n by simp only [RandomizedAlgorithm.QueryBound]) (by simp only [RandomizedAlgorithm.QueryBound])
  | query i k ih =>
    show (RandomizedAlgorithm.query i fun x => f <$> k x).QueryBound n ↔ _
    cases n <;> simp only [RandomizedAlgorithm.QueryBound, ih]
  | sample b k ih =>
    show (RandomizedAlgorithm.sample b fun x => f <$> k x).QueryBound n ↔ _
    simp only [RandomizedAlgorithm.QueryBound, ih]

theorem toSrc_surjective : Function.Surjective (RandomizedAlgorithm.toSrc (α := α)) :=
  fun a => ⟨.ofSrc a, RandomizedAlgorithm.toSrc_ofSrc a⟩

/-- A committer outputs a `C`, and its queries are logged. Then an adversary outputs an `Out`. This is rarely `bad`. -/
def Rare (bad : Hash → C → Trace → Out → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' : ℕ) (State : Type) (committer : RandomizedAlgorithm (C × State)), committer.QueryBound n →
    ∀ adversary : State → RandomizedAlgorithm Out, (∀ s, (adversary s).QueryBound n') →
    chance (fun h => (committer.withTrace.run h).bind fun x =>
      ((adversary x.1.2).run h).bind fun o => PMF.pure (bad h x.1.1 x.2 o)) ≤ ε (n + n')

theorem Rare.mono {bad : Hash → C → Trace → Out → Prop} {bad' : Hash → C → Trace → Out' → Prop}
    (rare : Rare bad' ε) (f : Out → Out') (le : ∀ h c log o, bad h c log o → bad' h c log (f o)) : Rare bad ε := by
  intro n n' State committer bc adversary ba
  refine le_trans ?_ (rare n n' State committer bc (fun s => f <$> adversary s) fun s => (queryBound_map ..).2 (ba s))
  refine MeasureTheory.lintegral_mono fun h => outer_bind_le _ fun x => ?_
  rw [RandomizedAlgorithm.run_map, PMF.bind_map]
  refine outer_bind_le _ fun o => ?_
  classical
  simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
  split
  · next c => rw [if_pos (show _ ∈ {q | q} from le _ _ _ _ c)]
  · exact bot_le

theorem Rare.weaken {bad : Hash → C → Trace → Out → Prop} (rare : Rare bad ε) (le : ∀ n, ε n ≤ ε' n) : Rare bad ε' :=
  fun n n' S c bc a ba => (rare n n' S c bc a ba).trans (le _)

/-- Puts a game of the page in normal form. `by game_simp` proves `same`. -/
theorem page_form {bad : Hash → C → Trace → Out → Prop}
    {p : (State : Type) → RandomizedAlgorithm (C × State) → (State → RandomizedAlgorithm Out) → ℝ≥0∞}
    (same : ∀ State committer adversary, p State committer adversary = chance fun h => (committer.withTrace.run h).bind fun x =>
      ((adversary x.1.2).run h).bind fun o => PMF.pure (bad h x.1.1 x.2 o)) :
    (∀ (n n' : ℕ) (State : Type) (committer : RandomizedAlgorithm (C × State)), committer.QueryBound n →
      ∀ adversary : State → RandomizedAlgorithm Out, (∀ s, (adversary s).QueryBound n') →
      p State committer adversary ≤ ε (n + n')) ↔ Rare bad ε := by
  simp only [same, Rare]

/-- The same, with both algorithms before both bounds. -/
theorem page_form' {bad : Hash → C → Trace → Out → Prop}
    {p : (State : Type) → RandomizedAlgorithm (C × State) → (State → RandomizedAlgorithm Out) → ℝ≥0∞}
    (same : ∀ State committer adversary, p State committer adversary = chance fun h => (committer.withTrace.run h).bind fun x =>
      ((adversary x.1.2).run h).bind fun o => PMF.pure (bad h x.1.1 x.2 o)) :
    (∀ (n n' : ℕ) (State : Type) (committer : RandomizedAlgorithm (C × State)) (adversary : State → RandomizedAlgorithm Out),
      committer.QueryBound n → (∀ s, (adversary s).QueryBound n') →
      p State committer adversary ≤ ε (n + n')) ↔ Rare bad ε :=
  Iff.trans ⟨fun r n n' S c bc a => r n n' S c a bc, fun r n n' S c a bc => r n n' S c bc a⟩ (page_form same)

/-- Puts a game of the implementation in normal form. -/
theorem src_form {bad : Hash → C → Trace → Out → Prop}
    {p : (State : Type) → VerifiableInference.RandomizedOracleAlgorithm (C × State) → (State → VerifiableInference.RandomizedOracleAlgorithm Out) → ℝ≥0∞}
    (same : ∀ State (committer : RandomizedAlgorithm (C × State)) (adversary : State → RandomizedAlgorithm Out),
      p State committer.toSrc (fun s => (adversary s).toSrc) = chance fun h => (committer.withTrace.run h).bind fun x =>
      ((adversary x.1.2).run h).bind fun o => PMF.pure (bad h x.1.1 x.2 o)) :
    (∀ (n n' : ℕ) (State : Type) (committer : VerifiableInference.RandomizedOracleAlgorithm (C × State)), committer.QueryBound n →
      ∀ adversary : State → VerifiableInference.RandomizedOracleAlgorithm Out, (∀ s, (adversary s).QueryBound n') →
      p State committer adversary ≤ ε (n + n')) ↔ Rare bad ε := by
  refine forall₃_congr fun n n' S => toSrc_surjective.forall.trans (forall_congr' fun c => imp_congr (by simp) ?_)
  refine (toSrc_surjective.comp_left).forall.trans (forall_congr' fun a => imp_congr (by simp) ?_)
  rw [← same]; rfl

/-- Shows that a game's probability is that of its normal form. -/
macro "game_simp" : tactic => `(tactic| (
  intros
  simp only [prob_eq, src_prob_eq, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, Src.run_bind, Src.run_pure, Src.run_step,
    DeterministicAlgorithm.run_toRandomized, RandomizedAlgorithm.run_toSrc, RandomizedAlgorithm.run_withTrace_toSrc,
    PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  try rfl))

theorem soundWith_iff_rare {P : HolographicProtocol} {E} : SoundWith P E ε ↔
    Rare (fun h c log (o : List Token × List Token × P.Proof) => (P.verify c o.1 o.2.1 o.2.2).evaluate h = true ∧
      ¬ ∃ w, E c log = some w ∧ P.ValidOutput w o.1 o.2.1) ε := page_form' (by game_simp)

theorem bindsWith_iff_rare {S R : Type} {commit : S → R → DeterministicAlgorithm Commitment} {E} : BindsWith commit E ε ↔
    Rare (fun h c log (o : S × R) => (commit o.1 o.2).evaluate h = c ∧ E c log ≠ some o.1) ε := page_form' (by game_simp)

/-- The first half of `SoundAndBinding`, for a given extractor. -/
def SoundBy (system : ArgumentSystem) (E : Commitment → Trace → Option system.Weights) (ε : ℕ → ℝ≥0∞) : Prop :=
  Rare (fun h c log (o : List Token × List Token × system.Proof) => (system.verify c o.1 o.2.1 o.2.2).evaluate h = true ∧
    ¬ ∃ w, E c log = some w ∧ system.IsModelOutput w o.1 o.2.1) ε

theorem sound_iff {system} : Sound system ε ↔ ∃ E, SoundBy system E ε := exists_congr fun _ => page_form (by game_simp)

theorem soundAndBinding_iff {system} : SoundAndBinding system ε ↔ ∃ E, SoundBy system E ε ∧ BindsWith system.commit E ε := by
  refine exists_congr fun E => ?_
  simp only [forall_and]
  exact and_congr (page_form (by game_simp)) ((page_form (by game_simp)).trans bindsWith_iff_rare.symm)

theorem sound_of_soundAndBinding {system} (s : SoundAndBinding system ε) : Sound system ε :=
  sound_iff.2 ((soundAndBinding_iff.1 s).imp fun _ => And.left)

theorem src_soundForWith_iff_rare {S : VerifiableInference.ArgumentSystem} {E claim} : VerifiableInference.SoundForWith S E claim ε ↔
    Rare (fun h c log (o : List Token × List Token × S.Proof) => (S.verify c o.1 o.2.1 o.2.2).evaluate h = true ∧
      ¬ ∃ w, E c log = some w ∧ claim w o.1 o.2.1) ε := src_form (by game_simp)

theorem src_bindsWith_iff_rare {S : VerifiableInference.ArgumentSystem} {E} : VerifiableInference.BindsWith S E ε ↔
    Rare (fun h c log (o : S.Weights × S.CommitmentRandomness) => (S.commit o.1 o.2).evaluate h = c ∧ E c log ≠ some o.1) ε :=
  src_form (by game_simp)

theorem src_binds_iff_rare {S R : Type} (some_ : Nonempty R) {commit : S → R → VerifiableInference.DeterministicOracleAlgorithm Commitment} {E} :
    VerifiableInference.Binds commit E ε ↔ Rare (fun h c log (o : S × R) => (commit o.1 o.2).evaluate h = c ∧ E c log ≠ some o.1) ε :=
  ⟨fun b => src_bindsWith_iff_rare.1 (b (.done some_.some)), fun r _ => src_bindsWith_iff_rare.2 r⟩

end Proofs.Games
