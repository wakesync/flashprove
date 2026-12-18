-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Corruptions
import Proofs.Standard.Oracle
import Proofs.Wrapper.Congruence

/-! Zero knowledge under late corruptions gives zero knowledge, with the same simulator and error. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Late
open Statements
variable {I : Interface} {A B : Type}

def upView (v : ServiceView I) : ServiceView I.withCorruptions :=
  { v with batches := v.batches.map fun s => (.inl s.1, some s.2.1, s.2.2) }

def downShown : Shown I.withCorruptions → Option (Shown I)
  | (.inl m, some f, p) => some (m, f, p)
  | _ => none

def downView (v : ServiceView I.withCorruptions) : ServiceView I := { v with batches := v.batches.filterMap downShown }

@[simp] theorem down_up (v : ServiceView I) : downView (upView v) = v := by
  simp [downView, upView, List.filterMap_map, Function.comp_def, downShown]

def upAdversary : Adversary I → Adversary I.withCorruptions
  | .stop => .stop
  | .query x k => .query x fun d => upAdversary (k d)
  | .sample x k => .sample x fun d => upAdversary (k d)
  | .ask x a k => .ask x a fun d => upAdversary (k d)
  | .nextBatch k => .nextBatch fun s => (downShown s).elim .stop fun d => upAdversary (k d)

theorem up_bounded (D : Adversary I) : ∀ {q p s}, D.Bounded q p s → (upAdversary D).Bounded q p s := by
  induction D with
  | stop => intros; trivial
  | query x k ih => exact fun b => ⟨b.1, fun d => ih d (b.2 d)⟩
  | sample x k ih => exact fun b d => ih d (b d)
  | ask i a k ih => exact fun b => ⟨b.1, b.2.1, fun d => ih d (b.2.2 d)⟩
  | nextBatch k ih => intro q p s b d; dsimp only; cases downShown d; exacts [trivial, ih _ (b _)]

def upScheduler (sched : ServiceView I → Option (Batch I.Mode)) (k : ℕ) (v : ServiceView I.withCorruptions) : Option (Batch I.withCorruptions.Mode) :=
  if v.batches.length < k then (sched (downView v)).map fun b => ⟨.inl b.mode, b.members⟩ else none

theorem up_experiment {m : Type → Type} [Monad m] [LawfulMonad m] (V : World m I) (corrupt)
    (modes : ∀ s b, V.batch s b = (fun x => ((b.mode, x.1.2), x.2)) <$> V.batch s b) (sched) (adv : Commitment → I.Published → Adversary I) (k) {q p} (bounded : ∀ c x, (adv c x).Bounded q p 0) :
    (V.withCorruptions corrupt).experiment (upScheduler sched k) (fun c p => upAdversary (adv c p)) k = upView <$> V.experiment sched adv k := by
  have steps (D : Adversary I) : ∀ n u v s (past : List (Batch I.Mode)) q p, u = upView v → D.Bounded q p past.length → v.batches.length + n = k →
      (V.withCorruptions corrupt).steps (upScheduler sched k) (upAdversary D) n u (s, past) = upView <$> V.steps sched D n v s := by
    induction D with
    | stop => rintro n _ v s past q p rfl - -; exact (map_pure ..).symm
    | query x next ih =>
      rintro n _ v s past q p rfl b e
      refine (bind_assoc ..).trans (Eq.symm ((map_bind ..).trans (bind_congr fun y => Eq.symm ((pure_bind ..).trans ?_))))
      exact ih _ _ _ _ _ _ _ _ (by rfl) (b.2 _) (by exact e)
    | sample x next ih =>
      rintro n _ v s past q p rfl b e
      refine Eq.symm ((map_bind ..).trans (bind_congr fun y => Eq.symm ?_))
      exact ih _ _ _ _ _ _ _ _ (by rfl) (b _) (by exact e)
    | ask x what next ih =>
      rintro n _ v s past q p rfl b e
      refine (congrArg (· >>= _) (if_pos b.2.1)).trans ?_
      refine (bind_assoc ..).trans (Eq.symm ((map_bind ..).trans (bind_congr fun y => Eq.symm ((pure_bind ..).trans ?_))))
      exact ih _ _ _ _ _ _ _ _ (by rfl) (b.2.2 _) (by exact e)
    | nextBatch next ih =>
      rintro (_ | n) _ v s past q p rfl b e
      · exact (map_pure ..).symm
      rw [upAdversary, World.steps, World.steps, upScheduler, if_pos (by simp only [upView, List.length_map]; omega), down_up]
      obtain _ | x := sched v
      · exact (map_pure ..).symm
      dsimp only; rw [modes, bind_map_left, map_bind]
      refine (bind_assoc ..).trans (bind_congr fun y => (pure_bind ..).trans ?_)
      exact ih (x.mode, y.1.2) _ _ _ _ _ q p (by simp [upView]) (by rw [List.length_append]; exact b _) (by simp; omega)
  exact (bind_assoc ..).trans (Eq.trans (bind_congr fun y => (pure_bind ..).trans (steps _ _ _ _ _ [] _ _ rfl (bounded _ _) (zero_add _))) (map_bind ..).symm)

theorem keeping_experiment (Z : Service I) (sched adv k) : Z.keeping.world.experiment sched adv k = Z.world.experiment sched adv k := by
  have steps (D : Adversary I) : ∀ n v (s : Z.State) l, Z.keeping.world.steps sched D n v (s, l) = Z.world.steps sched D n v s := by
    induction D with
    | stop => intros; rfl
    | query x next ih => exact fun n v s l => congrArg (RandomizedAlgorithm.query x) (funext fun d => ih d ..)
    | sample x next ih => exact fun n v s l => congrArg (RandomizedAlgorithm.sample x) (funext fun d => ih d ..)
    | ask x what next ih => exact fun n v s l => (bind_assoc ..).trans (bind_congr fun _ => ih ..)
    | nextBatch next ih =>
      rintro (_ | n) v s l
      · rfl
      rw [World.steps, World.steps]
      cases sched v; · rfl
      exact ((bind_assoc ..).trans (bind_assoc ..)).trans (Eq.symm ((bind_assoc ..).trans (bind_congr fun _ => (ih ..).symm)))
  exact (bind_assoc ..).trans (bind_congr fun _ => steps ..)

theorem _root_.Statements.LateZeroKnowledgeBy.atOnce {S : LateSimulator I A B} {Z leak limits ε} (late : LateZeroKnowledgeBy S Z leak limits ε) :
    ZeroKnowledgeBy S.toServiceSimulator Z leak limits ε := fun run => by
  have from' {v b} (m : b ∈ upScheduler run.scheduler run.batchCount v) :
      v.batches.length < run.batchCount ∧ ∃ x ∈ run.scheduler (downView v), ⟨.inl x.mode, x.members⟩ = b := by simpa [upScheduler] using m
  obtain ⟨near, consistent⟩ := late run.batchCount run.few run.batchCount ⟨upScheduler run.scheduler run.batchCount, fun c p => upAdversary (run.adversary c p), run.batchCount,
    fun v b m => by obtain ⟨-, x, u, rfl⟩ := from' m; rintro _ ⟨⟩; exact run.fits _ x u, fun c p => up_bounded _ (run.bounded c p), le_rfl⟩
    fun v b m _ => List.countP_le_length.trans_lt (from' m).1
  dsimp only at near consistent ⊢
  rw [up_experiment (S.world leak _) _ (by intros; simp [ServiceSimulator.world]) _ _ _ run.bounded] at near consistent
  rw [up_experiment Z.keeping.world _ (by intros; simp [Service.world]) _ _ _ run.bounded, keeping_experiment] at near
  constructor
  · refine le_trans (iSup_le fun E => le_iSup_of_le (downView ⁻¹' E) (le_of_eq ?_)) near
    simp only [Prob, eventProbability, RandomizedAlgorithm.run_map, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply, Set.preimage_preimage, down_up, Set.preimage_id']
  · rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    exact fun v m bad => bad (consistent (upView v) ((PMF.mem_support_map_iff ..).2 ⟨v, m, rfl⟩))

end Proofs.Late
