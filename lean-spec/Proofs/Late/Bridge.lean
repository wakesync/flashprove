-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keys.Worlds
import Proofs.Late.Trees
import Proofs.Masters.TurnWrapper

/-! The page's services and simulators as the implementation's. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Late
open Statements Proofs.Wrapper
open FlashProve.Compiler (HasUse)
open FlashProve.Compiler.Later (Good Over whole draws_seats)
variable {I : Interface} {M A B N C : Type}

abbrev srcI (I : Interface) : VerifiableInference.Interface := ⟨I.Mode, I.Published, I.BatchString, I.Package, I.Ask, I.Answer⟩

def pageRequest (r : VerifiableInference.ClientRequest) : ClientRequest := ⟨r.prompt, r.output, r.nonce⟩
@[simp] theorem page_src (r) : pageRequest (srcRequest r) = r := rfl
@[simp] theorem src_page (r) : srcRequest (pageRequest r) = r := rfl

def pageBatch (b : VerifiableInference.Batch M) : Batch M := ⟨b.mode, b.members.map fun m => (pageRequest m.1, m.2)⟩
def srcShown (x : Shown I) : VerifiableInference.Shown (srcI I) := (x.1, x.2.1, x.2.2.map fun o => (srcRequest o.1, o.2))
def srcView (v : ServiceView I) : VerifiableInference.ServiceView (srcI I) :=
  ⟨v.commitment, v.published, v.batches.map srcShown, v.asks, v.trace, v.randomSamples⟩

def pageAdversary : VerifiableInference.Adversary (srcI I) → Adversary I
  | .stop => .stop
  | .query x k => .query x fun d => pageAdversary (k d)
  | .sample b k => .sample b fun d => pageAdversary (k d)
  | .nextBatch k => .nextBatch fun d => pageAdversary (k (srcShown d))
  | .askPart i a k => .ask i a fun d => pageAdversary (k d)

theorem pageAdversary_bounded (D : VerifiableInference.Adversary (srcI I)) : ∀ {q p s}, D.Bounded q p s → (pageAdversary D).Bounded q p s := by
  induction D with
  | stop => intros; trivial
  | query x k ih => exact fun b => ⟨b.1, fun d => ih d (b.2 d)⟩
  | sample x k ih => exact fun b d => ih d (b d)
  | nextBatch k ih => exact fun b d => ih _ (b _)
  | askPart i x k ih => exact fun b => ⟨b.1, b.2.1, fun d => ih d (b.2.2 d)⟩

@[reducible] def srcWorld (V : World PMF I) : VerifiableInference.World PMF (srcI I) :=
  ⟨V.State, V.start, V.draw, V.query, fun s b => (V.batch s (pageBatch b)).map fun x => (srcShown x.1, x.2), V.ask⟩

theorem srcWorld_experiment (V : World PMF I) (sched adv n) : (srcWorld V).experiment sched adv n =
    (V.experiment (fun v => (sched (srcView v)).map pageBatch) (fun c p => pageAdversary (adv c p)) n).map srcView := by
  have steps (D : VerifiableInference.Adversary (srcI I)) : ∀ n u v (s : V.State), u = srcView v → (srcWorld V).steps sched D n u s =
      (V.steps (fun v => (sched (srcView v)).map pageBatch) (pageAdversary D) n v s).map srcView := by
    induction D with
    | stop => rintro n _ v s rfl; exact Eq.symm (PMF.pure_map ..)
    | query x k ih => rintro n _ v s rfl; exact Eq.trans (congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ rfl)) (PMF.map_bind ..).symm
    | sample x k ih => rintro n _ v s rfl; exact Eq.trans (congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ rfl)) (PMF.map_bind ..).symm
    | askPart i x k ih =>
      rintro n _ v s rfl
      simp only [World.steps, pageAdversary, VerifiableInference.World.steps, bind_is, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ (by simp [srcView]))
    | nextBatch k ih =>
      rintro (_ | n) _ v s rfl
      · exact Eq.symm (PMF.pure_map ..)
      simp only [World.steps, pageAdversary, VerifiableInference.World.steps]
      cases sched (srcView v)
      · exact Eq.symm (PMF.pure_map ..)
      simp only [Option.map_some, bind_is, PMF.map_bind, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ (by simp [srcView]))
  simp only [World.experiment, VerifiableInference.World.experiment, bind_is, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun d => steps _ _ _ _ _ rfl)

@[reducible] def srcService (Z : Service I) : VerifiableInference.Service (srcI I) :=
  ⟨Z.State, Z.start.toSrc, fun s m r => (Z.batch s m (r.map pageRequest)).toSrc, fun s k a => (Z.ask s k a).toSrc⟩

@[reducible] def srcSim (S : ServiceSimulator I A B) : VerifiableInference.ServiceSimulator (srcI I) A B :=
  ⟨S.State, S.start, S.query, fun s m r => S.batch s m (r.map pageRequest), S.ask⟩

@[reducible] def srcLimits (limits : Limits M) : VerifiableInference.Limits M :=
  ⟨fun m r => limits.admits m (r.map pageRequest), limits.batches, limits.queries, limits.asks⟩

theorem pageBatch_requests (b : VerifiableInference.Batch M) : (pageBatch b).members.map (·.1) = (b.members.map (·.1)).map pageRequest := by
  simp [pageBatch]

theorem src_hides {S : ServiceSimulator I A B} {Z leak limits ε} (zk : ZeroKnowledgeBy S Z leak limits ε) :
    VerifiableInference.ZeroKnowledgeBy (srcSim S) (srcService Z) (fun b => leak (pageBatch b)) (srcLimits limits) ε := fun run => by
  obtain ⟨near, consistent⟩ := zk ⟨fun v => (run.scheduler (srcView v)).map pageBatch, fun c p => pageAdversary (run.adversary c p), run.batchCount,
    fun v b m => by obtain ⟨b, u, rfl⟩ := Option.mem_map.1 m; rw [pageBatch_requests]; exact run.fits _ b u,
    fun c p => pageAdversary_bounded _ (run.bounded c p), run.few⟩
  have real h : srcAtHash (srcService Z) h = srcWorld (atHash Z h) := by
    simp only [srcAtHash, srcWorld, VerifiableInference.World.mk.injEq, heq_eq_eq, true_and, RandomizedAlgorithm.run_toSrc, and_true]
    funext s b
    rw [PMF.map_comp, pageBatch_requests]
    congr 1; funext x
    simp [srcShown, pageBatch, List.zipIdx_map, List.filter_map, Function.comp_def]
  have ideal n : (srcSim S).world (fun b => leak (pageBatch b)) n = srcWorld (S.world leak n) := by
    simp only [VerifiableInference.ServiceSimulator.world, ServiceSimulator.world, srcWorld, VerifiableInference.World.mk.injEq, heq_eq_eq, true_and]
    constructor
    · funext s b
      have e : (pageBatch b).corrupted = b.corrupted.map pageRequest := by
        simp [pageBatch, Batch.corrupted, VerifiableInference.Batch.corrupted, List.filter_map, Function.comp_def]
      simp only [bind_is, pure_is, PMF.map_bind, PMF.pure_map, e]
      refine congrArg _ (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))
      simp [srcShown, pageBatch, List.zipIdx_map, Function.comp_def]
    · funext s k _; cases s.2[k]? <;> rfl
  dsimp only at near consistent ⊢
  simp only [VerifiableInference.statisticalDistance, VerifiableInference.Prob, VerifiableInference.eventProbability, src_run_experiment, real, ideal,
    srcWorld_experiment, ← run_experiment, PMF.toOuterMeasure_map_apply]
  exact ⟨le_trans (iSup_le fun E => le_iSup_of_le (srcView ⁻¹' E) le_rfl) near, consistent⟩

theorem tagged_blind (x) : ¬ HasUse [6, 23] (FlashProve.Compiler.bitsOf (tagged 9 x)) :=
  fun u => FlashProve.Compiler.Later.uses u (l' := [9]) ⟨9, .head _, _, rfl⟩

end Proofs.Late
