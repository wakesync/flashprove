-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Routing.lean: a service that picks the mode of each batch itself, and tells it. The form follows Library/FaceProof/GradingLift. -/
import FaceProof.GradingLift
noncomputable section
namespace KL
open FlashProve VerifiableInference
open scoped ENNReal
variable {I : Interface} {A B : Type}
/-- The file of a batch names the mode that ran. -/
abbrev naming (I : Interface) : Interface := { I with BatchFile := I.Mode × I.BatchFile }
variable (route : I.Mode → List ClientRequest → I.Mode)
/-- **The service** runs the mode that route picks for the mode asked and the requests. -/
def routed (service : Service I) : Service (naming I) :=
  { service with batch := fun state asked requests => (service.batch state (route asked requests) requests).bind fun made => .done ((route asked requests, made.1), made.2) }
/-- Its simulator is told that mode. -/
def routedSimulator (simulator : ServiceSimulator I A B) : ServiceSimulator (naming I) (I.Mode × A) B :=
  { simulator with batch := fun state _ requests told => (simulator.batch state told.1 requests told.2).map fun made => ((told.1, made.1), made.2) }
def rerouted (batch : Batch I.Mode) : Batch I.Mode := ⟨route batch.mode (batch.members.map (·.1)), batch.members⟩
def routedLeak (leak : Batch I.Mode → PMF (A × B)) (batch : Batch I.Mode) : PMF ((I.Mode × A) × B) := (leak (rerouted route batch)).map fun told => (((rerouted route batch).mode, told.1), told.2)
/-- The view with the modes that ran. -/
def asRun (view : ServiceView (naming I)) : ServiceView I := { view with batches := view.batches.map (·.2) |>.map fun shown => (shown.1.1, shown.1.2, shown.2) }

namespace Routing
attribute [local instance] Grading.lawful
variable (back : I.Mode → I.Mode)
def lift (s : Shown I) : Shown (naming I) := (back s.1, (s.1, s.2.1), s.2.2)
def lifted (view : ServiceView I) : ServiceView (naming I) := { view with batches := view.batches.map (lift back) }
def facing : Adversary (naming I) → Adversary I
  | .stop => .stop
  | .query input next => .query input fun answer => facing (next answer)
  | .sample bound next => .sample bound fun draw => facing (next draw)
  | .nextBatch next => .nextBatch fun shown => facing (next (lift back shown))
  | .askPart batch ask next => .askPart batch ask fun part => facing (next part)
theorem bounded (adv : Adversary (naming I)) : ∀ q p k, adv.Bounded q p k → (facing back adv).Bounded q p k := by
  induction adv with
  | stop => intro _ _ _ _; trivial
  | query x next ih => exact fun q p k h => ⟨h.1, fun d => ih d _ _ _ (h.2 d)⟩
  | sample b next ih => exact fun q p k h d => ih d _ _ _ (h d)
  | nextBatch next ih => exact fun q p k h s => ih _ _ _ _ (h _)
  | askPart i a next ih => exact fun q p k h => ⟨h.1, h.2.1, fun r => ih r _ _ _ (h.2.2 r)⟩
theorem experiment {m : Type → Type} [Monad m] [LawfulMonad m] (W : World m I) (batch : W.State → Batch I.Mode → m (Shown (naming I) × W.State)) (sch : ServiceView (naming I) → Option (Batch I.Mode))
    (relate : ∀ v b, sch v = some b → ∀ σ, batch σ b = (fun r => (lift back r.1, r.2)) <$> W.batch σ (rerouted route b)) (adversary count) :
    ({ W with batch } : World m (naming I)).experiment sch adversary count = lifted back <$> W.experiment (fun u => (sch (lifted back u)).map (rerouted route)) (fun c p => facing back (adversary c p)) count := by
  have steps (adv : Adversary (naming I)) : ∀ n u σ, ({ W with batch } : World m (naming I)).steps sch adv n (lifted back u) σ =
      lifted back <$> W.steps (fun u => (sch (lifted back u)).map (rerouted route)) (facing back adv) n u σ := by
    induction adv with
    | stop => intro n u σ; simp only [World.steps, facing, map_pure]
    | query x next ih => intro n u σ; simp only [World.steps, facing, map_bind]; exact bind_congr fun r => ih r.1 n { u with queryLog := u.queryLog ++ [(x, r.1)] } r.2
    | sample b next ih => intro n u σ; simp only [World.steps, facing, map_bind]; exact bind_congr fun d => ih d n { u with randomSamples := u.randomSamples ++ [d.val] } σ
    | askPart i a next ih => intro n u σ; simp only [World.steps, facing, map_bind]; exact bind_congr fun r => ih r.1 n { u with parts := u.parts ++ [(i, a, r.1)] } r.2
    | nextBatch next ih =>
      rintro (_ | n) u σ <;> simp only [World.steps, facing, map_pure]
      cases e : sch (lifted back u) with
      | none => simp only [Option.map_none, map_pure]
      | some b =>
        simp only [Option.map_some, relate _ b e σ, map_bind, bind_map_left]
        refine bind_congr fun r => ?_
        rw [← ih (lift back r.1) n { u with batches := u.batches ++ [r.1] } r.2]
        simp only [lifted, List.map_append, List.map_cons, List.map_nil]
  simp only [World.experiment, map_bind]
  exact bind_congr fun x => steps _ _ { commitment := x.1, published := x.2.1 } x.2.2
variable {route back} {limits : Limits I.Mode} {admits : I.Mode → List ClientRequest → Prop} (keeps : ∀ asked requests, admits asked requests → limits.admits (route asked requests) requests ∧ back (route asked requests) = asked)
def inner (run : Run (naming I) { limits with admits }) : Run I limits where
  scheduler u := (run.scheduler (lifted back u)).map (rerouted route)
  adversary c p := facing back (run.adversary c p)
  batchCount := run.batchCount
  fits v b hb := by obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb; exact (keeps _ _ (run.fits _ b' hb')).1
  bounded c p := bounded _ _ _ _ _ (run.bounded c p)
  few := run.few
theorem real (service : Service I) (run : Run (naming I) { limits with admits }) : (routed route service).world.experiment run.scheduler run.adversary run.batchCount =
    lifted back <$> service.world.experiment (inner keeps run).scheduler (inner keeps run).adversary run.batchCount :=
  experiment route back service.world (routed route service).world.batch _ (fun v b e σ => by
    refine (Grading.bindAssoc ..).trans (.trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun y => ?_)) (Grading.bindAssoc ..).symm)
    exact congrArg (fun a => RandomizedOracleAlgorithm.done ((a, _), _)) (keeps _ _ (run.fits v b e)).2.symm) ..
include keeps
/-- Zero knowledge carries over, up to the mode that ran. -/
theorem hides {simulator : ServiceSimulator I A B} {service leak error} (zk : ZeroKnowledgeBy simulator service leak limits error) :
    ZeroKnowledgeBy (routedSimulator simulator) (routed route service) (routedLeak route leak) { limits with admits } error := fun run => by
  obtain ⟨near, zero⟩ := zk (inner keeps run)
  have e := (experiment route back (simulator.world leak run.batchCount) ((routedSimulator simulator).world (routedLeak route leak) run.batchCount).batch run.scheduler (fun v b e σ => by
    simp only [ServiceSimulator.world, routedSimulator, routedLeak, ← PMF.monad_map_eq_map, bind_map_left, map_bind, map_pure]
    exact bind_congr fun l => bind_congr fun y => congrArg (fun a => pure ((a, _), _)) (keeps _ _ (run.fits v b e)).2.symm) run.adversary run.batchCount).trans (PMF.monad_map_eq_map _ _)
  dsimp only
  erw [real keeps, e]
  exact ⟨(Grading.distance_images_le _ _ _).trans near, (Grading.probability_map _ _ _).trans zero⟩
/-- So does what holds in every run, and the mode that ran stands for the one that was asked. -/
theorem holds {service : Service I} {property} (h : HoldsInEveryRun service limits property) :
    HoldsInEveryRun (routed route service) { limits with admits } fun hash view => property hash (asRun view) ∧ ∀ shown ∈ view.batches, back shown.2.1.1 = shown.1 := fun run hash view seen => by
  rw [real keeps, Grading.run_map, PMF.support_map] at seen
  obtain ⟨u, m, rfl⟩ := seen
  rw [show asRun (lifted back u) = u by simp only [asRun, lifted, List.map_map, Function.comp_def, lift, List.map_id']]
  exact ⟨h (inner keeps run) hash u m, List.forall_mem_map.2 fun _ _ => rfl⟩
end Routing
end KL
