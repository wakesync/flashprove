-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceMix.lean: a service that runs a first step and keeps its value to itself, and simulators that do so on a table of answers. No protocol is named. -/
import KL.KeyedSlotHide
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride Prob Sealed HashCore.Hide.Twin2
variable {I : Interface} {X F A B A' B' : Type} (first : RandomizedOracleAlgorithm X)
/-- The first step makes a value, and the service at this value runs. -/
def LinkingService.behind (service : X → LinkingService I F) : LinkingService I F where
  State := Σ x, (service x).State
  start := first.bind fun x => (service x).start.bind fun y => .done (y.1, y.2.1, ⟨x, y.2.2⟩)
  batch state mode requests := ((service state.1).batch state.2 mode requests).bind fun y => .done (y.1, y.2.1, ⟨state.1, y.2.2⟩)
  part state batch ask := ((service state.1).part state.2 batch ask).bind fun y => .done (y.1, ⟨state.1, y.2⟩)
  link state number := ((service state.1).link state.2 number).bind fun y => .done (y.1, ⟨state.1, y.2⟩)
/-- The simulator runs the first step on uniform answers, and goes on from the table of these answers. -/
def ServiceSimulator.behind (simulator : X → Table → ServiceSimulator I A B) : ServiceSimulator I A B :=
  { ServiceSimulator.after first simulator with start n := ((ServiceSimulator.after first simulator).start n).map fun y => (y.1, y.2.1.1, y.2.2) }
def LinkingSimulator.behind (simulator : X → Table → LinkingSimulator I F A B) : LinkingSimulator I F A B :=
  { ServiceSimulator.behind first fun x T => (simulator x T).toServiceSimulator with link state number := ((simulator _ _).link state.2 number).map fun y => (y.1, ⟨state.1, y.2⟩) }
namespace Mix
/-- Each run is the first step and then a run at its value. -/
def Real (t : Service I) (s : X → Service I) : Prop := ∀ limits (run : Run I limits) h, (real t run).run h = (first.bind fun x => real (s x) run).run h
def Ideal (T : ServiceSimulator I A B) (S : X → Table → ServiceSimulator I A B) : Prop := ∀ leak limits (run : Run I limits), run.ideal T leak = (tabled first fun _ => none).bind fun z => run.ideal (S z.1 z.2) leak
variable {first}
theorem steps {W W' : World PMF I} (f : W.State → W'.State) (draw : W'.draw = W.draw) (query : ∀ s y, W'.query (f s) y = (W.query s y).map (Prod.map id f))
    (batch : ∀ s b, W'.batch (f s) b = (W.batch s b).map (Prod.map id f)) (part : ∀ s t a, W'.part (f s) t a = (W.part s t a).map (Prod.map id f)) (sched) :
    ∀ (D : Adversary I) k v s, W'.steps sched D k v (f s) = W.steps sched D k v s
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => rfl
  | .sample _ next, k, _, _ => by simp only [World.steps, draw, bind]; exact congrArg _ (funext fun i => steps f draw query batch part sched (next i) k _ _)
  | .query _ next, k, _, _ => by simp only [World.steps, query, bind, PMF.bind_map]; exact congrArg _ (funext fun i => steps f draw query batch part sched (next i.1) k _ _)
  | .askPart _ _ next, k, _, _ => by simp only [World.steps, part, bind, PMF.bind_map]; exact congrArg _ (funext fun i => steps f draw query batch part sched (next i.1) k _ _)
  | .nextBatch next, k + 1, v, _ => by
    simp only [World.steps]
    cases sched v; · rfl
    simp only [batch, bind, PMF.bind_map]; exact congrArg _ (funext fun i => steps f draw query batch part sched (next i.1) k _ _)
theorem real_of {t : Service I} {s : X → Service I} (f : ∀ x, (s x).State → t.State) (start : ∀ h, t.start.run h = (first.run h).bind fun x => ((s x).start.run h).map fun y => (y.1, y.2.1, f x y.2.2))
    (batch : ∀ h x σ m l, (t.batch (f x σ) m l).run h = (((s x).batch σ m l).run h).map fun y => (y.1, y.2.1, f x y.2.2)) (part : ∀ h x σ i a, (t.part (f x σ) i a).run h = (((s x).part σ i a).run h).map (Prod.map id (f x))) :
    Real first t s := fun _ run h => by
  simp only [real, World.experiment, Service.world, bind, Ride.run_bind, start, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
  erw [World.steps_at, World.steps_at]
  refine steps (W := (s x).world.at h) (W' := t.world.at h) (f x) rfl (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ => ?_) (part h x) ..
  simp only [World.at, Service.world, bind, pure, Ride.run_bind, batch, PMF.bind_map, PMF.map_bind, RandomizedOracleAlgorithm.run, PMF.pure_map]; rfl
theorem ideal_of {T : ServiceSimulator I A B} {S : X → Table → ServiceSimulator I A B} (f : ∀ z : X × Table, (S z.1 z.2).State → T.State)
    (start : ∀ n, T.start n = (tabled first fun _ => none).bind fun z => ((S z.1 z.2).start n).map fun y => (y.1, y.2.1, f z y.2.2)) (query : ∀ z σ y, T.query (f z σ) y = ((S _ _).query σ y).map (Prod.map id (f z)))
    (batch : ∀ z σ m l a, T.batch (f z σ) m l a = ((S _ _).batch σ m l a).map fun y => (y.1, y.2.1, f z y.2.2)) (part : ∀ z σ i a b, T.part (f z σ) i a b = ((S _ _).part σ i a b).map (Prod.map id (f z))) :
    Ideal first T S := fun leak _ run => by
  simp only [Run.ideal, World.experiment, ServiceSimulator.world, bind, start, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun z => congrArg _ (funext fun y => ?_))
  refine steps (W := (S z.1 z.2).world leak run.batchCount) (W' := T.world leak run.batchCount) (Prod.map (f z) id) rfl (fun _ _ => ?_) (fun _ _ => ?_) (fun σ t _ => ?_) _ _ _ _ (_, [])
  · simp only [ServiceSimulator.world, Prod.map_fst, query, PMF.map_comp]; rfl
  · simp only [ServiceSimulator.world, Prod.map_fst, batch, bind, pure, PMF.map_bind, PMF.bind_map, PMF.pure_map]; rfl
  · obtain ⟨σ, l⟩ := σ; simp only [ServiceSimulator.world, Prod.map_apply, id]; cases l[t]?
    · exact Eq.symm (PMF.pure_map ..)
    · simp only [part, PMF.map_comp]; rfl
theorem ideal_behind (S : X → Table → ServiceSimulator I A B) : Ideal first (.behind first S) S :=
  ideal_of (⟨·, ·⟩) (fun _ => by simp only [ServiceSimulator.behind, ServiceSimulator.after, PMF.map_bind, PMF.map_comp]; rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
theorem real_within (s : X → LinkingService I F) (budget) : Real first ((LinkingService.behind first s).within budget) fun x => (s x).within budget := by
  refine real_of (fun x σ => (σ.1, ⟨x, σ.2⟩)) (fun h => ?_) (fun h x σ m l => ?_) fun h x σ i a => ?_
  · simp only [LinkingService.within, LinkingService.behind, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  · simp only [LinkingService.within, LinkingService.behind]; split; swap; · exact Eq.symm (PMF.pure_map ..)
    cases m <;> simp only [bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  · simp only [LinkingService.within, LinkingService.behind]; cases batchAt σ.1 i; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
theorem ideal_within (S : X → Table → LinkingSimulator I F A B) (budget) : Ideal first ((LinkingSimulator.behind first S).within budget) fun x T => (S x T).within budget := by
  refine ideal_of (fun z σ => (σ.1, ⟨z, σ.2⟩)) (fun n => ?_) (fun z σ y => ?_) (fun z σ m l a => ?_) fun z σ i a b => ?_ <;> simp only [LinkingSimulator.within, LinkingSimulator.behind, ServiceSimulator.behind, ServiceSimulator.after]
  · simp only [PMF.map_bind, PMF.map_comp]; rfl
  · simp only [PMF.map_comp]; rfl
  · split; swap; · exact Eq.symm (PMF.pure_map ..)
    cases m <;> cases a <;> simp only [bind, pure, PMF.bind_map, PMF.map_bind, PMF.pure_map] <;> rfl
  · cases batchAt σ.1 i <;> cases b <;> simp only [pure, PMF.pure_map, PMF.map_comp] <;> rfl
def widen (X : Type) : Adversary I → Adversary (I.also X)
  | .stop => .stop
  | .query x next => .query x fun d => widen X (next d)
  | .sample b next => .sample b fun d => widen X (next d)
  | .nextBatch next => .nextBatch fun d => widen X (next d)
  | .askPart i a next => .askPart i a fun d => widen X (next d)
theorem widen_back (D : Adversary I) : (widen X D).without = D ∧ ∀ q p n, D.Bounded q p n → (widen X D).Bounded q p n := by
  induction D with
  | stop => exact ⟨rfl, fun _ _ _ => id⟩
  | query _ _ ih => exact ⟨by simp only [widen, Adversary.without, (ih _).1], fun _ _ _ b => ⟨b.1, fun d => (ih d).2 _ _ _ (b.2 d)⟩⟩
  | sample _ _ ih | nextBatch _ ih => exact ⟨by simp only [widen, Adversary.without, (ih _).1], fun _ _ _ b d => (ih d).2 _ _ _ (b d)⟩
  | askPart _ _ _ ih => exact ⟨by simp only [widen, Adversary.without, (ih _).1], fun _ _ _ b => ⟨b.1, b.2.1, fun d => (ih d).2 _ _ _ (b.2.2 d)⟩⟩
variable {t : Service I} {s : X → Service I} {T : ServiceSimulator I A B} {S : X → Table → ServiceSimulator I A B} {leak : Batch I.Mode → PMF (A × B)} {limits : Limits I.Mode} {ε : ℝ≥0∞}
/-- **What hides with the value shown hides without.** -/
theorem hides (a : Real first t s) (b : Ideal first T S) (zk : ZeroKnowledgeBy (ServiceSimulator.after first S) (Service.after first s) leak limits ε) : ZeroKnowledgeBy T t leak limits ε := fun run => by
  let wide : Run (I.also X) limits := ⟨fun v => run.scheduler v.without, fun c p => widen X (run.adversary c p.1), run.batchCount, fun _ => run.fits _, fun _ _ => (widen_back _).2 _ _ _ (run.bounded ..), run.few⟩
  have back x : given wide x = run := by obtain ⟨_, _, _, _, _, _⟩ := run; simp only [given, wide, (widen_back _).1]; rfl
  have u h : (real t run).run h = ((real (Service.after first s) wide).run h).map (·.without) := by
    rw [a, real_eq]; simp only [back, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]; exact congrArg _ (funext fun _ => (PMF.bind_pure _).symm)
  have v : run.ideal T leak = (wide.ideal (ServiceSimulator.after first S) leak).map (·.without) := by
    rw [b]; erw [ideal_eq]; simp only [back, PMF.map_bind, PMF.map_comp]; exact congrArg _ (funext fun _ => (PMF.map_id _).symm)
  obtain ⟨near, once⟩ := zk wide
  intro ideal; rw [show ideal = _ from v]
  refine ⟨iSup_le fun E => le_trans (le_of_eq ?_) ((le_iSup _ ((·.without) ⁻¹' E)).trans near), (event_map' ..).trans once⟩
  simp only [VerifiableInference.Prob, u, event_map']; rfl
open OwnSlot in
/-- **OwnSlot.trimmed**, for simulators that go on from the first step's table. -/
theorem trimmed {T' : ServiceSimulator I A' B'} {S' : X → Table → ServiceSimulator I A' B'} {leak' Y} {p : PMF Y} {Hit δ all} (rare : ∀ y, eventProbability p (Hit y) ≤ δ) (cut) (b : Ideal first T S) (b' : Ideal first T' S')
    (zk : ZeroKnowledgeBy T t leak limits ε) (shut : ∀ x L, ∀ n ≤ limits.batches, Shut (cutWorld cut ((S x L).world leak n)) ((S' x L).world leak' n) p Hit n all) (steady : ∀ x L, (S' x L).AnswersConsistently leak' limits) :
    ZeroKnowledgeBy T' (t.trimming cut) leak' limits (ε + limits.queries * (all * δ)) := fun run => by
  intro ideal; rw [show ideal = _ from b' ..]
  refine ⟨(Extending.triangle _ (eventProbability (cutView cut <$> (cutRun cut run).ideal T leak)) _).trans (add_le_add ?_ ?_), never _ fun z _ => steady _ _ run⟩
  · rw [show (t.trimming cut).world = cutWorld cut t.world from rfl, cut_experiment]
    exact Later.near_map _ (zk (cutRun cut run)).1
  · rw [b, show ∀ p : PMF _, cutView cut <$> p = p.map (cutView cut) from fun _ => rfl, PMF.map_bind]
    exact mixed _ fun z _ => by have := near (shut z.1 z.2 _ run.few) rare run.scheduler run.bounded; rw [cut_experiment] at this; exact this
/-- **A bit check of the first slots tells their reports alone**, behind a first step. -/
theorem firstSlots {U : ServiceTypes} {G V Z R : Type} {Tape : U.Mode → Type} {protocol : X → U.Mode → Protocol U.Weights G V} (honest : ∀ x, Honest (protocol x) Z Tape R) (later : ∀ x, LinkStrategies (protocol x) Z Tape) (budget k) {most}
    (small : ∀ x mode, (protocol x mode).slots ≤ most) {t leak limits ε} (zk : ZeroKnowledgeBy ((LinkingSimulator.behind first fun x => (honest x).linkingSimulator (later x)).within budget) t leak limits ε) :
    ZeroKnowledgeBy ((LinkingSimulator.behind first fun x L => (honest x).firstSlotsSimulator (later x) L k).within budget) (t.trimming (Compiler.firstSlots k)) (trimmedLeak (Option.map (·.take k)) leak) limits
      (ε + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  refine trimmed OwnSlot.hit_rare _ (ideal_within _ budget) (ideal_within _ budget) zk (fun x L n le => OwnSlot.shut (honest x) (later x) L budget k (small x) leak n _ (Nat.mul_le_mul_right _ le)) fun x L run => ?_
  refine Consistent.log (Consistent.within (simulator := (honest x).firstSlotsSimulator (later x) L k)
    (let all := Twin2.consistentAt ((honest x).linkingDrafter (later x)).toDrafter L (fun mode => (protocol x mode).slots) (protocol x (honest x).first).slots;
      ⟨all.known, all.again, all.learns, all.query, all.batch, (Twin2.consistentCore (verdictOf := (honest x).verdictOf) { ((honest x).linkingDrafter (later x)).toDrafter with bitChecked outcome := min k (protocol x outcome.1).slots } 0).part⟩)
    (fun state number made mem => ?_) budget) ..
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
  exact answeredBy_within Table.answer id Table.answer_within _ _ y hy
end Mix
end VerifiableInference
