-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/Through.lean: a rule that rarely differs from the hash function adds that chance to each error; completeness moves to the functions that the rule makes.
-/
import Face.Through
import Face.Final.Basics

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open MeasureTheory

namespace VerifiableInference
variable {α β : Type} {rule : HashRule}

theorem through_run_bind (h : Hash) (k : α → RandomizedOracleAlgorithm β) :
    ∀ a : RandomizedOracleAlgorithm α, (a.bind k).run h = (a.run h).bind fun x => (k x).run h
  | .done a => (PMF.pure_bind a fun x => (k x).run h).symm
  | .query x n => through_run_bind h k (n (h x))
  | .sample _ n => by
    simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, PMF.bind_bind]
    exact congrArg _ (funext fun d => through_run_bind h k (n d))
theorem through_run_step (h : Hash) : ∀ a : DeterministicOracleAlgorithm α, a.asExperimentStep.run h = PMF.pure (a.evaluate h)
  | .done _ => rfl
  | .query x n => through_run_step h (n (h x))
theorem through_evaluate_bind (h : Hash) (k : α → DeterministicOracleAlgorithm β) :
    ∀ a : DeterministicOracleAlgorithm α, (a.bind k).evaluate h = (k (a.evaluate h)).evaluate h
  | .done _ => rfl
  | .query x n => through_evaluate_bind h k (n (h x))

theorem evaluate_underRule (h : Hash) : ∀ a : DeterministicOracleAlgorithm α, (a.underRule rule).evaluate h = a.evaluate (rule.on h)
  | .done _ => rfl
  | .query _ n => (through_evaluate_bind ..).trans (evaluate_underRule h (n _))
theorem run_underRule (h : Hash) : ∀ a : RandomizedOracleAlgorithm α, (a.underRule rule).run h = a.run (rule.on h)
  | .done _ => rfl
  | .query _ n => by
    rw [RandomizedOracleAlgorithm.underRule, through_run_bind, through_run_step, PMF.pure_bind]; exact run_underRule h (n _)
  | .sample _ n => congrArg _ (funext fun d => run_underRule h (n d))

/-- The rule is the hash function itself but for a chance of δ. -/
def HashRule.Rare (rule : HashRule) (δ : ℝ≥0∞) : Prop :=
  ∃ T : Set Hash, MeasurableSet T ∧ uniformRandomOracle T ≤ δ ∧ ∀ h, h ∉ T → rule.on h = h

theorem HashRule.Rare.prob {δ : ℝ≥0∞} (r : rule.Rare δ) {a a₀ : RandomizedOracleAlgorithm α}
    (same : ∀ h, rule.on h = h → a.run h = a₀.run h) (E : Set α) : Prob a E ≤ Prob a₀ E + δ := by
  obtain ⟨T, m, le, off⟩ := r
  refine le_trans (lintegral_mono (g := fun h => eventProbability (a₀.run h) E + T.indicator 1 h) fun h => ?_) ?_
  · by_cases t : h ∈ T
    · refine le_trans ?_ le_add_self
      rw [Set.indicator_of_mem t]
      exact ((a.run h).toOuterMeasure.mono (Set.subset_univ _)).trans (le_of_eq (by simp [PMF.toOuterMeasure_apply]))
    · rw [same h (off h t)]; exact le_self_add
  · rw [lintegral_add_right _ (measurable_one.indicator m), lintegral_indicator_one m]
    exact add_le_add le_rfl le

variable {δ : ℝ≥0∞} (r : rule.Rare δ)
include r
theorem SoundForWith.underRule {system : ArgumentSystem} {extractor claim ε} (s : SoundForWith system extractor claim ε) :
    SoundForWith (system.underRule rule) extractor claim fun q => ε q + δ := fun cq pq St com hc prover hp =>
  (r.prob (fun h e => by
    simp only [bind, through_run_bind, through_run_step, ArgumentSystem.underRule, evaluate_underRule, e]) _).trans (add_le_add (s cq pq St com hc prover hp) le_rfl)
theorem BindsWith.underRule {system : ArgumentSystem} {extractor ε} (s : BindsWith system extractor ε) :
    BindsWith (system.underRule rule) extractor fun q => ε q + δ := fun cq pq St com hc prover hp =>
  (r.prob (fun h e => by
    simp only [bind, through_run_bind, through_run_step, ArgumentSystem.underRule, evaluate_underRule, e]) _).trans (add_le_add (s cq pq St com hc prover hp) le_rfl)
theorem Binds.underRule {S R : Type} {commit : S → R → DeterministicOracleAlgorithm Commitment} {extractor ε} (s : Binds commit extractor ε) :
    Binds (fun w t => (commit w t).underRule rule) extractor fun q => ε q + δ := fun sample => (s sample).underRule r
theorem VerdictsSound.underRule {A W S : Type} {bitCheck : BitCheck A} {extractor : Commitment → QueryLog → Option W} {extractor' : A → QueryLog → Option S} {IsRight ε}
    (s : VerdictsSound bitCheck extractor extractor' IsRight ε) : VerdictsSound (bitCheck.underRule rule) extractor extractor' IsRight fun q => ε q + δ :=
  fun cq pq St com hc prover hp =>
  (r.prob (fun h e => by
    simp only [bind, through_run_bind, through_run_step, BitCheck.underRule, evaluate_underRule, e]) _).trans (add_le_add (s cq pq St com hc prover hp) le_rfl)

omit r in
theorem steps_same {I : Interface} (service : Service I) {h : Hash} (e : rule.on h = h) (sch) : ∀ (adv : Adversary I) n view st,
    ((service.underRule rule).world.steps sch adv n view st).run h = (service.world.steps sch adv n view st).run h := by
  intro adv
  induction adv with
  | stop => intros; rfl
  | query x k ih => intro n view st; exact ih _ _ _ _
  | sample b k ih =>
    intro n view st
    exact congrArg (PMF.bind _) (funext fun d => ih d _ _ _)
  | nextBatch k ih =>
    intro n view st
    cases n with
    | zero => rfl
    | succ n =>
      simp only [World.steps]
      cases sch view with
      | none => rfl
      | some b =>
        simp only [bind, through_run_bind, Service.world, Service.underRule, run_underRule, e]
        exact congrArg (PMF.bind _) (funext fun d => ih _ _ _ _)
  | askPart b a k ih =>
    intro n view st
    simp only [World.steps, bind, through_run_bind, Service.world, Service.underRule, run_underRule, e]
    exact congrArg (PMF.bind _) (funext fun d => ih _ _ _ _)

theorem ZeroKnowledgeBy.underRule {I : Interface} {A B : Type} {sim : ServiceSimulator I A B} {service : Service I} {leak limits ε}
    (z : ZeroKnowledgeBy sim service leak limits ε) : ZeroKnowledgeBy sim (service.underRule rule) leak limits (ε + δ) := fun run => by
  refine ⟨iSup_le fun E => ?_, (z run).2⟩
  have same : ∀ h, rule.on h = h → ((service.underRule rule).world.experiment run.scheduler run.adversary run.batchCount).run h =
      (service.world.experiment run.scheduler run.adversary run.batchCount).run h := fun h e => by
    simp only [World.experiment, bind, through_run_bind]
    rw [show (service.underRule rule).world.start.run h = service.world.start.run h from (run_underRule ..).trans (by rw [e]; rfl)]
    exact congrArg (PMF.bind _) (funext fun d => steps_same service e _ _ _ _ _)
  have a := r.prob same E
  have b := r.prob (fun h e => (same h e).symm) E
  have c := max_le_iff.1 ((le_iSup _ E).trans (z run).1)
  refine max_le (tsub_le_iff_right.2 (a.trans ?_)) (tsub_le_iff_right.2 ?_)
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 c.1) le_rfl
  · refine (tsub_le_iff_right.1 c.2).trans ((add_le_add le_rfl b).trans (le_of_eq ?_))
    rw [add_assoc, add_comm δ]

omit r
/-- HoldsInEveryRun for the hash functions of a set. -/
def HoldsInRunsAt {I : Interface} (G : Hash → Prop) (service : Service I) (limits : Limits I.Mode) (property : Hash → ServiceView I → Prop) : Prop :=
  ∀ (run : Run I limits) (hash : Hash), G hash →
    ∀ view ∈ ((service.world.experiment run.scheduler run.adversary run.batchCount).run hash).support, property hash view

section complete
variable {I : Interface} (h : Hash)
/-- The adversary that asks the same and goes on with h's answers. -/
def Adversary.knowing : Adversary I → Adversary I
  | .stop => .stop
  | .query x k => .query x fun _ => (k (h x)).knowing
  | .sample b k => .sample b fun d => (k d).knowing
  | .nextBatch k => .nextBatch fun s => (k s).knowing
  | .askPart b a k => .askPart b a fun p => (k p).knowing
theorem Adversary.knowing_bounded : ∀ (a : Adversary I) q p s, a.Bounded q p s → (a.knowing h).Bounded q p s
  | .stop, _, _, _, _ => trivial
  | .query _ k, _, _, _, b => ⟨b.1, fun _ => knowing_bounded (k _) _ _ _ (b.2 _)⟩
  | .sample _ k, _, _, _, b => fun d => knowing_bounded (k d) _ _ _ (b d)
  | .nextBatch k, _, _, _, b => fun d => knowing_bounded (k d) _ _ _ (b d)
  | .askPart _ _ k, _, _, _, b => ⟨b.1, b.2.1, fun d => knowing_bounded (k d) _ _ _ (b.2.2 d)⟩
/-- The view with h's answers in its log. -/
def ServiceView.relog (v : ServiceView I) : ServiceView I := { v with queryLog := v.queryLog.map fun e => (e.1, h e.1) }

theorem steps_knowing (service : Service I) (sch) : ∀ (adv : Adversary I) n (view : ServiceView I) st,
    ((service.underRule rule).world.steps sch adv n (view.relog h) st).run h =
      ((service.world.steps (fun v => sch (v.relog h)) (adv.knowing h) n view st).run (rule.on h)).map (·.relog h) := by
  intro adv
  induction adv with
  | stop => intros; exact (PMF.pure_map ..).symm
  | query x k ih =>
    intro n view st
    refine Eq.trans ?_ (ih (h x) n { view with queryLog := view.queryLog ++ [(x, rule.on h x)] } st)
    simp only [ServiceView.relog, List.map_append]; rfl
  | sample b k ih =>
    intro n view st
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    exact congrArg (PMF.bind _) (funext fun d => ih d n { view with randomSamples := view.randomSamples ++ [d.val] } st)
  | nextBatch k ih =>
    intro n view st
    cases n with
    | zero => exact (PMF.pure_map ..).symm
    | succ n =>
      simp only [World.steps, Adversary.knowing]
      cases sch (view.relog h) with
      | none => exact (PMF.pure_map ..).symm
      | some b =>
        simp only [bind, through_run_bind, Service.world, Service.underRule, run_underRule, PMF.map_bind]
        refine congrArg₂ PMF.bind ?_ (funext fun d => ih d.1 n { view with batches := view.batches ++ [d.1] } d.2)
        rfl
  | askPart b a k ih =>
    intro n view st
    simp only [World.steps, Adversary.knowing, bind, through_run_bind, Service.world, Service.underRule, run_underRule, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun d => ih d.1 n { view with parts := view.parts ++ [(b, a, d.1)] } d.2)
end complete

/-- A property that reads no query log and holds in the runs at every function that the rule makes holds in every run through the rule. -/
theorem HoldsInRunsAt.underRule {I : Interface} {G : Hash → Prop} {service : Service I} {limits property} (c : HoldsInRunsAt G service limits property)
    (made : ∀ h, G (rule.on h)) (blind : ∀ h v log, property h v → property h { v with queryLog := log }) :
    HoldsInEveryRun (service.underRule rule) limits fun h => property (rule.on h) := fun run h view m => by
  have e : ((service.underRule rule).world.experiment run.scheduler run.adversary run.batchCount).run h =
      ((service.world.experiment (fun v => run.scheduler (v.relog h)) (fun c p => (run.adversary c p).knowing h) run.batchCount).run (rule.on h)).map (·.relog h) := by
    simp only [World.experiment, bind, through_run_bind, PMF.map_bind]
    exact congrArg₂ PMF.bind (run_underRule ..) (funext fun d => steps_knowing h service _ _ _ { commitment := d.1, published := d.2.1 } _)
  rw [e, PMF.support_map] at m
  obtain ⟨v, m, rfl⟩ := m
  exact blind _ _ _ (c ⟨fun v => run.scheduler (v.relog h), fun c p => (run.adversary c p).knowing h, run.batchCount, fun v => run.fits _,
    fun c p => Adversary.knowing_bounded h _ _ _ _ (run.bounded c p), run.few⟩ _ (made h) v m)

end VerifiableInference
