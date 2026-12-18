-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.Drawn
import Proofs.Base.Algorithms
import Proofs.Earlier.Restores

/-! A service at a fixed hash function is a world of distributions. Coupled worlds give the same
views. Drawing one of several services keeps completeness and zero knowledge. -/

noncomputable section
open scoped ENNReal Classical
open MeasureTheory Statements
namespace Proofs.Keys
variable {I : Interface} {α β A B : Type}

theorem pmf_bind (x : PMF α) (f : α → PMF β) : x >>= f = x.bind f := rfl
theorem pmf_pure (x : α) : (pure x : PMF α) = PMF.pure x := rfl

def shown (b : Batch I.Mode) (file : I.BatchString) (package : ℕ → I.Package) : Shown I :=
  (b.mode, file, (b.members.zipIdx.filter (·.1.2)).map fun m => (m.1.1, package m.2))

@[reducible] def worldAt (Z : Service I) (h : Hash) : World PMF I where
  State := Z.State
  start := Z.start.run h
  draw b := PMF.uniformOfFintype (Fin (b + 1))
  query s x := PMF.pure (h x, s)
  batch s b := ((Z.batch s b.mode (b.members.map (·.1))).run h).map fun r => (shown b r.1 r.2.1, r.2.2)
  ask s i a := (Z.ask s i a).run h

section
variable (W : World PMF I) (sch : ServiceView I → Option (Batch I.Mode)) (n : ℕ) (v : ServiceView I) (s : W.State)
theorem steps_stop : W.steps sch .stop n v s = PMF.pure v := by rw [World.steps]; rfl
theorem steps_query (x k) : W.steps sch (.query x k) n v s = (W.query s x).bind fun r =>
    W.steps sch (k r.1) n { v with trace := v.trace ++ [(x, r.1)] } r.2 := by rw [World.steps]; rfl
theorem steps_sample (b k) : W.steps sch (.sample b k) n v s = (W.draw b).bind fun r =>
    W.steps sch (k r) n { v with randomSamples := v.randomSamples ++ [r.val] } s := by rw [World.steps]; rfl
theorem steps_zero (k) : W.steps sch (.nextBatch k) 0 v s = PMF.pure v := by rw [World.steps]; rfl
theorem steps_batch (k) : W.steps sch (.nextBatch k) (n + 1) v s = (sch v).elim (PMF.pure v) fun b =>
    (W.batch s b).bind fun r => W.steps sch (k r.1) n { v with batches := v.batches ++ [r.1] } r.2 := by
  rw [World.steps]; cases sch v <;> rfl
theorem steps_bitCheck (i a k) : W.steps sch (.ask i a k) n v s = (W.ask s i a).bind fun r =>
    W.steps sch (k r.1) n { v with asks := v.asks ++ [(i, a, r.1)] } r.2 := by rw [World.steps]; rfl
theorem experiment_eq (adv) : W.experiment sch adv n = W.start.bind fun r =>
    W.steps sch (adv r.1 r.2.1) n { commitment := r.1, published := r.2.1 } r.2.2 := rfl
end

theorem run_steps (Z : Service I) (h sch) (adv : Adversary I) : ∀ n v (s : Z.State),
    (Z.world.steps sch adv n v s).run h = (worldAt Z h).steps sch adv n v s := by
  induction adv with
  | stop => intros; rw [World.steps, steps_stop]; rfl
  | query x k ih => intros; rw [World.steps, steps_query, PMF.pure_bind]; exact ih ..
  | sample b k ih => intros; rw [World.steps, steps_sample]; exact congrArg (PMF.bind _) (funext fun d => ih d ..)
  | ask i what k ih =>
    intros; rw [World.steps, steps_bitCheck, RandomizedAlgorithm.run_bind]
    exact congrArg (PMF.bind _) (funext fun d => ih ..)
  | nextBatch k ih =>
    rintro (_ | n) v s
    · rw [World.steps, steps_zero]; rfl
    rw [World.steps, steps_batch]
    cases sch v with
    | none => rfl
    | some b =>
      refine (RandomizedAlgorithm.run_bind ..).trans ((congrArg (PMF.bind · _) (RandomizedAlgorithm.run_bind ..)).trans ?_)
      exact congrArg (PMF.bind _) (funext fun d => ih ..)

theorem run_experiment (Z : Service I) (h sch adv n) :
    (Z.world.experiment sch adv n).run h = (worldAt Z h).experiment sch adv n :=
  (RandomizedAlgorithm.run_bind ..).trans (congrArg (PMF.bind _) (funext fun _ => run_steps ..))

def Coupled (x : PMF α) (y : PMF β) (R : α → β → Prop) : Prop :=
  ∀ (γ : Type) (k : α → PMF γ) (k' : β → PMF γ), (∀ a b, R a b → k a = k' b) → x.bind k = y.bind k'

theorem Coupled.maps {γ : Type} {R : α → β → Prop} (z : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ c, R (f c) (g c)) :
    Coupled (z.map f) (z.map g) R := fun _ k k' e => by
  rw [PMF.bind_map, PMF.bind_map]; exact congrArg _ (funext fun c => e _ _ (h c))

theorem Coupled.of_eq {R : α → β → Prop} {x : PMF α} {y : PMF β} (f : β → α) (e : x = y.map f) (h : ∀ c, R (f c) c) :
    Coupled x y R := by
  have := Coupled.maps (R := R) y (f := f) (g := id) h
  rwa [PMF.map_id, ← e] at this

structure Mirrors (V W : World PMF I) (R : V.State → W.State → Prop) : Prop where
  draw : V.draw = W.draw
  query : ∀ {s t}, R s t → ∀ i, Coupled (V.query s i) (W.query t i) fun x y => x.1 = y.1 ∧ R x.2 y.2
  batch : ∀ {s t}, R s t → ∀ i, Coupled (V.batch s i) (W.batch t i) fun x y => x.1 = y.1 ∧ R x.2 y.2
  bitCheck : ∀ {s t}, R s t → ∀ i a, Coupled (V.ask s i a) (W.ask t i a) fun x y => x.1 = y.1 ∧ R x.2 y.2

theorem Mirrors.steps {V W : World PMF I} {R} (m : Mirrors V W R) (sch) (adv : Adversary I) :
    ∀ n v s t, R s t → V.steps sch adv n v s = W.steps sch adv n v t := by
  induction adv with
  | stop => intros; rw [steps_stop, steps_stop]
  | query x k ih =>
    intro n v s t r; rw [steps_query, steps_query]
    exact m.query r x _ _ _ fun a b e => by rw [e.1]; exact ih _ _ _ _ _ e.2
  | sample b k ih =>
    intro n v s t r; rw [steps_sample, steps_sample, m.draw]
    exact congrArg _ (funext fun d => ih _ _ _ _ _ r)
  | ask x what k ih =>
    intro n v s t r; rw [steps_bitCheck, steps_bitCheck]
    exact m.bitCheck r x what _ _ _ fun a b e => by rw [e.1]; exact ih _ _ _ _ _ e.2
  | nextBatch k ih =>
    rintro (_ | n) v s t r
    · rw [steps_zero, steps_zero]
    rw [steps_batch, steps_batch]
    cases sch v with
    | none => rfl
    | some x => exact m.batch r x _ _ _ fun a b e => by rw [e.1]; exact ih _ _ _ _ _ e.2

theorem Mirrors.experiment {V W : World PMF I} {R} (m : Mirrors V W R)
    (start : Coupled V.start W.start fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ R x.2.2 y.2.2) (sch adv n) :
    V.experiment sch adv n = W.experiment sch adv n := by
  rw [experiment_eq, experiment_eq]
  exact start _ _ _ fun a b e => by rw [e.1, e.2.1]; exact m.steps _ _ _ _ _ _ e.2.2

theorem distance_le {p q : Set α → ℝ≥0∞} {e} : statisticalDistance p q ≤ e ↔ ∀ E, p E ≤ q E + e ∧ q E ≤ p E + e := by
  simp only [statisticalDistance, iSup_le_iff, max_le_iff, tsub_le_iff_left]

theorem distance_trans {p q r : Set α → ℝ≥0∞} {a b} (x : statisticalDistance p q ≤ a) (y : statisticalDistance q r ≤ b) :
    statisticalDistance p r ≤ b + a := by
  rw [distance_le] at *
  intro E
  refine ⟨(x E).1.trans ?_, (y E).2.trans ?_⟩
  · rw [← add_assoc]; exact add_le_add (y E).1 le_rfl
  · rw [add_comm b, ← add_assoc]; exact add_le_add (x E).2 le_rfl

theorem hides_mono {S : ServiceSimulator I A B} {Z leak limits a b} (h : ZeroKnowledgeBy S Z leak limits a) (le : a ≤ b) :
    ZeroKnowledgeBy S Z leak limits b := fun run => ⟨(h run).1.trans le, (h run).2⟩

section Drawn
variable {n : ℕ} (Z : Fin (n + 1) → Service I) (S : Fin (n + 1) → ServiceSimulator I A B)

def drawnSimulator : ServiceSimulator I A B where
  State := Σ i, (S i).State
  start count := (PMF.uniformOfFintype _).bind fun i => ((S i).start count).map fun x => (x.1, x.2.1, ⟨i, x.2.2⟩)
  query s x := ((S s.1).query s.2 x).map fun x => (x.1, ⟨s.1, x.2⟩)
  batch s mode requests told := ((S s.1).batch s.2 mode requests told).map fun x => (x.1, x.2.1, ⟨s.1, x.2.2⟩)
  ask s i a told := ((S s.1).ask s.2 i a told).map fun x => (x.1, ⟨s.1, x.2⟩)

theorem drawn_real (h sch adv count) : ((Service.drawn none Z).world.experiment sch adv count).run h =
    (PMF.uniformOfFintype _).bind fun i => ((Z i).world.experiment sch adv count).run h := by
  have m i : Mirrors (worldAt (Service.drawn none Z) h) (worldAt (Z i) h) fun s t => s = ⟨i, t⟩ := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> rintro _ t rfl x <;> [skip; skip; intro a] <;> refine .of_eq (fun r => (r.1, ⟨i, r.2⟩)) ?_ fun _ => ⟨rfl, rfl⟩
    · simp only [PMF.pure_map]
    · simp only [Service.drawn, Option.elim_none, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind,
        PMF.pure_map, PMF.map_comp]; rfl
    · exact RandomizedAlgorithm.run_map h ((Z i).ask t x a) _
  simp only [run_experiment, experiment_eq]
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun i => ?_))
  beta_reduce; erw [RandomizedAlgorithm.run_map h (Z i).start, PMF.bind_map]
  exact congrArg _ (funext fun r => (m i).steps _ _ _ _ _ _ rfl)

theorem drawn_ideal (leak sch adv count) : ((drawnSimulator S).world leak count).experiment sch adv count =
    (PMF.uniformOfFintype _).bind fun i => ((S i).world leak count).experiment sch adv count := by
  have m i : Mirrors ((drawnSimulator S).world leak count) ((S i).world leak count) fun s t => s = (⟨i, t.1⟩, t.2) := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> rintro _ ⟨t, l⟩ rfl x <;> [skip; skip; intro a] <;>
      refine .of_eq (fun r => (r.1, ⟨i, r.2.1⟩, r.2.2)) ?_ fun _ => ⟨rfl, rfl⟩ <;>
      simp only [ServiceSimulator.world, drawnSimulator]
    · simp only [PMF.map_comp]; rfl
    · simp only [pmf_bind, pmf_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map]; rfl
    · cases l[x]? <;> simp only [PMF.map_comp, pmf_pure, PMF.pure_map] <;> rfl
  simp only [experiment_eq]
  refine (PMF.bind_map ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun i => ?_)))
  refine (PMF.bind_map ..).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
  exact congrArg _ (funext fun r => (m i).steps _ _ _ _ _ _ rfl)

variable {Z S} {limits : Limits I.Mode}

theorem drawn_holds {property} (each : ∀ i, HoldsInEveryRun (Z i) limits property) :
    HoldsInEveryRun (Service.drawn none Z) limits property := fun run h v m => by
  rw [drawn_real, PMF.mem_support_bind_iff] at m
  obtain ⟨i, -, m⟩ := m
  exact each i run h v m

theorem measurable_run (a : RandomizedAlgorithm α) (E) : Measurable fun h => (a.run h).toOuterMeasure E := by
  simpa only [RandomizedAlgorithm.run_toSrc, VerifiableInference.eventProbability] using FlashProve.Proof.measurable_run E a.toSrc

theorem drawn_hides {leak e} (each : ∀ i, ZeroKnowledgeBy (S i) (Z i) leak limits e) :
    ZeroKnowledgeBy (drawnSimulator S) (Service.drawn none Z) leak limits e := fun run => by
  let u := PMF.uniformOfFintype (Fin (n + 1))
  have mean {a b : Fin (n + 1) → ℝ≥0∞} (h : ∀ i, a i ≤ b i + e) : ∑ i, u i * a i ≤ ∑ i, u i * b i + e := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_right (h i) _).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← tsum_fintype (L := SummationFilter.unconditional _) u, PMF.tsum_coe, one_mul]
  have real (E) : Prob ((Service.drawn none Z).world.experiment run.scheduler run.adversary run.batchCount) E =
      ∑ i, u i * Prob ((Z i).world.experiment run.scheduler run.adversary run.batchCount) E := by
    simp only [Prob, drawn_real, ← lintegral_const_mul _ (measurable_run ..)]
    rw [← lintegral_finsetSum _ fun _ _ => (measurable_run ..).const_mul _]
    exact lintegral_congr fun h => by rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  simp only [drawn_ideal, PMF.toOuterMeasure_bind_apply, tsum_fintype, distance_le, real]
  exact ⟨fun E => ⟨mean fun i => (distance_le.1 (each i run).1 E).1, mean fun i => (distance_le.1 (each i run).1 E).2⟩,
    Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (each i run).2⟩

end Drawn
end Proofs.Keys
