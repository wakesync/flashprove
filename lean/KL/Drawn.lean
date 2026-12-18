-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Drawn.lean: a service that first draws which of several services it is. -/
import FaceProof.ServiceLinks
import FaceProof.UnionBound
import Face.ServiceBudget
import FaceProof.SimulatorComposed
noncomputable section
namespace KL
open VerifiableInference MeasureTheory
open scoped ENNReal
variable {I : Interface} {A B : Type} {n : ℕ} (services : Fin (n + 1) → Service I) (simulators : Fin (n + 1) → ServiceSimulator I A B)
/-- It draws a number at the start and keeps it. -/
def drawnService : Service I where
  State := Σ i, (services i).State
  start := .sample n fun i => (services i).start.bind fun x => .done (x.1, x.2.1, ⟨i, x.2.2⟩)
  batch s mode requests := ((services s.1).batch s.2 mode requests).bind fun x => .done (x.1, x.2.1, ⟨s.1, x.2.2⟩)
  part s batch ask := ((services s.1).part s.2 batch ask).bind fun x => .done (x.1, ⟨s.1, x.2⟩)
/-- The simulator draws a number of its own. -/
def drawnSimulator : ServiceSimulator I A B where
  State := Σ i, (simulators i).State
  start count := (PMF.uniformOfFintype _).bind fun i => ((simulators i).start count).map fun x => (x.1, x.2.1, ⟨i, x.2.2⟩)
  query s input := ((simulators s.1).query s.2 input).map fun x => (x.1, ⟨s.1, x.2⟩)
  batch s mode requests told := ((simulators s.1).batch s.2 mode requests told).map fun x => (x.1, x.2.1, ⟨s.1, x.2.2⟩)
  part s batch ask told := ((simulators s.1).part s.2 batch ask told).map fun x => (x.1, ⟨s.1, x.2⟩)
theorem drawn_real (h scheduler adversary count) : ((drawnService services).world.experiment scheduler adversary count).run h =
    (PMF.uniformOfFintype _).bind fun i => ((services i).world.experiment scheduler adversary count).run h := by
  have map {α β : Type} (x : RandomizedOracleAlgorithm α) (f : α → β) : (x.bind fun a => .done (f a)).run h = (x.run h).map f := FlashProve.Wrap.rb ..
  simp only [World.experiment_at]
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun i => Links.bm (map ..) fun s => ?_))
  refine Links.steps_map ((services i).world.at h) ((drawnService services).world.at h) (⟨i, ·⟩) rfl (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun σ b => ?_) (fun _ _ _ => map ..) _ _ _ _ _
  refine (FlashProve.Wrap.rb ..).trans (Eq.trans ?_ (congrArg (PMF.map _) (FlashProve.Wrap.rb ..)).symm)
  rw [PMF.map_bind]
  exact Links.bm (map ..) fun _ => Eq.symm (PMF.pure_map ..)
theorem drawn_ideal (leak scheduler adversary count) : ((drawnSimulator simulators).world leak count).experiment scheduler adversary count =
    (PMF.uniformOfFintype _).bind fun i => ((simulators i).world leak count).experiment scheduler adversary count := by
  refine (PMF.bind_map ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun i => (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun s => ?_)) (PMF.bind_map ..).symm))))
  refine Links.steps_map ((simulators i).world leak count) ((drawnSimulator simulators).world leak count) (fun σ => (⟨i, σ.1⟩, σ.2)) rfl (fun _ _ => (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))) (fun σ b => ?_) (fun σ k a => ?_) _ _ _ _ (s.2.2, [])
  · refine Eq.trans (congrArg (PMF.bind (leak b)) (funext fun l => ?_)) (Eq.symm (PMF.map_bind ..))
    refine Eq.trans ?_ (Eq.symm (PMF.map_bind ..))
    exact Links.bm rfl fun _ => Eq.symm (PMF.pure_map ..)
  · simp only [ServiceSimulator.world]
    cases σ.2[k]?
    exacts [Eq.symm (PMF.pure_map ..), (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))]
variable {services simulators} {limits : Limits I.Mode}
theorem drawn_holds {property} (each : ∀ i, HoldsInEveryRun (services i) limits property) : HoldsInEveryRun (drawnService services) limits property := fun run h view seen =>
  let ⟨i, _, m⟩ := (PMF.mem_support_bind_iff ..).1 (drawn_real services h .. ▸ seen); each i run h view m
theorem drawn_hides {leak e} (each : ∀ i, ZeroKnowledgeBy (simulators i) (services i) leak limits e) : ZeroKnowledgeBy (drawnSimulator simulators) (drawnService services) leak limits e := fun run => by
  let u := PMF.uniformOfFintype (Fin (n + 1))
  have mean {a b : Fin (n + 1) → ℝ≥0∞} (h : ∀ i, a i - b i ≤ e) : ∑ i, u i * a i - ∑ i, u i * b i ≤ e := by
    refine tsub_le_iff_right.2 ((Finset.sum_le_sum fun i _ => mul_le_mul_right (tsub_le_iff_right.1 (h i)) _).trans_eq ?_)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← tsum_fintype (L := SummationFilter.unconditional _) u, PMF.tsum_coe, one_mul]
  have ideal (E) : eventProbability (((drawnSimulator simulators).world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount) E =
      ∑ i, u i * eventProbability (((simulators i).world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount) E := by
    rw [drawn_ideal, eventProbability, PMF.toOuterMeasure_bind_apply, tsum_fintype]; rfl
  have real (E) : Prob ((drawnService services).world.experiment run.scheduler run.adversary run.batchCount) E =
      ∑ i, u i * Prob ((services i).world.experiment run.scheduler run.adversary run.batchCount) E := by
    simp only [Prob, drawn_real, ← lintegral_const_mul _ (FlashProve.Proof.measurable_run ..)]
    rw [← lintegral_finsetSum _ fun _ _ => (FlashProve.Proof.measurable_run ..).const_mul _]
    exact lintegral_congr fun h => by rw [eventProbability, PMF.toOuterMeasure_bind_apply, tsum_fintype]; rfl
  refine ⟨iSup_le fun E => ?_, (ideal _).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (each i run).2)⟩
  have k i := max_le_iff.1 ((le_iSup _ E).trans (each i run).1)
  rw [real, ideal]
  exact max_le (mean fun i => (k i).1) (mean fun i => (k i).2)
theorem drawn_asks {a b c} (each : ∀ i, (services i).AsksAtMost a b c) : (drawnService services).AsksAtMost a b c := by
  choose R x y z using each
  have few {α β : Type} {u : RandomizedOracleAlgorithm α} {f : α → β} {m} (h : u.QueryBound m) : (u.bind fun a => .done (f a)).QueryBound m := Nat.zero_add m ▸ QueryBound.bind' (n := 0) (fun _ => by exact trivial) _ h
  have all {α β : Type} {f : α → β} {P : β → Prop} (u : RandomizedOracleAlgorithm α) (h : u.Always fun a => P (f a)) : (u.bind fun a => .done (f a)).Always P := by
    induction u with
    | done => exact h
    | query _ _ ih | sample _ _ ih => exact fun d => ih d (h d)
  exact ⟨fun s => R s.1 s.2, fun i => few (x i), fun i => all _ (y i), fun s r => ⟨fun m q => ⟨few ((z _ _ r).1 m q).1, all _ ((z _ _ r).1 m q).2⟩, fun k q => ⟨few ((z _ _ r).2 k q).1, all _ ((z _ _ r).2 k q).2⟩⟩⟩
end KL
