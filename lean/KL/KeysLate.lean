-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLate.lean: the safeguards are committed later, each at the first batch that names it. Views have the law that they have with all commitments at the start. -/
import KL.KeysModel
import KL.JointAll
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {V Report : Type} (K : Keys V Report)
instance (A : Store) : Nonempty A.Made := ⟨((A.draw.run fun _ => default).support_nonempty.some, fun _ => []), {}⟩
/-- The start posts the model alone. -/
abbrev lateFace : Interface := proofsOnly K.Mode Posted Report
abbrev Late : Type := List Bytes × K.model.Made × ∀ k, Option (K.guard k).Made
def beginLate (x : K.Secrets) : RA K.Late := (K.model.make K.trees K.leaves x.1).bind fun a => (drawString K.pieces).asExperimentStep.bind fun s => .done (s, a, fun _ => none)
def kept (x : K.Secrets) (y : K.Late) (k : Fin K.n) : RA (K.guard k).Made := (y.2.2 k).elim ((K.guard k).make K.trees K.leaves (x.2 k)) .done
/-- Safeguard k is made unless it is there. A batch reads no other, so anything stands in for them. -/
def called (x : K.Secrets) (y : K.Late) (k : Fin K.n) : RA (K.Kept × K.Late) := (K.kept x y k).bind fun g =>
  .done ((y.1, y.2.1, update (fun _ => Classical.arbitrary _) k g), y.1, y.2.1, update y.2.2 k (some g))
/-- **The service that commits to each safeguard at the first batch whose mode names it.** The batch's files show the commitment. -/
def lateService (x : K.Secrets) : Service K.lateFace where
  State := K.Late × List (ProofFiles × List Bytes × List Report)
  start := (K.beginLate x).bind fun y => .done (y.2.1.2.commitment, posted y.2.1.2, y, [])
  batch s m requests := (K.called x s.1 m.1).bind fun u => ((K.service x).batch (u.1, s.2) m requests).bind fun z => .done (z.1, z.2.1, u.2, z.2.2.2)
  part s batch _ := .done (s.2[batch]?, s)
def lateProgram (z : K.Secrets) : Program K.lateFace (List Bool × List ℕ) (List Report) where
  State := K.Late × K.Drafts
  laid σ := σ.2.1
  start := (K.beginLate z).bind fun y => .done (y.2.1.2.commitment, posted y.2.1.2, y, fun _ => none, [])
  batch σ m requests told := (K.called z σ.1 m.1).bind fun u => ((K.program z).batch (u.1, σ.2) m requests told).bind fun v => .done (v.1, v.2.1, u.2, v.2.2.2)
  part σ t _ reports := (K.opening σ.2 t reports).bind fun u => .done (u.1, σ.1, u.2)
abbrev lateSimulator := (K.lateProgram K.blank).simulator

/-! ## A draw that nobody has read may be made at the start -/
/-- A step and then the missing draws are the missing draws and then a step. -/
def Completes {A S S' : Type} (Φ : S' → PMF S) (s : S') (a : PMF (A × S')) (b : S → PMF (A × S)) : Prop := (a.bind fun r => (Φ r.2).map (r.1, ·)) = (Φ s).bind b
theorem Completes.bind {A S S' B : Type} {Φ : S' → PMF S} {s} {a : PMF (A × S')} {b} (m : Completes Φ s a b) {f : _ → PMF B} {g : A × S → PMF B} (k : ∀ r, f r = (Φ r.2).bind fun t => g (r.1, t)) :
    a.bind f = (Φ s).bind fun t => (b t).bind g := by
  rw [← PMF.bind_bind, ← m, PMF.bind_bind]; exact congrArg _ (funext fun r => (k r).trans (PMF.bind_map ..).symm)
theorem completed_steps {J : Interface} {W W' : World PMF J} {Φ : W'.State → PMF W.State} (draw : ∀ b, W'.draw b = W.draw b) (query : ∀ s y, Completes Φ s (W'.query s y) (W.query · y))
    (batch : ∀ s b, Completes Φ s (W'.batch s b) (W.batch · b)) (part : ∀ s t x, Completes Φ s (W'.part s t x) (W.part · t x)) {sched} :
    ∀ (D : Adversary J) n v s, W'.steps sched D n v s = (Φ s).bind (W.steps sched D n v)
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => (PMF.bind_const ..).symm
  | .query x next, _, _, _ => (query _ x).bind fun r => completed_steps draw query batch part (next r.1) _ _ _
  | .sample _ next, _, _, _ => by
    refine .trans ?_ (PMF.bind_comm ..)
    simp only [World.steps, draw]; exact congrArg (PMF.bind _) (funext fun i => completed_steps draw query batch part (next i) _ _ _)
  | .nextBatch next, n + 1, v, _ => by
    show _ = (Φ _).bind fun t => W.steps sched (.nextBatch next) (n + 1) v t
    simp only [World.steps]
    cases sched v; · exact (PMF.bind_const ..).symm
    exact (batch _ _).bind fun r => completed_steps draw query batch part (next r.1) _ _ _
  | .askPart t x next, _, _, _ => (part _ t x).bind fun r => completed_steps draw query batch part (next r.1) _ _ _
variable {K} {h : Hash} (z : K.Secrets)
def fill (h : Hash) (y : K.Late) : PMF K.Kept := ((each (K.kept z y)).run h).map fun g => (y.1, y.2.1, g)
section
variable {A R S S' : Type} (put : K.Kept → R → S) (put' : K.Late → R → S') {Φ : S' → PMF S} (e : ∀ y r, Φ (put' y r) = (fill z h y).map (put · r)) (y : K.Late) (r : R)
include e
theorem completes_blind (ν : PMF (A × R)) {a b} (u : a = ν.map fun q => (q.1, put' y q.2)) (v : ∀ κ, b (put κ r) = ν.map fun q => (q.1, put κ q.2)) : Completes Φ (put' y r) a b := by
  simp only [Completes, u, e, PMF.bind_map, comp_def, v, PMF.map_comp]
  exact PMF.bind_comm ..
theorem completes_called (k) (ν : K.Kept → PMF (A × R)) {a b} (u : a = ((K.called z y k).run h).bind fun c => (ν c.1).map fun q => (q.1, put' c.2 q.2)) (v : ∀ κ, b (put κ r) = (ν κ).map fun q => (q.1, put κ q.2))
    (only : ∀ g g' : ∀ j, (K.guard j).Made, g k = g' k → ν (y.1, y.2.1, g) = ν (y.1, y.2.1, g')) : Completes Φ (put' y r) a b := by
  have one g : (each (K.kept z (y.1, y.2.1, update y.2.2 k (some g)))).run h = ((each (K.kept z y)).run h).map (update · k g) :=
    (each_first (g := K.kept z y) k fun i n => by simp only [kept, update_of_ne n]).trans (by simp only [kept, update_self, Option.elim]; exact PMF.pure_bind ..)
  simp only [Completes, u, called, run_map, e, fill, one, PMF.bind_map, comp_def, v, PMF.map_comp, PMF.bind_bind]
  conv_rhs => rw [each_first (g := K.kept z y) k fun _ _ => rfl]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def]
  refine congrArg _ (funext fun g => (PMF.bind_comm ..).trans (congrArg _ (funext fun o => ?_)))
  rw [only (update o k g) (update (fun _ => Classical.arbitrary _) k g) (by simp)]; rfl
end
theorem begin_fill : (K.begin z).run h = ((K.beginLate z).run h).bind (fill z h) := by
  simp only [begin, beginLate, Ride.run_bind, run_step, PMF.pure_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run]; rfl
theorem completed {W W' : World RA K.lateFace} {R : Type} (put : K.Kept → R → W.State) (put' : K.Late → R → W'.State) (Φ : W'.State → PMF W.State) (r : R) (e : ∀ y r, Φ (put' y r) = (fill z h y).map (put · r))
    (draw : ∀ b, W'.draw b = W.draw b) (start : W.start.run h = ((K.begin z).run h).map fun y => (y.shown.1, y.shown.2.1, put y r))
    (start' : W'.start.run h = ((K.beginLate z).run h).map fun y => (y.2.1.2.commitment, posted y.2.1.2, put' y r))
    (query : ∀ s y, Completes Φ s ((W'.query s y).run h) fun t => (W.query t y).run h) (batch : ∀ s b, Completes Φ s ((W'.batch s b).run h) fun t => (W.batch t b).run h)
    (part : ∀ s i x, Completes Φ s ((W'.part s i x).run h) fun t => (W.part t i x).run h) (sched D n) : (W'.experiment sched D n).run h = (W.experiment sched D n).run h := by
  simp only [World.experiment_at]
  show (W'.start.run h).bind _ = (W.start.run h).bind _
  rw [start, start', begin_fill, PMF.bind_map, PMF.bind_map, PMF.bind_bind]
  refine congrArg _ (funext fun y => (completed_steps (W := W.at h) (W' := W'.at h) (Φ := Φ) (fun b => by simp only [World.at, draw]) query batch part ..).trans ?_)
  exact (congrArg (PMF.bind · _) (e y r)).trans (by simp only [fill, PMF.map_comp, PMF.bind_map]; rfl)
/-- **At every hash function the late service shows what the service shows, but for the posts.** -/
theorem lateService_at (sched D n) : ((K.lateService z).world.experiment sched D n).run h = ((Joint.posting Prod.fst (K.service z).world).experiment sched D n).run h := by
  refine completed z (W := Joint.posting Prod.fst (K.service z).world) (W' := (K.lateService z).world) (·, ·) (·, ·) (fun s => (fill z h s.1).map (·, s.2)) [] (fun _ _ => rfl) (fun _ => rfl)
    ((run_map ..).trans ((congrArg _ (run_map ..)).trans (PMF.map_comp ..))) (run_map ..) (fun s y => ?_) (fun s b => ?_) (fun s i x => ?_) sched D n
  · exact completes_blind z (·, ·) (·, ·) (fun _ _ => rfl) s.1 s.2 (.pure (h y, s.2)) (by rw [PMF.pure_map]; rfl) fun _ => by rw [PMF.pure_map]; rfl
  · refine completes_called z (·, ·) (·, ·) (fun _ _ => rfl) s.1 s.2 b.mode.1 (fun κ => (((K.service z).world.batch (κ, s.2) b).run h).map fun q => (q.1, q.2.2)) ?_ (fun κ => ?_) fun g g' e => ?_
    · simp only [Service.world, lateService, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    · simp only [Service.world, service, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    · simp only [Service.world, service, prover, e, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  · exact completes_blind z (·, ·) (·, ·) (fun _ _ => rfl) s.1 s.2 (.pure (s.2[i]?, s.2)) (by rw [PMF.pure_map]; rfl) fun _ => by rw [PMF.pure_map]; rfl
theorem lateProgram_at (told sched D n) : (((K.lateProgram z).world told).experiment sched D n).run h = ((Joint.posting Prod.fst ((K.program z).world told)).experiment sched D n).run h := by
  let put (κ : K.Kept) (r : K.Drafts × List (List Report)) := ((κ, r.1), r.2); let put' (κ : K.Late) (r : K.Drafts × List (List Report)) := ((κ, r.1), r.2)
  refine completed z (W := Joint.posting Prod.fst ((K.program z).world told)) (W' := (K.lateProgram z).world told) put put' (fun s => (fill z h s.1.1).map (put · (s.1.2, s.2))) ((fun _ => none, []), []) (fun _ _ => rfl) (fun _ => rfl)
    ((run_map ..).trans ((congrArg _ ((run_map ..).trans ((congrArg _ (run_map ..)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..))) ((run_map ..).trans ((congrArg _ (run_map ..)).trans (PMF.map_comp ..)))
    (fun s y => ?_) (fun s b => ?_) (fun s i x => ?_) sched D n
  · exact completes_blind z put put' (fun _ _ => rfl) s.1.1 (s.1.2, s.2) (.pure ((s.1.2.1 y).getD (h y), s.1.2, s.2)) (by rw [PMF.pure_map]; exact run_ask ..) fun _ => by rw [PMF.pure_map]; exact run_ask ..
  · refine completes_called z put put' (fun _ _ => rfl) s.1.1 (s.1.2, s.2) b.mode.1 (fun κ => ((((K.program z).world told).batch ((κ, s.1.2), s.2) b).run h).map fun q => (q.1, q.2.1.2, q.2.2)) ?_ (fun κ => ?_) fun g g' e => ?_
    · simp only [Star.Layer.world, Program.layer, lateProgram, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    · simp only [Star.Layer.world, Program.layer, program, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    · simp only [Star.Layer.world, Program.layer, program, draft, prover, e, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  · refine completes_blind z put put' (fun _ _ => rfl) s.1.1 (s.1.2, s.2) (s.2[i]?.elim (.pure (none, s.1.2, s.2)) fun l => ((K.opening s.1.2 i l).run h).map fun q => (q.1, q.2, s.2)) ?_ fun κ => ?_ <;>
      simp only [Star.Layer.world, Program.layer, program, lateProgram, put, put'] <;> cases s.2[i]? <;>
      simp only [Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_comp, PMF.pure_map] <;> rfl
variable {limits : Limits K.Mode} {ε : ℝ≥0∞}
theorem holds_late {P} (k : HoldsInEveryRun (K.service z) limits P) : HoldsInEveryRun (K.lateService z) limits fun h v => ∃ posts, P h { v with published := (v.published, posts) } := fun run h v m => by
  obtain ⟨u, rfl, a⟩ := Joint.holds_showing (X := Posted) Prod.fst k run h v (by rw [lateService_at] at m; exact m)
  exact ⟨u.published.2, a⟩
theorem same_law {α : Type} {a b : RA α} (e : ∀ h, a.run h = b.run h) : VerifiableInference.Prob a = VerifiableInference.Prob b := funext fun _ => MeasureTheory.lintegral_congr fun h => by rw [e]
theorem late_simulated {A B} {X : ServiceSimulator K.lateFace A B} {leak} (k : (Joint.posting Prod.fst (K.service z).world).SimulatedBy X leak limits ε) : (K.lateService z).world.SimulatedBy X leak limits ε := fun run =>
  (same_law fun _ => lateService_at z ..) ▸ k run
theorem simulated_late {W : World RA K.face} {told : Batch K.Mode → _} (k : W.SimulatedBy K.simulator (fun b => PMF.pure (told b)) limits ε) : (Joint.posting Prod.fst W).SimulatedBy K.lateSimulator (fun b => PMF.pure (told b)) limits ε := fun run => by
  have near : W.Near ((K.program K.blank).world told) limits ε := fun run => by rw [Program.lazy]; exact k run
  rw [← Program.lazy, same_law fun _ => lateProgram_at K.blank .., Joint.posting_eq, Joint.posting_eq]
  exact distance_le fun E => by simpa only [VerifiableInference.Prob, run_map, eventProbability, PMF.toOuterMeasure_map_apply] using Joint.Near.below near (Joint.inner Prod.fst run) (Joint.posted Prod.fst ⁻¹' E)
end FlashProve.Compiler.Keys
