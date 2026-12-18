-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AheadPicked.lean: indexes that are made after the pick of a service by its own IDs. No protocol is named. -/
import KL.Ahead
import KL.JointChosen
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ahead
open VerifiableInference Prob Function Counted Star Kits Joint
open Ride hiding run_map Mark
local notation "RA" => RandomizedOracleAlgorithm
local notation "DA" => DeterministicOracleAlgorithm
variable {X Report A B W Y Ω : Type} {Mode Files : X → Type}
local notation "J" => ownFace (Sigma Mode) (Sigma Files) Report
/-- The chosen one alone, from this start. -/
def solo (x : X) (s : Service (ownFace (Mode x) (Files x) Report)) (a : RA (Commitment × Files x × s.State)) : Service J where
  State := List Bool × s.State
  start := a.bind fun y => .done (y.1, ⟨x, y.2.1⟩, [], y.2.2)
  batch σ m l := (gate x m).elim (.done (none, fun _ => none, σ.1 ++ [false], σ.2)) fun u => (s.batch σ.2 u l).bind fun z => .done (z.1, z.2.1, σ.1 ++ [true], z.2.2)
  part σ t y := (placed σ.1 t).elim (.done (none, σ)) fun i => (s.part σ.2 i y).bind fun z => .done (z.1, σ.1, z.2)
variable (s : ∀ x, List Mark → Service (ownFace (Mode x) (Files x) Report)) (a : ∀ x m, Ω → RA (Commitment × Files x × (s x m).State)) (jobs : X → List (Job W)) (made : X → List (W × Mark) → Y) (draw : RA Ω) (ids : Ω → DA X) (pick : X → X)
/-- **The service** draws, finds the IDs, makes the indexes of the one that they pick, shows them, and starts it at their IDs and samples. -/
def picked : Service ((J).also Y) := service (jobs ∘ pick) (made ∘ pick) draw ids fun ω d m => solo (pick d) (s _ m) (a _ m ω)

/-! ## Proofs -/

theorem solo_run {t : ∀ x, Service (ownFace (Mode x) (Files x) Report)} (x u h sched D n) : ((solo x (t x) u).world.experiment sched D n).run h = ((chosen t (seated _ x u)).world.experiment sched D n).run h := by
  simp only [World.experiment_at]
  simp only [World.experiment, World.at, Service.world, solo, chosen, seated, bind, pure, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  refine congrArg _ (funext fun y => Eq.symm ?_)
  refine Links.steps_map ((solo x (t x) u).world.at h) ((chosen t (seated _ x u)).world.at h) (⟨x, ·⟩) rfl (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun σ b => ?_) (fun σ i y => ?_) _ _ _ _ ([], y.2.2) <;>
    simp only [World.at, Service.world, solo, chosen, Seat.turn, Seat.ask, bind, pure]
  · cases gate x b.mode; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, Ride.run_map, PMF.map_comp]; rfl
  · cases placed σ.1 i; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, Ride.run_map, PMF.map_comp]; rfl
theorem picking_run {t : ∀ x, Service (ownFace (Mode x) (Files x) Report)} {u : ∀ x, Ω → _} (h sched D n) : ((chosen t (picking _ draw ids pick u)).world.experiment sched D n).run h =
    (draw.bind fun ω => (ids ω).asExperimentStep.bind fun d => (solo (pick d) (t _) (u _ ω)).world.experiment sched D n).run h := by
  simp only [Ride.run_bind, solo_run]
  simp only [World.experiment, Service.world, chosen, picking, bind, Ride.run_bind, PMF.bind_bind]
  exact congrArg _ (funext fun ω => congrArg _ (funext fun d => congrArg _ (funext fun y => congrArg (RandomizedOracleAlgorithm.run h) (Kits.steps_start (chosen t (seated _ (pick d) (u _ ω))).world ..))))
variable {s a jobs made draw ids pick} {read : ∀ x, Files x → X} {admits : ∀ x, Mode x → List ClientRequest → Prop} {b q p : ℕ}
theorem picked_holds {Q : ∀ x, List Mark → Hash → _ → Prop} (k : ∀ x m, HoldsInEveryRun (s x m) ⟨admits x, b, q, p⟩ (Q x m)) (start : ∀ x m h, (s x m).start.run h = (draw.bind (a x m)).run h)
    (shows : ∀ h x m, ∀ ω ∈ (draw.run h).support, ∀ y ∈ ((a x m ω).run h).support, read x y.2.1 = (ids ω).evaluate h) : HoldsInEveryRun (picked s a jobs made draw ids pick) ⟨fun m => admits m.1 m.2, b, q, p⟩
    fun h v => let x := v.published.1.1; let r := ((jobs x).mapM Job.run).evaluate h; (x = pick (read _ v.published.1.2) ∧ Q x (r.map (·.2)) h (Joint.within _ v.published.1.2 v.without)) ∧ v.published.2 = made x r := fun run h v m => by
  rw [picked, service, behind_real] at m
  simp only [Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind] at m
  obtain ⟨ω, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  let G x := (((jobs x).mapM Job.run).evaluate h).map (·.2); let x := pick ((ids ω).evaluate h)
  have one : HoldsInEveryRun (solo x (s x (G x)) (a x (G x) ω)) ⟨fun m => admits m.1 m.2, b, q, p⟩ fun h' v => h' = h → v.published.1 = pick (read _ v.published.2) ∧ Q _ (G v.published.1) h (Joint.within _ v.published.2 v) := by
    rintro run _ v m rfl
    refine Joint.picked_holds (s := fun x => s x (G x)) (fun x => k x (G x)) (fun x => start x (G x)) (fun h x => shows h x (G x)) run _ v ?_
    rw [picking_run]; exact into_bind u (by rw [Ride.run_bind, Ride.run_step, PMF.pure_bind]; exact m)
  have both := holds_also (more := fun _ => .done (made x (((jobs x).mapM Job.run).evaluate h))) (Q := fun _ _ (y : Sigma Files × Y) => y.1.1 = x ∧ y.2 = made x (((jobs x).mapM Job.run).evaluate h)) one (fun h y m => by
    obtain ⟨_, u, v⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run u; cases (PMF.mem_support_pure_iff ..).1 v; exact ⟨rfl, rfl⟩) run h v m
  exact ⟨both.1 rfl, by rw [both.2.2, both.2.1]⟩
variable (s a jobs draw ids) in
structure Meek (n g c s₀ t : ℕ) : Prop where
  indexes : ∀ x, (jobs x).length ≤ n ∧ ((jobs x).map (·.frame)).Nodup ∧ ∀ y ∈ jobs x, y.Good g
  quiet : draw.QueryBound 0
  picks : ∀ ω, (ids ω).asExperimentStep.QueryBound c ∧ ∀ h ok, Shy h ok → Only h ok (ids ω)
  timid : ∀ x m, Timid (s x m) ∧ ∀ ω h ok, Shy h ok → Avoids h ok (a x m ω)
  few : ∀ x m, (∀ ω, (a x m ω).QueryBound s₀) ∧ ∀ σ, (∀ u l, ((s x m).batch σ u l).QueryBound t) ∧ ∀ i y, ((s x m).part σ i y).QueryBound 0
variable {n g c s₀ t : ℕ}
/-- **Zero knowledge at the picked one's own indexes**, from that of the pick at all fixed IDs and samples. -/
theorem picked_hides (meek : Meek s a jobs draw ids n g c s₀ t) (small : n ≤ 2 ^ 100) (shows : ∀ h x m, ∀ ω ∈ (lawOf draw).support, ∀ y ∈ ((a x m ω).run h).support, read x y.2.1 = (ids ω).evaluate h) {sim : (X → List Mark) → ServiceSimulator J A B} {leak ε} {limits : Limits (J).Mode}
    (zk : ∀ m : X → List Mark, (chosen (fun x => s x (m x)) (picking _ draw ids pick fun x => a x (m x))).world.SimulatedBy (sim m) leak { limits with queries := limits.queries + (n * (g + 1) + 1) } ε) :
    ZeroKnowledgeBy (simulator (jobs ∘ pick) (made ∘ pick) (fun y : Sigma Files => read y.1 y.2) n fun L => sim fun x => marks L 0 (jobs x).length) (picked s a jobs made draw ids pick) leak limits (ε + error n g c s₀ t limits.queries limits.batches) := by
  obtain ⟨indexes, quiet, picks, timid, few⟩ := meek
  refine hides ⟨fun d => indexes _, quiet, picks, fun ω d m h ok u => ⟨((timid _ m).2 ω h ok u).map _, fun σ => ⟨fun v l => ?_, fun i y => ?_⟩⟩, fun ω d m => ⟨qb_done ((few _ m).1 ω) _, fun σ => ⟨fun v l => ?_, fun i y => ?_⟩⟩, fun h m ω w y v => ?_⟩ small fun L run => ?_
  · simp only [solo]; cases gate (pick d) v; exacts [trivial, ((((timid _ m).1 h ok u).2 _).1 ..).map _]
  · simp only [solo]; cases placed σ.1 i; exacts [trivial, ((((timid _ m).1 h ok u).2 _).2 ..).map _]
  · simp only [solo]; cases gate (pick d) v; exacts [trivial, qb_done (((few _ m).2 _).1 ..) _]
  · simp only [solo]; cases placed σ.1 i; exacts [trivial, qb_done (((few _ m).2 _).2 ..) _]
  · obtain ⟨z, u, rfl⟩ := mem_map_run v; exact shows h _ m ω w z u
  have := zk (fun x => marks L 0 (jobs x).length) run
  unfold VerifiableInference.Prob at this ⊢
  simp only [picking_run] at this
  simp only [fixed, behind_real, Ride.assoc]; exact this
theorem picked_asks (meek : Meek s a jobs draw ids n g c s₀ t) : (picked s a jobs made draw ids pick).AsksAtMost (c + n * (g + 4) + s₀) t 0 := by
  obtain ⟨indexes, quiet, picks, timid, few⟩ := meek
  have runs : ∀ l : List (Job W), (∀ y ∈ l, y.Good g) → (l.mapM Job.run).asExperimentStep.QueryBound (l.length * (g + 4)) := fun l good => by
    induction l with
    | nil => trivial
    | cons y l ih =>
      rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      refine Ride.qb_bind (q := l.length * (g + 4)) (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) (l.mapM Job.run) _ (ih fun z m => good z (.tail _ m))) y.run _ ?_
      exact Ride.qb_bind (q := 4) (fun _ => by intro _ _ _ _; trivial) y.grow _ (good y (.head _)).few
  refine ⟨fun _ => True, ?_, KL.always_true _, fun σ _ => ⟨fun v l => ⟨qb_done ?_ _, KL.always_true _⟩, fun i y => ⟨qb_done ?_ _, KL.always_true _⟩⟩⟩
  · refine qb_mono _ (ManyProofsKit.qb_bind (n := s₀) (ManyProofsKit.qb_bind (n := c + n * (g + 4)) quiet fun ω => ManyProofsKit.qb_bind (picks ω).1 fun d => qb_done (qb_mono _ (runs _ (indexes _).2.2) (Nat.mul_le_mul_right _ (indexes _).1)) _)
      fun z => qb_done (qb_done (qb_done ((few _ _).1 _) _) _) _) (by omega)
  · simp only [Service.also, solo]; cases gate _ v; exacts [trivial, qb_done (((few _ _).2 _).1 ..) _]
  · simp only [Service.also, solo]; cases placed _ i; exacts [trivial, qb_done (((few _ _).2 _).2 ..) _]
end FlashProve.Compiler.Ahead
