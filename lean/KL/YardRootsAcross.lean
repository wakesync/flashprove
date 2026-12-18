-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardRootsAcross.lean: with roots and bonds too, the honest provers write what their shadows write, and what holds of the duo holds of the provers and the stand-in's simulator. After KL/YardFleet and FinalJoinHides. -/
import KL.YardRoots
import KL.FinalJoinHides
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace KL.Camp
open FlashProve FlashProve.Compiler VerifiableInference Ride Counted Star Kits Keys Function
variable {p : ℕ} [Big p] {B : Camp p} {admits : B.Admits} {w b n start : ℕ} {g ε : ℝ≥0∞} (r : ∀ i, (B.C i).Steady w b n g ε) (firm : B.Firm w start ε)
include r firm
theorem Lends.step (lends : B.Lends) {x : (B.shade admits).Secrets} (met : ∀ i m l, admits i m l → (B.C i).Met (B.mix i (x.1, x.2 (B.ward i))) m l) (h) :
    let P (i) (y : ((B.shade admits).keys i).Kept) := B.model.store.Fit x.1 y.2.1.1.1 (y.2.1.2.data 1) ∧ (B.guard (B.ward i)).store.Fit (x.2 _) (y.2.2 0).1.1 ((y.2.2 0).2.data 1)
    ∀ (σ : ((B.shade admits).service x).State) m l, (B.shade admits).takes m l → σ.All P → (((B.real admits).service x).batch σ m l).run h = (((B.shade admits).service x).batch σ m l).run h ∧ ∀ y ∈ ((((B.shade admits).service x).batch σ m l).run h).support, y.2.2.All P := by
  intro P σ m l ok z
  refine ⟨?_, fun _ u => ?_⟩
  swap
  · obtain ⟨y, v, rfl⟩ := mem_map_run u; refine z.turn (fun i link μ ν y m => ?_) _ _ _ _ _ y v
    obtain ⟨a, u, m⟩ := mem_bind m; obtain ⟨b, v, m⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run m
    exact ⟨firm.1.1.made firm.1.2 link _ μ a u, (firm.2 _).1.made (firm.2 _).2 link _ ν b v⟩
  have one i m (ok : admits i m l) y bitChecks (z : P i y) : ((((B.real admits).keys i).service ((B.real admits).at' x i)).batch (y, bitChecks) ⟨0, m⟩ l).run h = ((((B.shade admits).keys i).service ((B.shade admits).at' x i)).batch (y, bitChecks) ⟨0, m⟩ l).run h := by
    have fit := lends.index i (x.1, x.2 _) (y.2.1.1.1, (y.2.2 0).1.1) y.1 _ _ z.1 z.2
    refine (Ride.run_bind ..).trans ((congrArg (PMF.bind _) (funext fun t => (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((Ride.run_step ..).trans ((congrArg PMF.pure ?_).trans (Ride.run_step ..).symm))).trans (Ride.run_bind ..).symm))).trans (Ride.run_bind ..).symm)
    exact Keys.proveOn_twin (((B.shade admits).keys i).prover ((B.shade admits).at' x i) y ⟨0, m⟩ t (Desk.texts l)) (tries := (((B.real admits).keys i).prover ((B.real admits).at' x i) y ⟨0, m⟩ t (Desk.texts l)).attempts) h fun _ _ _ =>
      Keys.write_twin (fun c => ⟨by rfl, ((r i).near.same m _ _ t.1 l _ _ _ c (met _ _ _ ok) fit).salted _⟩) h ..
  have e (f) : Yard.Ground.turn (Y := B.real admits) σ x (fun _ => []) (fun _ => List.length) () f m = Yard.Ground.turn (Y := B.shade admits) σ x (fun _ => []) (fun _ => List.length) () f m := by
    delta Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6; rfl
  refine (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((congrArg _ (e _)).trans (Yard.Ground.turn_congr (Y := B.shade admits) σ _ _ _ m ?_))).trans (Ride.run_bind ..).symm)
  rintro i m rfl ⟨_, y, own⟩ s; exact (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (one i m ok y own (z i _ s))).trans (Ride.run_bind ..).symm)
theorem Lends.sameRooted (lends : B.Lends) {x : (B.shade admits).Secrets} (met : ∀ i m l, admits i m l → (B.C i).Met (B.mix i (x.1, x.2 (B.ward i))) m l) {R : (B.shade admits).Roots} (s : R.Secrets) {q a n'}
    (run : Run R.face ⟨(B.shade admits).takes, n', q, a⟩) (h) : ((Yard.Roots.service (Y := B.real admits) (R := { R with }) { s with } x).world.experiment run.scheduler run.adversary run.batchCount).run h =
      ((Yard.Roots.service s x).world.experiment run.scheduler run.adversary run.batchCount).run h := by
  have k := lends.step r firm met h
  refine Keys.alike (Yard.Roots.service s x) run h (Yard.Roots.service (Y := B.real admits) (R := { R with }) { s with } x).batch (fun σ => σ.1.All _) (fun _ m => ?_)
    (fun σ m l ok z => ⟨(Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (k σ.1 m l ok z).1).trans (Ride.run_bind ..).symm), fun _ u => ?_⟩) fun σ _ _ z _ u => ?_
  · obtain ⟨_, u, m⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run m; obtain ⟨y, u', rfl⟩ := mem_map_run u; obtain ⟨_, -, e⟩ := mem_map_run u'; rw [e]; exact fun _ => nofun
  · obtain ⟨y, v, u⟩ := mem_bind u; obtain ⟨_, -, rfl⟩ := mem_map_run u; exact (k σ.1 m l ok z).2 y v
  · obtain ⟨_, v, rfl⟩ := mem_map_run u; obtain rfl := Proof.mem_done v; exact z
omit r firm
theorem rooted_real (a a' : B.Admits) (x) {R : (B.real a).Roots} (s : R.Secrets) : Yard.Roots.service s x = Yard.Roots.service (Y := B.real a') (R := { R with }) { s with } x := by
  delta Yard.Roots.service Yard.service Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6 Yard.Ground.turn._sparseCasesOn_3; rfl
variable {O : B.Other} {x : O.Root × ∀ g, O.Safe g}
attribute [local irreducible] ZeroKnowledgeBy in
/-- As Other.simulated. The service S and the program P are those of the duo, read on the provers' and the stand-in's yards. -/
theorem Other.simulatedRooted (r : ∀ i, ((taking O).C i).Steady w b n g ε) (firm : (taking O).Firm w start ε) (lends : (taking O).Lends) (met : ∀ i m l, admits i m l → ((taking O).C i).Met (O.mix i (x.1, x.2 _)) m l) {t q a e}
    {R : (O.duo x admits).Roots} (s s' : R.Secrets) : let Y := O.duo x admits; let y : Y.Secrets := (true, fun _ => true)
    Star.Below (Yard.Roots.service s y).world ((Yard.Roots.program s' Y.blank).world (Y.tells y)) ⟨Y.takes, t, q, a⟩ e →
      ZeroKnowledgeBy (I := R.face) (ServiceSimulator.extend (I := R.face) (Star.Program.simulator (Yard.Roots.program s' Y.blank)) (Star.same _).remembering)
        (Yard.Roots.service (Y := (taking O).real fun _ _ _ => True) (R := { R with }) { s with } x) (fun b => PMF.pure (Y.tells y b)) ⟨Y.takes, t, q, a⟩ e := by
  intro Y y k
  let S : Service R.face := Yard.Roots.service (Y := (taking O).real fun _ _ _ => True) (R := { R with }) { s with } x
  have same (run : Run R.face ⟨Y.takes, t, q, a⟩) h : (S.world.experiment run.scheduler run.adversary run.batchCount).run h = ((Yard.Roots.service s y).world.experiment run.scheduler run.adversary run.batchCount).run h := by
    have by' {I : Interface} {l l'} {S S' T T' : Service I} (e : l = l') (c : S = S') (d : T = T') (z : ∀ run : Run I ⟨l', t, q, a⟩, (S'.world.experiment run.scheduler run.adversary run.batchCount).run h = (T'.world.experiment run.scheduler run.adversary run.batchCount).run h)
        (run : Run I ⟨l, t, q, a⟩) : (S.world.experiment run.scheduler run.adversary run.batchCount).run h = (T.world.experiment run.scheduler run.adversary run.batchCount).run h := by subst_vars; exact z run
    refine by' (I := R.face) (O.tells_eq x admits).2 (rooted_real (B := taking O) _ admits x _) ?_ (fun run => Lends.sameRooted (B := taking O) r firm lends met (R := { R with }) { s with } run h) run
    delta Yard.Roots.service Yard.service Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6 Yard.Ground.turn._sparseCasesOn_3; rfl
  have k' : Star.Below S.world ((Yard.Roots.program s' Y.blank).world (Y.tells y)) ⟨Y.takes, t, q, a⟩ e := fun run E => le_of_eq_of_le (congrArg (MeasureTheory.lintegral _) (funext fun h => congrArg (eventProbability · E) (same run h))) (k run E)
  exact Star.remembered fun run => Star.Program.lazy _ _ run ▸ k'.near run
theorem Other.program_rooted (a : B.Admits) {R : (O.duo x admits).Roots} (s : R.Secrets) : Yard.Roots.program s (O.duo x admits).blank = Yard.Roots.program (Y := B.shade a) (R := { R with }) { s with } (B.shade a).blank := by
  delta Yard.Roots.program Yard.program; delta Keys.opening Keys.fitting; delta Drafter.fit; delta Drafter.fit.match_1 Keys.opening.match_1 Yard.program.match_1 Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6 Yard.Ground.turn._sparseCasesOn_3; rfl
end KL.Camp
