-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Installations
import Proofs.Core.SharedPlays
import Proofs.Extra.LiftRing
import Proofs.Own.Installations

open scoped Proofs.Conditions

/-! Simulators for installations after given answers: from seats to the page's services. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical

namespace KL.Indexes
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference HashCore.F128
theorem runs_few {W g} : ∀ l : List (Ahead.Job W), (∀ J ∈ l, J.Good g) → (l.mapM Ahead.Job.run).asExperimentStep.QueryBound (l.length * (g + 4))
  | [], _ => trivial
  | J :: l, good => by
    erw [List.mapM_cons, Ride.step_bind, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine ManyProofsKit.qb_bind ?_ fun _ => by erw [Ride.step_bind]; exact qb_done (runs_few l fun J m => good J (.tail _ m)) _
    erw [Ahead.Job.run, Ride.step_bind]
    exact ManyProofsKit.qb_bind (good J (.head _)).few fun _ _ _ _ _ => trivial
variable {κ : Type} [Fintype κ] {r : ℕ} {seat : κ → Final.Chair} {search : Fin r → System p128 × Bytes}
theorem ofSeats_making (h) : (ofSeats seat search).making.evaluate h = (ofSeats seat search).made h := (making_eq _).trans (funext fun i => by
  unfold made madeOf; split; swap; · rfl
  rw [spread_run (l := (ofSeats seat search).jobs) (List.mem_map_of_mem (List.mem_filter.2 ⟨Finset.mem_toList.2 (Finset.mem_univ _), ‹_›⟩)), System.indexer_eq]; rfl)
theorem making_few {ι} {N : Indexes p128 ι} (few : N.all.length ≤ 128) (formed : ∀ i, N.has i → (N.system i).FormedOnce) : N.making.asExperimentStep.QueryBound (2 ^ 48) := by
  have long : N.jobs.dedup.length ≤ 128 := (List.dedup_sublist _).length_le.trans ((List.length_map _).trans_le ((List.length_filter_le ..).trans few))
  erw [making, Ride.step_bind]
  refine Ride.qb_mono _ (qb_done (runs_few (g := 41 * 2 ^ 35) _ fun J m => ?_) _) ((Nat.mul_le_mul_right _ long).trans (by norm_num))
  obtain ⟨i, a, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m)
  exact (formed i (List.mem_filter.1 a).2).good _
end KL.Indexes

namespace KL.Final.HallBy
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Proofs.Joint (taggedTells hall_tells)
open scoped Proofs.Blind.Kernel
variable {G : FloorBy} {J : HallBy G} {O : J.Other} {standIn : J.Secrets} {x : (J.redo O).Secrets}
theorem close_congr {I : Interface} {A B l} {sim : ServiceSimulator I A B} {s leak leak' limits ε} (e : leak = leak') (k : Given.Close l sim s leak limits ε) : Given.Close l sim s leak' limits ε := e ▸ k
attribute [local irreducible] Given.Close Star.At.Below in
theorem seats_close [Lifetime] (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn) (room' : (J.redo O).HasRoom) (k : Tied x) (t) {l : QueryLog} {q} (fewer : q + l.length ≤ Lifetime.turns * 2 ^ 50) :
    Given.Close (I := J.seated) l ((seatsProgram (standIn.mark t)).simulatorFrom (l.lookup ·)) (seatsAt x t) (fun b => PMF.pure (taggedTells (J := J.redo O) x b))
      ⟨HallBy.takes (J := J.redo O) x, Lifetime.turns, q, 2 ^ 64⟩ (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * Given.stuckAt l) := by
  have near := @(stagedAt (J := J.mark t) (O := O.mark _) (standIn := standIn.mark _) (x := x.mark t) (room.mark _) quiet stands (room'.mark _) k).near ⟨l⟩ q (fewer.trans (Nat.mul_le_mul_left _ (by norm_num)))
  rw [if_pos (by exact fewer)] at near
  exact close_congr (congrArg (fun f b => PMF.pure (f b)) (hall_tells (x.mark t))) (same% (Proofs.Blind.close_of_below near))
end KL.Final.HallBy

namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites Proofs.Own Proofs.Core.At Proofs.Core.Shared HashCore.F128
open KL.Final (Chair HallBy)
open FlashProve.Compiler.Joint (ownFace)
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared
variable {n : ℕ} {V : Installation n} {S : Statements.Searches}

abbrev StandFor (K : PublicInstallation n) (S : Statements.Searches) := Stand (K.interface S).Mode (K.interface S).Published fun m => m.2.map (K.server m.1).iop.maxBatchSize

variable (V) in
/-- The services of the installation are simulated after given answers. -/
def Backed (D : StandFor V.publicPart S) (most : ℕ) (ε : ℕ → ℝ≥0∞) (stuck : ℕ) : Prop := ∀ (t : StepCount) c y M (Q : Trace) q, q + Q.length ≤ most →
  D.Backs (fixedInner V c S y M) (fun m => scoreOf c y m.1) (V.limits y 0).admits (V.leak y) (Q.lookup ·) t q (ε t + stuck * stuckAt (Q.lookup ·))

theorem score_total (y : V.Secrets) (c) : scoreOf c y = scoreOf (V := totalInstallation V) c (lift y) := by
  funext i
  cases i <;> rfl

attribute [local irreducible] Stand.Backs in
/-- From installations with tables for all secrets to all, with a simulator for each public part. -/
theorem backed_of {Ok : Installation n → Prop} {most stuck} {ε : PublicInstallation n → ℕ → ℝ≥0∞} (total : ∀ V, Ok V → Ok (totalInstallation V)) (redone : ∀ V p, Ok V → Ok (redo V p))
    (each : ∀ (V : Installation n) [V.Total], Ok V → ∀ standIn : V.Secrets, standIn.coServices.Quiet → ∃ D : StandFor V.publicPart S, ∀ p, Backed (redo V p) D most (ε V.publicPart) stuck) :
    ∃ D : ∀ K, Option (StandFor K S), ∀ V, Ok V → V.publicPart.HasQuietSecrets → ∃ d ∈ D V.publicPart, Backed V d most (ε V.publicPart) stuck := by
  refine (by_known Installation.publicPart (F := fun K : PublicInstallation n => Option (StandFor K S)) (fun _ => none) (fun V => V.Total ∧ Ok V ∧ ∃ y : V.Secrets, y.coServices.Quiet) (fun V => V.Total)
    (fun V D => ∃ d ∈ D, Backed V d most (ε V.publicPart) stuck) fun V ⟨_, ok, y, quiet⟩ => ?_).imp fun _ k V ok ⟨V', q, same, quiet⟩ => ?_
  · obtain ⟨D, k⟩ := each V ok y quiet
    refine ⟨some D, fun V' same _ => ?_⟩
    obtain ⟨p, rfl⟩ := redo_of same
    exact ⟨some D, HEq.rfl, D, rfl, k p⟩
  have ok' : Ok (totalInstallation V') := by
    obtain ⟨p, e⟩ := redo_of (V := totalInstallation V') (V₀ := totalInstallation V) same
    exact e ▸ redone _ p (total V ok)
  obtain ⟨d, m, k⟩ := k (totalInstallation V) ⟨totalInstallation V', same, inferInstance, ok', lift q, quiet⟩ inferInstance
  refine ⟨d, m, fun t c y M Q q few => ?_⟩
  rw [fixedInner, installation_service y S c _ _, installation_limits, installation_leak, score_total]
  exact k t c (lift y) M Q q few

theorem making_few {seat : V.Server → Chair} (formed : ∀ i, (seat i).FormedOnce) (few : V.coServices.count + V.judges ≤ 32) (few' : S.count ≤ 16) :
    (KL.Indexes.ofSeats seat (searchAt S)).making.asExperimentStep.QueryBound (2 ^ 48) := by
  refine KL.Indexes.making_few ?_ fun | .inl (i, g) => Chair.formedAt (formed i) g | .inr j => (Joint.no j).elim
  simp only [KL.Indexes.ofSeats, Finset.length_toList, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega

namespace Seating
variable {c : Fin (V.coServices.last + 1)} (Z : Seating V c) (few : V.coServices.count + V.judges ≤ 16) {N : ℕ} {L} (same : Z.leaves = L)
abbrev Below := (Programs S V → KL.Paths.Indexed KL.Tag) → Sets (ownFace (Z.hall N same).seated.Mode (Z.hall N same).seated.Published ℕ)
include few in
theorem behind_fine : Fine (Z.seatsBehind S N same) (2 ^ 58) := Fine.behind fun _ => seats_fine (Z := Z.under _ _) few
/-- The simulator over programs for the seats. -/
def stand (G : Z.Below (S := S) (N := N) same) (g : ∀ v, Opener () FlashProve.Compiler.openingAt FlashProve.Compiler.bitsInTurn (2 ^ 24) (G v)) : StandFor V.publicPart S :=
  ⟨_, _, (Z.turns id).mode, readSeats S Z N same, above (Z.indexes S).making (Z.seatsBehind S N same) G, (above_opens (Z.behind_fine few same) g).some⟩
variable {Z same} {y : V.Secrets} {x : (Z.hall N same).Secrets} (holds : Z.Holds N same y x)
include holds
attribute [local irreducible] Near VerifiableInference.Given.Close in
theorem backs (none : S.count = 0) {G g page} {s : _ → Src (Z.hall N same).seated.Mode (Z.hall N same).seated.Published} {Q : Trace} {t q ε k} (most : t ≤ 2 ^ 64)
    (starts : ∀ h, let made := (Z.indexes S).made (ruledHash h); Starts (Z.turns id) (fun m => scoreOf c y m.1) page (s made) (V.limits y 0).admits h (Z.seatsAt S N same made) (readSeats S Z N same))
    (close : ∀ v (l : Trace), l.length ≤ Q.length + 2 ^ 48 → VerifiableInference.Given.Close l ((G v).simulatorFrom (l.lookup ·)) (s v) (fun b => PMF.pure (taggedTells x b))
      ⟨HallBy.takes x, t, q + t * (5 * 2 ^ 47 + 4) + 2 ^ 58, 2 ^ 64⟩ (ε + k * VerifiableInference.Given.stuckAt l)) :
    (Z.stand few same G g).Backs page (fun m => scoreOf c y m.1) (V.limits y 0).admits (V.leak y) (Q.lookup ·) t q (ε + (k + 1) * stuckAt (Q.lookup ·)) :=
  ⟨_, _, _, Z.seatsBehind S N same, plainTakes x, plainTells x, 2 ^ 64, (Z.behind_fine few same).plain, most, fun h => Starts.behind (by rw [KL.Indexes.ofSeats_making]; exact starts h), holds.tells,
    near_above (Z.behind_fine few same) (making_few (fun _ => Z.formed _) (by omega) (by omega))
      (Keeps.behind (t := plainTakes x) (u := plainTells x) (t' := HallBy.takes x) (u' := taggedTells x) fun made => by exact (hall_keeps (x.mark (Z.marksOf ((Z.indexes S).tags made)))).noting _) close⟩
end Seating

set_option smartUnfolding true in
theorem fewerAt {t q a b : ℕ} (least : 2 ^ 22 ≤ t) (u : q + a ≤ 2 ^ 70) (v : b ≤ a + 2 ^ 48) : q + t * (5 * 2 ^ 47 + 4) + 2 ^ 58 + b ≤ t * 2 ^ 50 := by omega

end Proofs.Joint
