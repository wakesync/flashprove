-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Installations
import Proofs.Blind.Rules
import Proofs.Goals.Installations
import Proofs.Goals.PickedInstallations
import Proofs.Joint.Bits
import Proofs.Joint.Runs
import Proofs.Own.Installations

open scoped Proofs.Conditions

/-! Completeness and zero knowledge for installations. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)
open scoped ENNReal

def idleSimulator {I : Interface} {A B : Type} (published : I.Published) (file : I.BatchString) (package : I.Package) : ServiceSimulator I A B :=
  ⟨Unit, fun _ => PMF.pure (default, published, ()), fun _ _ => PMF.pure default, fun _ _ _ _ => PMF.pure (file, fun _ => package, ()), fun _ _ _ _ => PMF.pure (none, ())⟩

open Proofs.Own Proofs.Bits
set_option smartUnfolding false
set_option maxHeartbeats 2000000

/-- One simulator at each choice of tables, with room for the price of keys. -/
theorem each_hides {n} (S : Statements.Searches) : ∃ sim : ∀ K : PublicInstallation n, ServiceSimulator (K.interface S) (List (Option ℕ × ℕ)) (List ℕ), ∀ V : Installation n, Hidable V S →
    (∃ (V' : Installation n) (q : V'.Secrets), V'.publicPart = V.publicPart ∧ q.coServices.Quiet) → UsualBits (sim V.publicPart) ∧ ∀ t : StepCount, ∃ ε : ℝ≥0∞,
    (∀ b : Bool, ε + (if b then (t.1 : ENNReal) / 2 ^ 162 else 0) + 1 / 2 ^ 192 + (t.1 : ENNReal) / 2 ^ 166 ≤ (V.coServices.copies + 1) * t / 2 ^ (if V.judges + S.count = 0 then 156 else 154) + V.judges * t ^ 2 / 2 ^ 172) ∧
    ∀ c y M, ZeroKnowledgeBy (sim V.publicPart) (fixedInner V c S y M) (V.leak y) (V.limits y t) ε := by
  refine (by_known Installation.publicPart (F := fun K : PublicInstallation n => ServiceSimulator (K.interface S) (List (Option ℕ × ℕ)) (List ℕ))
    (fun K => idleSimulator (blankPublished K S) none none) (fun V => V.Total ∧ Hidable V S ∧ ∃ y : V.Secrets, y.coServices.Quiet) (fun V => V.Total ∧ Hidable V S)
    (fun V sim => UsualBits sim ∧ ∀ t : StepCount, ∃ ε : ℝ≥0∞,
      (∀ b : Bool, ε + (if b then (t.1 : ENNReal) / 2 ^ 162 else 0) + 1 / 2 ^ 192 + (t.1 : ENNReal) / 2 ^ 166 ≤ (V.coServices.copies + 1) * t / 2 ^ (if V.judges + S.count = 0 then 156 else 154) + V.judges * t ^ 2 / 2 ^ 172) ∧
      ∀ c y M, ZeroKnowledgeBy sim (fixedInner V c S y M) (V.leak y) (V.limits y t) ε) fun V ⟨_, ok, _, quiet⟩ => ?_).imp
    fun _ k V ok ⟨V', q, same, quiet⟩ => ?_
  rotate_left
  · have ok : Hidable (totalInstallation V) S := ⟨ok.consistent, ok.fit, ok.agree, ok.judges, ok.few, ok.apart⟩
    obtain ⟨usual, k⟩ := k (totalInstallation V) ⟨totalInstallation V', same, inferInstance, ok.twin same, lift q, quiet⟩ ⟨inferInstance, ok⟩
    refine ⟨usual, fun t => ?_⟩
    obtain ⟨ε, le, z⟩ := k t
    refine ⟨ε, le, fun c y M => ?_⟩
    rw [fixedInner, installation_service y S c _ _, installation_limits, installation_leak]
    exact z c (lift y) M
  have : ∃ ε, HidesAll V S ε ∧ ∀ (t : StepCount) (b : Bool), ε t + (if b then (t.1 : ENNReal) / 2 ^ 162 else 0) + 1 / 2 ^ 192 + (t.1 : ENNReal) / 2 ^ 166 ≤
      ((V.coServices.copies + 1) * t / 2 ^ (if V.judges + S.count = 0 then 156 else 154) + V.judges * t ^ 2 / 2 ^ 172) := by
    split
    · refine ⟨_, ring_hides ok quiet ‹_›, fun t b => le_add_right ?_⟩
      errors t
    · refine ⟨_, Proofs.Joint.court_hides ok quiet, fun t b => ?_⟩
      rw [← add_assoc _ (_ / 2 ^ 172), add_right_comm _ (_ / 2 ^ 172), add_right_comm _ (_ / 2 ^ 172), add_right_comm _ (_ / 2 ^ 172), add_right_comm _ (_ / 2 ^ 172), add_right_comm _ (_ / 2 ^ 172), add_right_comm _ (_ / 2 ^ 172)]
      refine add_le_add ?_ le_rfl
      errors t
  obtain ⟨ε, ⟨sim, usual, k⟩, small⟩ := this
  refine ⟨sim, fun V' same ⟨_, ok'⟩ => ?_⟩
  obtain ⟨p, rfl⟩ := redo_of same
  exact ⟨sim, HEq.rfl, usual, fun t => ⟨ε t, small t, k p ok' t⟩⟩

variable {n} {V : Installation n} (y : V.Secrets)

theorem each_serves (consistent : V.Consistent) (S M t asks c) : HoldsInEveryRun (fixedInner V c S y M) { V.limits y t with asks } (V.ServesBelow S y M) := by
  rw [fixedInner, installation_service y S c, installation_limits, installation_serves]
  exact one_serves (V := totalInstallation V) c (lift y) consistent S M t asks

theorem seated_server (c i) : Bits.Seated (batchProverOf c y i) (fun m => (V.limits y 0).admits ⟨i, m⟩) (AtSlot (V.server i).iop) :=
  seated_renewing (by obtain i | j := i; exacts [Serves.scored (V.coServices.member i).verifierDescription _, Judges.scored _]) fun m => few_of_splits (leak_splits y) ⟨i, m⟩

theorem seated_servers (S c draw searches run) : Bits.Seated (V.service S y c draw searches run) (V.limits y 0).admits (AtSlots fun i => (V.server i).iop) :=
  seated_together (Q := fun i => (V.server i).iop) (start := do let s ← draw; pure (both (← sitesStart c y s) (← judgesStart c y s))) (seated_server y c)

theorem seated_picked {S} {R : InstallationRule S} (y : R.Secrets) (c) : Bits.Seated (pickedInner R y c) (pickedAdmits y) fun m => AtSlots (fun i => ((R.pick m.1).server i).iop) m.2 := by
  rintro h ⟨x, a, b, s, turns⟩ ⟨j, m⟩ l ok made u
  by_cases same : j = x
  · subst same
    simp only [pickedInner, dif_pos, RandomizedAlgorithm.run_bind] at u
    obtain ⟨w, mw, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact seated_servers (y.each j) S _ _ _ _ h _ m l ok w mw
  · simp only [pickedInner, dif_neg same] at u
    obtain rfl := (PMF.mem_support_pure_iff ..).1 u
    exact fun _ _ _ _ => nofun

end Proofs.Joint

open Proofs.Joint Proofs.Own Proofs.Bits Statements KL.Final
set_option smartUnfolding false
set_option maxHeartbeats 2000000

