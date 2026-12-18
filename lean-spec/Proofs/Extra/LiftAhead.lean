-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Ahead
import Proofs.Extra.LiftLayer

/-! Layers that read no key, for inputs that are fixed ahead. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Lift
open Statements Proofs.Core.At
variable {Keys K X Pf K' X' Pf' : Type} (L : Layer Keys K X Pf K' X' Pf') (begin : K → K' × L.M) (S : AnsweringSimulator K X Pf)

def Layer.answering : AnsweringSimulator K' X' Pf' where
  State := S.State × L.M
  start := S.start.map fun y => ((begin y.1).1, y.2, (begin y.1).2)
  answerQuery s q := (S.answerQuery s.1 q).map fun a => (a.1, a.2, s.2)
  simulateProof s y := L.make (fun _ _ _ => some ()) (fun s x _ => S.simulateProof s x) s y ()

variable {S} {Z : StatefulProver Keys K X Pf} {Z' : StatefulProver Keys K' X' Pf'} {index : DeterministicAlgorithm Keys} {n k k' : ℕ} {ε : ℝ≥0∞}

/-- **Zero knowledge behind a layer.** -/
theorem hidesAhead_behind (blind : ∀ keys, L.begin keys = begin) (zk : Z.ZeroKnowledgeAhead index S n k ε)
    (each : ∀ x' : Z'.Secrets, ∃ (x : Z.Secrets), ∃ witness Inv, (∀ keys, L.Fair witness keys (Z'.Admits x') (Z.Admits x) k' k Inv) ∧ ∀ h, L.Acts witness x' x (index.evaluate h) k' h) :
    Z'.ZeroKnowledgeAhead index (L.answering begin S) n k' ε := fun session => by
  obtain ⟨x, witness, Inv, fair, acts⟩ := each session.secrets
  let keys := index.evaluate default
  obtain rfl := blind keys
  let play := Layer.play session (fair keys)
  have same c : Layer.play session (fair c) = play := by simp only [play, Layer.play, blind]
  let made {Out} (play : Play Z Out n k) : PMF (Out × InstanceView K X Pf) := S.start.bind fun y => (play.root y.1).seen S.answerQuery (fun s x _ => S.simulateProof s x) { key := y.1 } y.2
  have below {Out} (play : Play Z Out n k) : statisticalDistance (Prob (index.toRandomized >>= play.session.real)) ((made play).map (·.2)).toOuterMeasure ≤ ε ∧ ∀ z ∈ (made play).support, z.2.trace.Consistent := by
    have z := zk play.session
    have e : (made play).map (·.2) = _ := (PMF.map_bind ..).trans (congrArg _ (funext fun y => (Tree.steps_erase _ _ play.root _ _ _ (play.fine _) fun _ _ _ => rfl).symm))
    exact ⟨e ▸ z.1, fun y m => z.2 _ (e ▸ (PMF.mem_support_map_iff ..).2 ⟨y, m, rfl⟩ :)⟩
  intro real simulated
  have e : simulated = (made play).map (·.1) := (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun y =>
    ((fair keys).told session.fair _ _ y.1 _ _ _ _ [] _ (by simpa using session.few) le_rfl ((fair keys).first _)).trans (L.tree_seen witness ..))) (Eq.symm (PMF.map_bind ..)))
  rw [e]
  refine ⟨iSup_le fun E => le_of_eq_of_le (congrArg₂ (fun a b => max (a - b) (b - a)) ?_ ?_) ((le_iSup _ {v | Odd v.randomDraws.length}).trans (below (play.pad E)).1), fun v m => ?_⟩
  · refine MeasureTheory.lintegral_congr fun h => ?_
    have := congrArg (PMF.toOuterMeasure · {won | won}) (play.real_pad (index.evaluate h) h E)
    simp only [RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, Layer.play_real session (fair _) (acts h), same, PMF.toOuterMeasure_map_apply] at this ⊢
    exact this.symm
  · have : (made (play.pad E)).map (Odd ·.2.randomDraws.length) = (made play).map (·.1 ∈ E) :=
      (PMF.map_bind ..).trans (.trans (congrArg _ (funext fun y => Tree.padded _ _ E _ { key := y.1 } _)) (Eq.symm (PMF.map_bind ..)))
    have := congrArg (PMF.toOuterMeasure · {won | won}) this
    simp only [PMF.toOuterMeasure_map_apply] at this ⊢
    exact this.symm
  obtain ⟨z, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨y, -, w⟩ := (PMF.mem_support_bind_iff ..).1 u
  exact (((fair keys).tree session.fair _ n _ _ _ { key := y.1 } (session.bounded _) (by simpa using session.few) le_rfl ((fair keys).first _) ⟨rfl, rfl, rfl⟩).2 _ _ _ z w).2.1 ▸ (below play).2 z u

end Proofs.Extra.Lift
