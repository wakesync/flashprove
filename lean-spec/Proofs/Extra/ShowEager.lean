-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftEager
import Proofs.Extra.ShowFront
import Proofs.Extra.ShowLayer

/-! The prover of a deployment hides also if it shows later. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Lift.Deployed
open Statements Proofs.Prover Proofs.Joint Proofs.Core.Shared Proofs.Core.At
variable {z : KeyedSystem} {E : Type}

def readTurn : z.Step → z.Step × List (ℕ × ProofRequest)
  | .prove i turn => (.prove i turn.read.1, turn.read.2)
  | turn => (turn, [])
def splitAnswer (a : Answer) : (Commitment × ProofStrings) × List (Bytes × Bytes) := ((a.1, a.2.1), a.2.2)
def readOwn (y : Σ i, DisclosedStep (z.iop i)) : (Σ i, DisclosedStep (z.iop i)) × List (ℕ × ProofRequest) := (⟨y.1, y.2.read.1⟩, y.2.read.2)
def lifted (μ : Published z) (t : z.Step) (s : ProofStrings) : Commitment × ProofStrings := (((showing z).answer μ t none).1, s)

theorem splits : Splits (showing z).pass (showing z).answer (showing z).pass lifted (fun μ t => splitAnswer ((showing z).answer μ t none)) readOwn id readTurn splitAnswer :=
  ⟨fun y => by cases y <;> rfl, fun y => by cases y <;> rfl, fun _ y _ e => by cases y <;> first | rfl | (cases e), fun _ y e => by cases y <;> first | rfl | cases e⟩

variable (see : (jointInterface z.iop).Published → E → (Fin z.comparisons → Answer) × (Fin z.searches → Answer))
theorem front_reads : (front see).Reads readOwn id (front see).mode id :=
  ⟨fun | ⟨_, none⟩ | ⟨_, some _⟩ => rfl, fun | ⟨_, none⟩ | ⟨_, some _⟩ => rfl, fun _ => rfl⟩

variable {slots} (D : LateStand (jointInterface z.iop).Mode ((jointInterface z.iop).Published × E) slots)
def lateSimulator : StatefulSimulator (Keys z) Unit (z.Step × ℕ ⊕ ℕ × ℕ × ProofRequest) (Option (Commitment × ProofStrings) × List (Bytes × Bytes)) :=
  (showsLater _ (fun _ c => ((), c)) (showing z).pass lifted fun μ t => splitAnswer ((showing z).answer μ t none)).simulator (((front see).later (front see).mode id).simulator (Keys z) D)

theorem late_blind (state turn name name') : (lateSimulator see D).simulateProof state (.inl (turn, name)) = (lateSimulator see D).simulateProof state (.inl (turn, name')) := by
  simp only [lateSimulator, Layer.simulator, Sum.elim_inl]
  cases (showing z).pass turn; · rfl
  exact congrArg (· >>= _) (Calls.blind _ D _ _ _ rfl rfl rfl)

/-- **Zero knowledge after given answers**, for t turns and any number of showings. -/
theorem later_under {H : z.Provers} {secrets Fits run S score admits leak T ε t n k} (backs : D.toStand.Backs S score admits leak T t (n + t) ε) (split : Late.Splits leak admits (fun _ => id) id)
    (session : ((z.prover H secrets Fits run).disclosingLater readTurn splitAnswer t).Session n k) (keys)
    (plays : ∀ f, Front.Acts (Z := eager H secrets Fits run) (front see) S session.secrets.1 keys t (HashCore.ZK.ovr T f))
    (fine : ∀ earlier y u, (eager H secrets Fits run).Admits session.secrets.1 earlier y u → admits ((front see).mode y) (((front see).batch y u).members.map (·.1)) ∧ (front see).Serves score slots leak y u) :
    Under T (session.real keys).run (ideal (lateSimulator see D) session keys).run (ε + opened n t + lateError (n + t) t) := by
  refine splits.under (Z := eager H secrets Fits run) (x := session.secrets.1) _ id session (fun l y u w ok e => ?_) (acts H secrets Fits _ keys t)
    (fun below e => Front.later_hides (Z := eager H secrets Fits run) (front_reads see) D backs split below keys (e ▸ plays) (e ▸ fine)) fun empty below e => ?_
  · obtain _ | ⟨i, t⟩ | _ | _ := y <;> cases e
    exact ⟨(own_turns i l).symm ▸ ok.1, ok.2⟩
  refine Calls.hides _ (fun _ => []) D (bits := fun _ _ => []) backs below keys (fun m => empty.elim ⟨m.1, none⟩) (fun f => ?_) fun _ _ _ => False.elim
  obtain ⟨_, first, -⟩ := plays f
  exact ⟨⊤, (first.map_right (g := fun b => (b.1, b.2, [])) fun _ _ k => by exact ⟨k.1, trivial⟩).cast rfl (Eq.symm (e ▸ RandomizedAlgorithm.run_bind ..)), fun _ _ _ _ _ _ _ => False.elim⟩

end Proofs.Extra.Lift.Deployed
