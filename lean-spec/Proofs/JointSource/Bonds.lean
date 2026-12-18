-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.JointSource.Held
import Proofs.JointSource.Seats
/-! The ties of the seats pass. The proofs follow KL/FinalJointHall and KL/SeatOnce. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts
namespace HallBy
open _root_.KL.Final.JoinedBy Compiler.Joint
variable {G : FloorBy} {J : HallBy G} {x : J.Secrets}
variable (J) in
/-- Each tie passes on its member's first file, which is as written. -/
def BondsPass (h : Hash) (y : J.seated.Published) : Prop := ∀ e, let own := y.1 (J.memberOf e)
  ∃ f, own.2 = [f] ∧ f.weights.head? = some 0 ∧ (J.tie e).HeldAt (J.marks (J.memberOf e)) h (Star.filed (J.guard e) own.1 f (y.2.1 (J.rootOf e)) (y.2.2 e))
set_option maxHeartbeats 1600000 in
theorem bondsPass (k : Tied x) (hash) : ∀ a ∈ ((seats x).start.run (endRule.on hash)).support, J.BondsPass (endRule.on hash) a.2.1 := fun a m => by
  replace m : a ∈ (((Service.all (I := Ride.Linked Unit ℕ) fun i => (J.node i).service (x.held i)).also fun state => J.star.files x.hands fun i => (state.1 i).2.2.1).start.run (endRule.on hash)).support := by
    obtain ⟨_, u, v⟩ := Ride.mem_bind m; obtain ⟨μ, d, u'⟩ := Ride.mem_bind u; obtain ⟨y, u₀, rfl⟩ := Ride.mem_map_run u'
    exact into_bind (into_bind (Kits.into_each (begins k d y (Star.mem_each u₀))) ((PMF.mem_support_pure_iff ..).2 rfl)) v
  intro e
  obtain ⟨f, b, c⟩ := Star.begins_pass x.hands J.guard (Q := fun e y => (J.tie e).HeldAt (J.marks (J.memberOf e)) (endRule.on hash) y) (fun i => rfl) (fun _ _ => trivial) _
    (fun e => (J.tie e).heldStamped (J.marks _) _ (J.same e) (x.tied _) (x.tied _) (congrArg x.rows (J.makes _).symm) hash (J.joined _).blank ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)) _ m e
  obtain ⟨_, b', c'⟩ := Star.begins_pass x.hands (fun _ => false) (Q := fun _ y => y.2.1.weights.head? = some 0) (fun i => rfl) (fun _ _ => trivial) _ (fun e r _ _ _ _ _ => Chair.markedStamped _ _ _ _ r _) _ m e
  cases b.symm.trans b'; exact ⟨f, b, c', c⟩
theorem bondsPassFrom (k : Tied x) (hash) {μ} (d : μ ∈ (G.draw.run (endRule.on hash)).support) : ∀ a ∈ ((seatsFrom x μ).run (endRule.on hash)).support, J.BondsPass (endRule.on hash) a.2.1 := fun a m =>
  bondsPass k hash a (by rw [seats_start]; exact into_bind d m)
end HallBy
end KL.Final
