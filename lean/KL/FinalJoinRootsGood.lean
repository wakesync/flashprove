-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinRootsGood.lean: roots and twins are good and ready on the yard of the providers and the stand-in. After KL/FinalJoint. -/
import KL.FinalJoinRoots
import KL.FinalJoinAcross
import KL.YardRootsGood
import KL.JointIds
noncomputable section
namespace KL.Final.Joining.Roots.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function Joining.Proof
open scoped ENNReal Classical
variable {J : Joining} {R : J.Roots} (others : J.Others) (standIn : J.Secrets) (x : (J.runBy others).Secrets) (tag : Bytes)
abbrev onDuo (R : J.Roots) := R.upon (duo others standIn x tag) rfl
/-- A site's batches begin with the first bytes of a room. -/
theorem begins (i m) : ∃ room d, (((duo others standIn x tag).desk i).Q m).configuration = ((J.sets i.1).files room).schedules.describe ++ d := by
  obtain ⟨r, m, u⟩ := m
  have front (s : PublicFiles) (b : Seal) (m) : ((s.names b).describe m).take b.batch.length = b.batch := by obtain ⟨_, _, _ | _⟩ := s; exacts [List.take_length, List.take_left' rfl]
  exact ⟨r, _, (congrArg (· ++ u.1 ++ _) (front ((J.sets i.1).setup r) ((bytes i.1 tag i.2).at r) m)).trans (List.append_assoc ..)⟩
def goodUpon {opens serves shows} (room : R.HasRoom opens serves shows) : (onDuo others standIn x tag R).Good (shows * opens) (fun j => let D := (R.tie (R.maker j)).wide; D.plans.opens * D.plans.serves) (1 / 2 ^ 180) (1 / 2 ^ 381)
    ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 25) (2 ^ 53 + 2 ^ 48) (2 * (2 ^ 53 + 2 ^ 48) + 7) :=
  have few e τ c : (((onDuo others standIn x tag R).bond e).lists τ c).flatten.toFinset.card ≤ (R.tie e).places := le_of_le_of_eq (Ridden.few_lists (R.tie e).each (R.blank e, fun _ _ => 0, fun _ _ => 0) τ c) (R.tie e).facts.2.2.2.2.2.1
  { stock j := Ridden.stockGood (R.tie _).each _
    bond e := Ridden.bondGood (R.tie e).each (R.blank e, fun _ _ => 0, fun _ _ => 0) (R.tie e).facts.2.1 (R.tie e).facts.2.2.1
    shapes e := ⟨(R.tie e).shapes _ (R.same e) (R.blank _) (R.blank e, fun _ _ => 0, fun _ _ => 0) false, (R.tie e).shapes _ (R.same e) (R.blank _) (R.blank e, fun _ _ => 0, fun _ _ => 0) true⟩
    few τ := ⟨fun n => (card_lists _ _ _ fun e => few e _ _).trans (room.copies.2 n), fun j => (card_lists _ _ _ fun e => few e _ _).trans ((room.roots j).trans_eq (R.tie _).facts.2.2.2.2.2.2.symm)⟩
    named e := ⟨rfl, fun i m => by
      obtain ⟨r, d, u⟩ := begins others standIn x tag i m
      have a : Unrelated (R.tie e).root.papers.describe _ := room.apart e i.1 r
      rw [u, show ((onDuo others standIn x tag R).bond e).configuration = _ from (R.tie e).facts.2.2.2.2.1]
      exact ⟨fun p => (List.prefix_or_prefix_of_prefix p (List.prefix_append ..)).elim a.1 a.2, fun p => a.2 ((List.prefix_append ..).trans p)⟩⟩
    labels j l m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      obtain rfl | rfl := m; exacts [show Ride.Fit "safeguard" ∧ "safeguard" ≠ "batch" by simp [Ride.Fit]; decide, show Ride.Fit "sample2" ∧ "sample2" ≠ "batch" by simp [Ride.Fit]; decide]
    plain e D o s side := ⟨fun c => (((Ridden.formed (R.tie e).each).2 (R.blank e, fun _ _ => 0, fun _ _ => 0)).2 _ _ _ _ _ c).1.salted _, Ridden.few_made (R.tie e).each ((R.tie e).facts.2.2.2.1.trans (Nat.le_add_right ..)) (R.blank e, fun _ _ => 0, fun _ _ => 0) _ _ _ _⟩ }
theorem readyUpon {opens serves} (formed : J.Formed) (room : J.HasRoom opens serves) (quiet : J.Quiet standIn) {y : J.Secrets} (hands : R.Hands y) (b : Bool) (is : y.1.1 J.first = bif b then x.1.1 J.first else standIn.1.1 J.first) :
    Yard.Roots.Ready (R := onDuo others standIn x tag R) (hands.at (room := rfl) id) b (1 / 2 ^ 180) := fun e h μ a m c u => by
  have k := (duoGood others standIn x tag formed room quiet).model.holds m
  have made := Ridden.made (R.tie (R.maker (R.rootOf e))).each _ _ h c u
  let S := ((J.sets J.first).setup 0).kernel; let H := (J.site J.first).provider.planned 0; let w := (hands.hand e).1.2.1
  refine Ridden.ready (w := (given, ⟨(S.model.codeAt true).n, 16 * S.model.rows⟩, column S.model.rows (S.model.wordOf (S.model.tailOf _ a.1.1 1) w.1))) (node := fun _ => (Yard.Roots.side a).evaluate h) (R.tie e).each (R.blank e, fun _ _ => 0, fun _ _ => 0) _ [] (a.1.1, fun _ _ => 0) _ ((R.tie e).carried _ (R.same e) _ _ (hands.rows e) _ made) ⟨⟨?_, ?_⟩, fun place lt => ?_⟩
  · rfl
  · show S.model.CpIndex w (S.model.tailOf _ a.1.1 1) ((Yard.Roots.side a).evaluate h).data.1
    rw [show w = _ from (hands.own e).trans is, show ((Yard.Roots.side a).evaluate h).data = a.2.data 1 by simp only [Yard.Roots.side, Star.sideOf, evaluate_bind, evaluate_pure]]
    have := k.1; cases b <;> exact this
  · have t := k.2.2.2; have full := k.2.2.1
    have yes := (Guarded.sides (Final.Proof.checked ((J.sets J.first).accepted 0)).1.passes).1
    have long := (S.model.salted_word yes 2 (S.model.wordOf (S.model.tailOf _ a.1.1 1) w.1)).2.2.2.2.2 place lt
    have plain {n l r} : ¬TreeShape.InFours ⟨n, l, r, false⟩ := fun c => Bool.false_ne_true c.1
    have copy : ((duo others standIn x tag).model.committer false b a.1.1).copy [] 1 = fun i => ([], column S.model.rows (S.model.wordOf (S.model.tailOf _ a.1.1 1) w.1) i) := by
      simp only [show w = _ from (hands.own e).trans is]; cases b <;> rfl
    simp only [Yard.Roots.side, Star.sideOf, evaluate_bind, evaluate_pure, t, List.head?_cons, Option.map_some, Option.getD_some]
    erw [copy, show ((duo others standIn x tag).model.store false).part.copy.2 = Iop.Size.tree ⟨(S.model.codeAt true).n, 16 * S.model.rows⟩ (.salted 2 false, false) from rfl]
    simp only [TreeShape.build, Iop.Size.tree, plain, if_false, evaluate_bind, evaluate_pure, List.flatMap_singleton, TreeShape.salted, LeafRule.saltLength]
    rw [List.take_of_length_le (full _).le, List.append_assoc, List.drop_left' (full _)]; exact (List.take_left' long).symm
end KL.Final.Joining.Roots.Proof
