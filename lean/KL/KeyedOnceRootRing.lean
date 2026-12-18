-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootRing.lean: the service of kits under roots behind the one-time indexes, with bit checks of the first slot alone, is hidden. -/
import KL.KeyedOnceRootGrove
import KL.KeyedOnceManyWrap
noncomputable section
namespace KL.Keyed.Ring
open KL.Klv KL.Final FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference
open scoped ENNReal Classical
variable {J : Final.Ring}
theorem trimmedTimid {I : Interface} {s : Service I} (k : Timid s) (cut) : Timid (s.trimming cut) := fun h ok u => ⟨(k h ok u).1, fun σ => ⟨((k h ok u).2 σ).1, fun _ _ => (((k h ok u).2 σ).2 ..).map _⟩⟩
variable [Lifetime]
/-- The queries that adversary, indexers and openings ask together. -/
abbrev onceMost : ℕ := Lifetime.turns * (7 * 2 ^ 47)
variable (J) in
/-- The error of the service, of the slots that stay shut, of the tags, and of the rule. -/
def onceError : ℝ≥0∞ := J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + (Lifetime.turns * 2 ^ 50 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 143 + 1 / 2 ^ 250
theorem onceError_le : onceError J + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ J.error + Lifetime.square / 2 ^ 182 := by
  rw [onceError, Final.Ring.error]; over_turns
theorem onceSlots (t : J.Tags) (own e m) : ((((Final.Ring.fleetAt t).sites own).life e).Q m).slots ≤ 2 ^ 24 := by
  revert m
  simp only [Fleet.sites]
  generalize (Final.Ring.fleetAt t).split e = u
  obtain ⟨kit, number⟩ := u
  cases (number.1 != 0) <;> exact fun m => (Rooms.Proof.slots (J.staff kit) ⟨m.1, m.2.1⟩).2
section
open Final.Ring
variable (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include formed room quiet stands
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesAt (k : Final.Ring.Tied x) (hands : Final.Ring.Proof.Hands x) (t : J.Tags) {q} (le : q ≤ Lifetime.turns * 2 ^ 50) : let K := J.runBy other
    ZeroKnowledgeBy (I := J.taggedFace) (Compiler.Joint.firstSlotsSimulator ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn) 1)
      ((taggedBesides x (proversAt (J := K) t) (filesOf x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e))).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i)))) (Final.Ring.Keyed.tags (J := K) x q)
      (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + (Lifetime.turns * 2 ^ 50 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  intro K
  let T := Final.Ring.Once.sites (J := K) t x standIn.own
  have near := Final.Ring.Once.across t (Final.Ring.Once.formed' formed) hands room quiet stands k q (le.trans (Nat.mul_le_mul_left _ (by norm_num)))
  rw [if_pos le] at near
  have z := OwnSlot.hidesJoint _ _ _ 1 (onceSlots t standIn.own) (Compiler.Joint.remembers (node := T.node) near)
  have z := z.mono' (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 le) _))
  rw [Final.Ring.Once.besides_eq (J := K) t (Final.Ring.Once.formed' (J := K) formed) standIn.own]
  exact cast (by computes) z
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesTied (k : Final.Ring.Tied x) (hands : Final.Ring.Proof.Hands x) : let K := J.runBy other
    let s t := taggedBesides x (proversAt (J := K) t) (filesOf x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e))
    ∀ {t : Service J.taggedFace}, Mix.Real (I := J.taggedFace) J.making.asExperimentStep t (fun made => s (tagsOf (J := K) made)) →
    ZeroKnowledgeBy (I := J.taggedFace) (onceInner standIn) ((t.underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i)))) (Final.Ring.Keyed.tags (J := K) x onceMost) (onceError J) := by
  intro K s t real
  have f := Final.Ring.Once.formed' (J := K) formed; have n := room.roots.few.1; have := Lifetime.most; have := Lifetime.least
  have files t := Final.Ring.Once.filesMeek (J := K) t f hands (Final.Ring.Proof.roomBy (other := other) room)
  have meek t := Final.Ring.Once.meek (J := K) t (x := x) f (fun i => (room.renews i).1) n (files t).1 (files t).2
  have seam := Indexes.hides (I := J.taggedFace) (Final.Ring.Once.good formed) ((List.length_product ..).trans_le (by rw [List.length_finRange]; show J.n * 2 ≤ _; omega)) Final.Ring.Once.makes
    (T := fun t => (s t).trimming (firstSlots 1)) (t := fun made => (s (tagsOf (J := K) made)).trimming (firstSlots 1)) (fun _ => rfl) (fun t => trimmedTimid (meek t).1 _) (s := 2 ^ 61) (b := 2 ^ 55)
    (fun t => ⟨(meek t).2.2.1, fun σ => ⟨((meek t).2.2.2 σ).1, fun i y => ManyProofsKit.qb_bind (n := 0) (((meek t).2.2.2 σ).2 i y) fun _ => trivial⟩⟩)
    (limits := Final.Ring.Keyed.tags (J := K) x onceMost) (by show 2 ^ 61 + (Lifetime.turns * _ + Lifetime.turns * 2 ^ 55) ≤ _; omega) fun t => hidesAt formed room quiet stands k hands t (q := onceMost + 2 ^ 48) (by unfold onceMost; omega)
  exact ((Mix.unshown (real.trimming (firstSlots 1)) seam).underRule endRule_rare).ruledFirst
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
/-- **Hidden**, for any service that first makes the indexes and then serves by these rules under their tags. -/
theorem onceHides (rules : Final.Ring.Rules x) {t : Service J.taggedFace}
    (real : Mix.Real (I := J.taggedFace) J.making.asExperimentStep t fun made => let u := tagsOf (J := J.runBy other) made; taggedBesides (J := J.runBy other) x (rules.proversAt (J := J.runBy other) u) (rules.filesAt (J := J.runBy other) u)) :
    let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    ZeroKnowledgeBy (I := J.taggedFace) (onceInner standIn) ((t.underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i))))
      (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns onceMost (2 ^ 64)) (onceError J) := by
  intro C
  obtain ⟨k, hands, e⟩ := Final.Ring.Once.filed rules
  let o : J.Other := { other with tables := Final.Ring.Proof.adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  simp only [(e _ _).1, fun t => (e t (rules.filesAt t)).2] at real
  have z := hidesTied formed room quiet stands (other := o) (x := y) k hands (t := t) (cast (by computes) real)
  exact cast (by computes) z
end
end KL.Keyed.Ring
