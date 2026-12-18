-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalTwinOnce.lean: the statement of KL/FinalTwinGroup under all keys. -/
import KL.FinalTwinGroup
import KL.FinalRingOnce
noncomputable section
namespace KL.Final.Group
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {G : Group}
/-- **4 and 5 for a group of kits beside common roots, under all keys**, where all rooms have the form that keys ask and a frame names one index. First files and batches come with the openings of their indexes, and twins pass under the key of the kit's one-time file. Once the program `klo group` gives its second yes, all weights of kit 0 and all safeguards, one for each master, are served. -/
theorem servesBesideRootsOnce [Lifetime] (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0)) : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → let Common (safeguard : ∀ kit, (G.sets kit).Safeguard) := ∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1
      (∃ safeguard, Common safeguard) ∧ ∀ (weights : (G.sets 0).Weights) safeguard, Common safeguard → ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Ring.Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets),
      let Serves service error := HoldsInEveryRun (I := J.onceInterface) service J.circle.limits (Ring.OnceServed x :) ∧ ZeroKnowledgeBy (Ring.onceSimulator standIn :) service (Circle.leak x :) J.circle.limits error
      (∀ rules : Ring.Rules x, Serves rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Ring.Rules x) keys, Serves (Ring.onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) := by
  obtain ⟨staff, alike, tie, same, is, room, asked, flat, stands⟩ := yes.ring
  refine ⟨staff, alike, tie, same, is, ?_⟩
  intro J
  refine ⟨fun level apart => ((yes.kept apart).shared (is.1 · |>.1)).imp_right fun k w s common => ?_, fun some => ?_⟩
  · obtain ⟨twins, one⟩ := flat level; obtain ⟨all, e⟩ := one.spread 0 w; obtain ⟨T, shared⟩ := k s common all
    obtain ⟨o, x, a, b⟩ := Ring.servedAt twins asked (staff := T) (x := fun i => (all i, s i)) shared all fun i j => (e i).trans (e j).symm
    exact ⟨o, x, a, fun i => by rw [b]; exact ⟨e i, rfl⟩⟩
  obtain ⟨T, y, quiet, tied⟩ := stands some
  refine ⟨T, y, fun other x => ?_⟩
  have k rules := Ring.rulesServeOnce (J := J.taking T) formed ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩ quiet (tied other x rules) (other := ⟨other.provider, other.tables, other.rule⟩) (x := x)
  exact ⟨fun rules => (k rules).1 rules, fun n rules keys => (k (rules 0)).2 n rules keys⟩
end KL.Final.Group
