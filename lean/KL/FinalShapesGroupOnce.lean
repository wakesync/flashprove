-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalShapesGroupOnce.lean: kits beside common roots under all keys: files shown later, and the shapes of a class look alike. -/
import KL.FinalShapesKits
import KL.FinalTwinGroup
import KL.FinalRingOnceShown
namespace KL.Final.Group
open KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
variable {G : Group} (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0))
include yes formed
/-- **The class beside common roots, under all keys.** As shapesLookAlike, for the service that adds the indexes' openings. -/
theorem shapesLookAlikeOnce [Lifetime] (level : yes.rooted.Level) (apart : G.Apart) {depth dial} (isClass : ((G.sets 0).files 0).layout.lineup = .menu depth dial) (unfixed : ((G.sets 0).setup 0).Unfixed 0) :
    Listed ((G.sets 0).setup 0) depth dial ∧ ∃ staff alike tie same, G.Runs staff tie ∧
    let J := G.ring staff alike tie same; let limits := { J.circle.limits with parts := 0 }
    (∀ weights : (G.sets 0).Weights, ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Ring.Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1) ∧
    ∀ (other other' : J.Other) (x : (J.runBy other).circle.Secrets) (x' : (J.runBy other').circle.Secrets) (rules : Ring.Rules x) (rules' : Ring.Rules x'),
      LookAlike (I := J.onceInterface) rules.onceService rules'.onceService (Circle.leak x :) (Circle.leak x' :) J.circle.limits (J.error + J.error) ∧
      ((∀ kit, ((J.runBy other).site kit).AsAsked ∧ ((J.runBy other').site kit).AsAsked) → AlikeToWatchers (I := J.onceInterface) rules.onceService rules'.onceService limits limits (J.error + J.error)) := by
  obtain ⟨staff, alike, tie, same, is, room, asked, flat, stands⟩ := yes.ring
  obtain ⟨⟨g, common⟩, all⟩ := (yes.kept apart).shared (is.1 · |>.1)
  obtain ⟨T, y, quiet, tied⟩ := stands (.inl level)
  refine ⟨Proof.listedShapes (staff 0) isClass unfixed, staff, alike, tie, same, is, fun w => ?_, fun o o' x x' r r' => ?_⟩
  · obtain ⟨twins, one⟩ := flat level; obtain ⟨each, e⟩ := one.spread 0 w; obtain ⟨T, shared⟩ := all g common each
    obtain ⟨o, x, a, b⟩ := Ring.servedAt twins asked (staff := T) (x := fun i => (each i, g i)) shared each fun i j => (e i).trans (e j).symm
    exact ⟨o, x, a, fun i => by rw [b]; exact e i⟩
  let J := G.ring staff alike tie same
  have k (o : J.Other) (x : (J.runBy o).circle.Secrets) (r : Ring.Rules x) := ((Ring.rulesServeOnce (J := J.taking T) formed ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩ quiet (tied o x r)
    (other := ⟨o.provider, o.tables, o.rule⟩) (x := x)).1 r).2
  have a := k o x r; have b := k o' x' r'
  exact ⟨a.lookAlike b, fun asked => (Proof.watchers a b).2 (fun m => PMF.pure ((m, [], m.2.map fun _ => ([], [])), ())) fun b none => ⟨Proof.unheard (asked · |>.1) x.own b none, Proof.unheard (asked · |>.2) x'.own b none⟩⟩
end KL.Final.Group
