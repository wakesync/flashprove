-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalGroupTies.lean: the programs' yeses give the premises of the statements beside judges, and of 6 for kits under a root. -/
import KL.FinalTwinGroup
import KL.FinalKeyedCourt
import KL.FinalRootWholeKits
namespace KL.Final.Group
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
variable {G : Group} (yes : G.Checked) (level : yes.rooted.Level) (apart : G.Apart)
include level apart
theorem Checked.stands : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (J.Twins ∧ J.AsAsked ∧ ∃ s : ∀ kit, (G.sets kit).Safeguard, ∀ w : ∀ kit, (G.sets kit).Weights, ∃ T, J.Shared T fun kit => (w kit, s kit)) ∧
    ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, (J.taking tables).HasRoom ∧ standIn.Quiet ∧ Ring.Tied standIn := by
  obtain ⟨staff, alike, tie, same, is, room, asked, flat, stands⟩ := yes.ring
  obtain ⟨twins, one⟩ := flat level; obtain ⟨⟨s, common⟩, k⟩ := (yes.kept apart).shared (is.1 · |>.1)
  obtain ⟨T, y, quiet, tied⟩ := stands (.inl level)
  obtain ⟨all, e⟩ := one.spread 0 (staff 0).tables.model.blank; obtain ⟨U, shared⟩ := k s common all
  obtain ⟨o, x, ⟨a⟩, -⟩ := Ring.servedAt twins asked (staff := U) (x := fun i => (all i, s i)) shared all fun i j => (e i).trans (e j).symm
  exact ⟨staff, alike, tie, same, is, ⟨twins, asked, s, k s common⟩, T, y, ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩, quiet, tied o x a⟩
/-- **Beside judges**: with klq's yes on each, and budgets within the printed counts, the premises of the court's statements under keys hold where kits and judges have the form that keys ask. -/
theorem Checked.court {judges : ℕ} (few : judges ≤ 16) (judge : Fin judges → Judge) (plans : Fin judges → Scrolls) (budget : Fin judges → LinkBudget)
    (runs : ∀ j, ∃ pin texts, ∃ report : Klp.Report, (papers texts = .ok ((judge j).schedules, true) ∧ laidBy (laidOf texts) = (judge j).layout) ∧ Klp.judged (judge j).certificates (judge j).oneTimeNames (judge j).batchNames (plans j) pin texts (judge j).statement = .some report ∧
      report.said ∧ (budget j).links ≤ min report.links (2 ^ 15) ∧ (budget j).batches ≤ report.serves) :
    ∃ staff alike tie same, ∃ provider : ∀ j, (judge j).Provider, (G.Runs staff tie ∧ ∀ j, (provider j).plans = plans j ∧ Nonempty ((judge j).Weights × (judge j).Safeguard)) ∧ ∃ tables,
    let J : Court := ⟨(G.ring staff alike tie same).taking tables, judges, judge, provider, budget⟩
    (J.HasRoom ∧ ∃ standIn : J.ring.circle.Secrets, standIn.Quiet ∧ Ring.Tied standIn) ∧ ((∀ kit, (G.sets kit).Formed) → (∀ j, (judge j).Formed) → J.Formed) := by
  obtain ⟨staff, alike, tie, same, is, -, T, y, room, quiet, tied⟩ := yes.stands level apart
  have each j : ∃ P : (judge j).Provider, (P.plans = plans j ∧ Nonempty ((judge j).Weights × (judge j).Safeguard)) ∧ P.Renews (budget j) :=
    let ⟨_, _, _, u, v, said, a, b⟩ := runs j; let ⟨y, _, P, e, _, _, _, k⟩ := Judge.plansChecker_givesProvider u v said; ⟨P, ⟨e, y⟩, k _ a b⟩
  choose P a b using each
  exact ⟨staff, alike, tie, same, P, ⟨is, a⟩, T, ⟨⟨room, few, b⟩, y, quiet, tied⟩, fun u v => ⟨u, v⟩⟩
/-- **Under one root**: if each kit has a twin to it, it lists all tensors, and its frame's digest doesn't collide, the premises of 6 for kits under a root on twins, room, stand-in and crews hold. -/
theorem Checked.grove (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count) (twins : ∀ kit, G.twins.memberOf (twinOf kit) = kit ∧ G.twins.rootOf (twinOf kit) = root)
    (all : ∀ kit, ListsAll ((G.sets kit).setup 0) (G.twins.root (twinOf kit)))
    (noCollision : let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, hexDigest (bytes kit) = hexDigest (bytes 0) → bytes kit = bytes 0) :
    ∃ staff alike tie same, G.Runs staff tie ∧ ∃ tables,
    let V : Grove := ⟨G.last, G.masters, G.site staff, G.master, G.owner, G.owns, alike, tables, ((G.ring staff alike tie same).taking tables).ties, root, twinOf, fun kit => ⟨(twins kit).1, (twins kit).2, rfl⟩⟩
    (∃ under, V.Checks under) ∧ V.ring.HasRoom ∧ (∃ standIn : V.ring.circle.Secrets, standIn.Quiet ∧ Ring.Tied standIn) ∧ Nonempty (∀ weights, V.Crew weights) := by
  obtain ⟨staff, alike, tie, same, is, ⟨pairs, asked, s, shared⟩, T, y, room, quiet, tied⟩ := yes.stands level apart
  have taken e kit (k : G.twins.memberOf e = kit) : TakesRoot ((G.sets kit).setup 0) (G.twins.root e) := k ▸ (is.2 e).1 ▸ (tie e).accepted
  have frame kit : (G.twins.root (twinOf kit)).papers.guard.frame = (tie (G.twins.maker root)).root.papers.guard.frame := (is.2 _).1 ▸ (twins kit).2 ▸ congrArg (·.1.frame) (same (twinOf kit)).2
  refine ⟨staff, alike, tie, same, is, T, ⟨⟨fun _ => 0, (G.twins.root <| twinOf ·), fun kit => taken _ kit (twins kit).1, fun kit => ⟨(frame kit).trans (frame 0).symm, noCollision kit⟩⟩, fun kit => ⟨(is.2 _).1.symm, all kit⟩⟩, room, ⟨y, quiet, tied⟩, ⟨fun w => Nonempty.some ?_⟩⟩
  obtain ⟨U, k⟩ := shared w.1
  obtain ⟨o, x, ⟨r⟩, e⟩ := Ring.servedAt pairs asked k w.1 fun i j => (w.2 i).trans (w.2 j).symm
  exact ⟨⟨⟨o.provider, o.tables, o.rule⟩, x, fun i => congrArg (·.1) (e i), r⟩⟩
end KL.Final.Group
