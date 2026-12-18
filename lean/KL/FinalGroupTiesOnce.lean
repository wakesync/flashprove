-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalGroupTiesOnce.lean: the programs' yeses give the premises on twins and forms under all keys. After KL/FinalGroupTies. -/
import KL.FinalGroupTies
import KL.FinalOnceOneIndex
import KL.FinalRootOnceExit
import KL.FinalRootShownOnce
namespace KL.Final
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
/-- klo passed a twin to this root, on the root's texts. -/
def Setup.PassedTwin (setup : Setup) (root : Bond.Root) : Prop := ∃ pin texts told own files stamp code, Once.TwinPassed setup pin texts root.proofs told own files stamp code ∧
  ∀ B, papers texts = .ok (B, true) → Bond.rootOf B (laidOf texts).1 root.proofs = root
theorem Setup.PassedTwin.formed {setup : Setup} {root} (passed : setup.PassedTwin root) (formed : setup.FormedOnce) : TwinFormed setup root := by
  obtain ⟨_, _, _, _, _, _, _, ⟨R, ⟨-, d, e, x, y, -⟩, taken, -⟩, same⟩ := passed
  obtain rfl : R = root := e.trans (same _ d)
  exact Proof.twinFormed formed taken ⟨y, by rw [x]⟩
/-- **Published roots whose draws are secret coins ask for no ID.** Such roots exist by published_isTheService. -/
theorem Ring.published_isNameless {J : Ring} {P : J.Published} (own : ∀ j, let K := (J.maker j).wide.stock (P j).hand; (P j).draw = withSalts K.draw K.trees K.leaves 32) : P.Nameless :=
  fun j _ => own j ▸ Star.Avoids.quiet (withSalts_noQuery ((Ridden.formed (J.maker j).each).1 (P j).hand).1 _ _ _)
namespace Group
variable {G : Group} (yes : G.Checked) (level : yes.rooted.Level) (apart : G.Apart)
include level apart
/-- **Under one root and all keys**: as grove; if the kits have the form that keys ask and klo passed each twin, the twins have that form too. -/
theorem Checked.groveOnce (root : Fin G.twins.roots) (twinOf : Fin (G.last + 1) → Fin G.twins.count) (twins : ∀ kit, G.twins.memberOf (twinOf kit) = kit ∧ G.twins.rootOf (twinOf kit) = root)
    (all : ∀ kit, ListsAll ((G.sets kit).setup 0) (G.twins.root (twinOf kit)))
    (noCollision : let bytes kit := (G.twins.root (twinOf kit)).bytes ((G.sets kit).setup 0).schedules ((G.sets kit).setup 0).layout; ∀ kit, hexDigest (bytes kit) = hexDigest (bytes 0) → bytes kit = bytes 0)
    (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0)) (passed : ∀ kit, ((G.sets kit).setup 0).PassedTwin (G.twins.root (twinOf kit))) :
    ∃ staff alike tie same, G.Runs staff tie ∧ ∃ tables,
    let V : Grove := ⟨G.last, G.masters, G.site staff, G.master, G.owner, G.owns, alike, tables, ((G.ring staff alike tie same).taking tables).ties, root, twinOf, fun kit => ⟨(twins kit).1, (twins kit).2, rfl⟩⟩
    V.ring.FormedOnce ∧ (∃ under, V.Checks under ∧ under.TwinsFormed) ∧ V.ring.HasRoom ∧ (∃ standIn : V.ring.circle.Secrets, standIn.Quiet ∧ Ring.Tied standIn) ∧ Nonempty (∀ weights, V.Crew weights) := by
  obtain ⟨staff, alike, tie, same, is, ⟨pairs, asked, s, shared⟩, T, y, room, quiet, tied⟩ := yes.stands level apart
  have taken e kit (k : G.twins.memberOf e = kit) : TakesRoot ((G.sets kit).setup 0) (G.twins.root e) := k ▸ (is.2 e).1 ▸ (tie e).accepted
  have frame kit : (G.twins.root (twinOf kit)).papers.guard.frame = (tie (G.twins.maker root)).root.papers.guard.frame := (is.2 _).1 ▸ (twins kit).2 ▸ congrArg (·.1.frame) (same (twinOf kit)).2
  refine ⟨staff, alike, tie, same, is, T, formed, ⟨⟨fun _ => 0, (G.twins.root <| twinOf ·), fun kit => taken _ kit (twins kit).1, fun kit => ⟨(frame kit).trans (frame 0).symm, noCollision kit⟩⟩, fun kit => ⟨(is.2 _).1.symm, all kit⟩,
    fun kit => (passed kit).formed ((formed.1 kit).2 0).1⟩, room, ⟨y, quiet, tied⟩, ⟨fun w => Nonempty.some ?_⟩⟩
  obtain ⟨U, k⟩ := shared w.1
  obtain ⟨o, x, ⟨r⟩, e⟩ := Ring.servedAt pairs asked k w.1 fun i j => (w.2 i).trans (w.2 j).symm
  exact ⟨⟨⟨o.provider, o.tables, o.rule⟩, x, fun i => congrArg (·.1) (e i), r⟩⟩
/-- **Beside judges, under all keys**: as court, with the premises of Court.onceRulesServe where all have the form that keys ask, short of a collision. -/
theorem Checked.courtOnce {judges : ℕ} (few : judges ≤ 16) (judge : Fin judges → Judge) (plans : Fin judges → Scrolls) (budget : Fin judges → LinkBudget)
    (runs : ∀ j, ∃ pin texts, ∃ report : Klp.Report, (papers texts = .ok ((judge j).schedules, true) ∧ laidBy (laidOf texts) = (judge j).layout) ∧ Klp.judged (judge j).certificates (judge j).oneTimeNames (judge j).batchNames (plans j) pin texts (judge j).statement = .some report ∧
      report.said ∧ (budget j).links ≤ min report.links (2 ^ 15) ∧ (budget j).batches ≤ report.serves) :
    ∃ staff alike tie same, ∃ provider : ∀ j, (judge j).Provider, (G.Runs staff tie ∧ ∀ j, (provider j).plans = plans j ∧ Nonempty ((judge j).Weights × (judge j).Safeguard)) ∧ ∃ tables,
    let J : Court := ⟨(G.ring staff alike tie same).taking tables, judges, judge, provider, budget⟩
    (J.HasRoom ∧ ∃ standIn : J.ring.circle.Secrets, standIn.Quiet ∧ Ring.Tied standIn) ∧ ((∀ kit, (G.sets kit).FormedOnce) → (∀ j, (judge j).FormedOnce) →
      Set.InjOn hexDigest {x | ∃ y, x ∈ onceNaming (J.half y)} → J.FormedOnce) :=
  let ⟨staff, alike, tie, same, P, is, T, k, _⟩ := yes.court level apart few judge plans budget runs
  ⟨staff, alike, tie, same, P, is, T, k, Court.formedOnce (J := ⟨(G.ring staff alike tie same).taking T, judges, judge, P, budget⟩) fun
    | .inl (i, g) => by obtain ⟨_, _, _, _, r, -⟩ := yes.lined i 0; have := tied_once r.named g; cases g <;> exact this
    | .inr (j, g) => by have := tied_once (judge j).listed.2.1 g; cases g <;> exact this⟩
end Group
end KL.Final
