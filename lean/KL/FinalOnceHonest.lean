-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceHonest.lean: klo seal takes the indexer's seal. After KL/FinalOnceSeal. -/
import KL.FinalOnceSeal
import KL.FinalRootOnceExit
import KL.FinalKeyedPlain
namespace KL
open KL.Klv KL.Hash KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L L_toByteArray)
/-- The tests of length, form and seal pass at the indexer's seal, and give its tag. -/
theorem Klv.stamp_honest {T : Papers} {S : System p128} {h A} (link) {a : ByteArray} (e : Fits T S {} h) (ahead : ∀ b, S.aheadTie false b = .ok (pick A b)) (F : S.FormedOnce) : let made := (S.indexerOnce h.indexFrame).evaluate (hashBy true); let stamp := stamped h.indexFrame a
    L a = made.sealed → (stamp.size = h.stampLength ∧ (L stamp).take 64 = made.tag.1 ∧ (L stamp).drop 64 = made.sealed) ∧ (h.slim.sealed (h.cut false A) link (L stamp)).isSome ∧ Entry.stampPasses T.kinds h.slim (h.cut false A) stamp := by
  intro made stamp own
  obtain ⟨long, taken, -⟩ := F.honest h.indexFrame (hashBy true)
  obtain ⟨x, near⟩ := Option.isSome_iff_exists.1 F.has
  have near' : h.part.near = some x := e.2.2.1 ▸ near
  have size : S.onceSizes = (x.2.n, x.2.len, x.1) := by rw [Programs.onceSizes, near]; rfl
  simp only [System.unsealsOnce, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, idOf_eq] at taken
  obtain ⟨_, -, _, ⟨⟨id, point⟩, -⟩, ⟨sample, -, right⟩, -⟩ := taken
  change made.sealed.length = _ at long; change sealId _ made.sealed = made.tag.1.take 32 at id; change made.tag.1.drop 32 = (made.sealed.drop 32).take 32 at sample
  have bytes : L stamp = made.tag.1 ++ made.sealed := by rw [← List.take_append_drop 32 made.tag.1, ← id, sample, ← own]; simp [stamp, stamped, L]
  have head : (L stamp).take 64 = made.tag.1 := by rw [bytes, List.take_left' made.tag.2]
  have tail : (L stamp).drop 64 = made.sealed := by rw [bytes, List.drop_left' made.tag.2]
  have ops b : (pick (h.cut false A) b).ops = S.onceSteps b := (cut_ops near' b).1.trans (Programs.aheadTie_ok (ahead b)).2.ops
  have ends b : h.slim.ends false b = S.onceEnds b := by
    rw [show h.slim.ends false b = h.ends false b by obtain ⟨_, _, _, _, _, ⟨_, _ | _⟩, _, _ | ⟨_, _ | _⟩⟩ := h <;> cases b <;> rfl, Half.ends, e.2.2.2.2.1]; rfl
  have keyed b : (h.slim.keyed x.2.n x.1 made.sealed (h.cut false A) b).isSome := by
    obtain ⟨o, m, -⟩ := F.steps (answersIn x.1 made.sealed) b
    rw [size] at m; rw [Half.keyed, ops, show _ = some o from m]; rfl
  refine ⟨⟨?_, head, tail⟩, ?_, ?_⟩
  · rw [← show (L stamp).length = stamp.size by simp [L], bytes, List.length_append, made.tag.2, long, size, Half.stampLength, near', Option.elim_some]; dsimp only; omega
  · simp only [Half.sealed, show h.slim.part.near = _ from near', tail, head]
    rw [if_pos ⟨by rw [Programs.FormedOnce, ← ops, ← ops, ← ends, ← ends, ← e.2.2.1] at F; exact F, by rw [← sample, show sealId h.slim.indexFrame _ = _ from id, List.take_append_drop]⟩]
    obtain ⟨u, a⟩ := Option.isSome_iff_exists.1 (keyed false)
    rw [a, Option.bind_some, Option.isSome_map]; split; exacts [rfl, keyed true]
  rw [Entry.stampPasses, show (h.cut false A).1.ops = _ from ops false]
  have cut : L (stamp.extract 64 stamp.size) = made.sealed := (Seal.tail_eq ..).trans tail
  refine Bool.or_eq_true_iff.2 (.inr (Seal.checkOnce_of F.sizes (Final.Keyed.Proof.nodup (Act.opsOf_sane ..)) ((by simp [L] : (L _).length = _).symm.trans (cut ▸ long)) (cut ▸ point) (G := S.toGround) e.2.1 (fun i m => ?_)
    ((Function.update_of_ne (by decide) ..).trans (cut ▸ Function.update_self ..)) (cut ▸ right)))
  rw [Function.update_of_ne (F.off m).2, Function.update_of_ne (F.off m).1, F.seen_reads 0 0 i m, ← e.2.2.2.2.2.1, ← e.2.2.1]; rfl
namespace Final.Once
/-- **klo seal's tests of length, form and seal take the indexer's seal**, on what klo keep kept of a twin whose texts have the form. -/
theorem twinTakesTheHonestSeal (setup : Setup) {root : Bond.Root} {ready} (ahead : root.ahead setup.schedules setup.layout false () = some ready) (indexed : setup.kernel.hasIndex false) {a : ByteArray} :
    let kept := keptOf (root.on setup.schedules false) ready; let frame := setup.onceFrame false; let stamp := stamped frame a
    kept.formedOnce → root.papers.guard.part.near = none → L a = (((root.system setup.schedules false).model.indexerOnce frame).evaluate (endRule.on blake2b)).sealed →
      stamp.size = kept.papers.model.stampLength ∧ (kept.sealedOnce (L stamp) []).isSome ∧ Entry.stampPasses kept.papers.kinds kept.papers.model kept.model stamp := by
  intro kept frame stamp form bare own
  have A := (prepared_safe (M := root.meaning setup.schedules false) (before_ok ahead).1).2.2.1 false false
  have e : Fits (root.on setup.schedules false) (root.system setup.schedules false).model {} setup.schedules.model := fits.2.1
  obtain ⟨u, fit, -⟩ := of_decide_eq_true form
  have near : setup.schedules.model.part.near.isSome := by revert indexed; obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> exact id
  obtain ⟨⟨size, -⟩, sealed, passes⟩ := stamp_honest kept.link e A (fit_formed e A near (fit near)).1 own
  refine ⟨size, ?_, passes⟩
  obtain ⟨x, s⟩ := Option.isSome_iff_exists.1 sealed
  rw [Kept.sealedOnce, if_pos u, show kept.papers.model.sealed kept.model kept.link (L stamp) = some x from s, Option.bind_some, Option.isSome_map, Half.sealed, show kept.papers.guard.part.near = none from bare]; rfl
attribute [local irreducible] readKept writeKept in
/-- klo keep tests that form. -/
theorem keptTwin_isFormed {statement tokens certificates pin twinPin texts twinTexts head kept} (keeps : Bond.keepTold statement tokens certificates pin twinPin texts twinTexts head = some kept) :
    ∃ root, Main.papers twinTexts = .ok (root, true) ∧ root.guard.part.near = none ∧ ∃ file ∈ readKept kept, file.formedOnce :=
  let ⟨_, B, d, _, _, _, bare, form⟩ := Bond.keepTold_eq _ _ _ _ _ _ _ keeps; ⟨B, d, bare, (Option.any_eq_true ..).1 form⟩
end Final.Once
end KL
