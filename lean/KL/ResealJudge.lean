-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ResealJudge.lean: the separators of KL/Reseal for a judge whose files name their indexes plainly (plainIndexes). -/
import KL.Reseal
import KL.FinalOnceJudgeAny
import KL.OnceJudge
namespace KL.Final.Reseal
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference Reseal.Proof
/-- **For a judge**: the same steps, on its texts. -/
def forJudge (src : Sources) (judge : Judge) : DeterministicOracleAlgorithm Seal := let T := judge.schedules; do
  pure (joined T (← side src T judge.layout judge.modelPart false) (← side src T judge.layout judge.part true) (← batch src T judge.statement))
theorem Proof.form_under {T : Papers} (M N a b c) : let S := T.guarded M; let U := (under T a b c).guarded N
    (S.Formed → U.Formed) ∧ (S.FormedOnce → U.FormedOnce) ∧ ∀ g, U.hasIndex g = (Tie.halfAt T g).part.near.isSome :=
  ⟨fun F => ⟨cast (by computes) F.1, cast (by computes) F.2, cast (by computes) F.3, cast (by computes) F.4, cast (by computes) F.5, cast (by computes) F.6, cast (by computes) F.7, cast (by computes) F.8⟩,
    fun F => ⟨fun | false => cast (by computes) (F.1 false) | true => cast (by computes) (F.1 true), cast (by computes) F.2⟩, fun | false | true => rfl⟩
variable {src : Sources} {judge : Judge} (read : papers src = .ok (judge.schedules, true) ∧ laidBy (laidOf src) = judge.layout ∧ Entry.hashed src judge.schedules ∧ judge.schedules.lists = [])
/-- The judge's files with these bytes. -/
def pickedJudge (bytes : Seal) : PickedJudge := { bytes with judge, texts := src, read }
include read
theorem Proof.judgeTied : firstTied src judge.schedules := by simpa [Entry.hashed] using read.2.2.1
theorem Proof.judge_eq (a b c) : (pickedJudge read (joined judge.schedules a b c)).schedules = under judge.schedules a b c := by
  simp only [PickedJudge.schedules, pickedJudge, joined, moved, under]; split; swap; · rfl
  rename_i e; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]; rfl
theorem judge_few : Few (forJudge src judge) 171 Any :=
  have few part m := (of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (judgeTied read)).1 part m)).1; have brief g := Tie.brief_of (tied_once judge.listed.2.1 g)
  Counted.step (side_few false (few 0 (by decide)) (brief false)) (fun _ _ => Counted.step (side_few true (few 1 (by decide)) (brief true))
    (fun _ _ => Counted.step (batch_few (few 2 (by decide)) (Tie.index_few (tied_few judge.listed.2.1))) (fun _ _ => Counted.done trivial) (by decide)) (by decide)) (by decide)
variable (plain : plainIndexes judge.schedules)
include plain
/-- **Under BLAKE2b it writes the judge's own bytes.** -/
theorem judge_atBlake : let T := judge.schedules; (forJudge src judge).evaluate blake2b = ⟨T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩ := by
  have a := judgeTied read; have b : tied judge.schedules judge.layout := (Judge.Proof.named judge).2.2.2; have c := judge.listed.2.1; have n := Judge.Proof.naming judge
  have x := side_own false a b c plain (n.2.2 _ rfl); have y := side_own true a b c plain (n.1 _ rfl)
  have z := batch_own (text := judge.statement) a c plain (n.2.1.trans (Option.elim_some ..)) Tie.index_blake
  simp only [forJudge, evaluate_bind, evaluate_pure, x, y, z, joined, moved, Tie.halfAt, Bool.false_eq_true, if_false, if_true]
/-- **Under every hash function its bytes pass the test of digests** and keep the form that keys ask. -/
theorem judge_passes (hash) : let picked := pickedJudge read ((forJudge src judge).evaluate hash); picked.onceTie.evaluate hash = true ∧ (judge.FormedOnce → picked.FormedOnce) := by
  have k := ties (laid := judge.layout) (h := hash) (digest := Tie.indexDigest judge.schedules) (part := judge.part) (whole := judge.statement) (model := judge.modelPart) (judgeTied read) judge.listed.2.1 plain
  simp only [forJudge, evaluate_bind, evaluate_pure]
  have i : around ((batch src judge.schedules judge.statement).evaluate hash).2.2 = around judge.schedules.indexFrame := by
    simp only [batch, evaluate_bind, evaluate_pure]; exact indexed_around (by simp only [Tie.indexDigest, evaluate_bind]; exact hexLength _)
  have once text g : around ((side src judge.schedules judge.layout text g).evaluate hash).2.2 = around (Tie.halfAt judge.schedules g).indexFrame := by
    simp only [side, evaluate_bind, evaluate_pure]; exact indexed_around (by simp only [Tie.onceDigest, evaluate_bind]; exact hexLength _)
  have u := once judge.modelPart false; have v := once judge.part true
  generalize (side src judge.schedules judge.layout judge.modelPart false).evaluate hash = a, (side src judge.schedules judge.layout judge.part true).evaluate hash = b, (batch src judge.schedules judge.statement).evaluate hash = c at k i u v ⊢
  refine ⟨?_, fun form => ?_⟩
  · rw [PickedJudge.onceTie, judge_eq]; simp only [Tie.onceTie, evaluate_bind, evaluate_pure, Bool.and_eq_true]; exact ⟨k.1, k.2 false, k.2 true⟩
  unfold PickedJudge.FormedOnce PickedJudge.onceFrame PickedJudge.kernel; rw [judge_eq]
  have s := form_under (T := judge.schedules) (judge.settings.meaning judge.schedules judge.layout (judge.settings.Asks judge.schedules)) (judge.settings.meaning judge.schedules judge.layout fun _ => True) a b c
  refine ⟨s.1 form.1, s.2.1 form.2.1, fun has x => (of_decide_eq_true plain).2.2 ((s.2.2 false).symm.trans (has false)) ((s.2.2 true).symm.trans (has true)) (u.symm.trans ((congrArg around x).trans v)), fun g has x => (plainHalf plain g ((s.2.2 g).symm.trans has)).2 ?_⟩
  cases g; exacts [u.symm.trans ((congrArg around x).trans i), v.symm.trans ((congrArg around x).trans i)]
end KL.Final.Reseal
