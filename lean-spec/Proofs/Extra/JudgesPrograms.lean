-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq
import Proofs.Extra.JudgesHear
import Proofs.Extra.JudgesKept
import Proofs.Surface.FileHash

/-! The programs that test a judge's files and plans. -/

open Statements Proofs.Judges

/-- Every judge of the implementation is one of the page's. -/
theorem Proofs.Judges.src_onto (judge : KL.Final.Judge) (formed : judge.FormedOnce) : ∃ J, src J = judge :=
  ⟨⟨judge.toFiles, judge.statement, judge, rfl, rfl, formed⟩, rfl⟩

theorem Proofs.Judges.judgeProgramRunsValidityChecks : delta% Statements.Was.judgeProgramRunsValidityChecks := by
  unfold Statements.ProofStrings.shared Statements.ProofStrings.links
  rewrite [Proofs.Surface.fileHash_eq, Standard.toByteArray_eq]
  intro raw description version kept first stores seals
  obtain ⟨judge, ⟨pinned, read⟩, stated, formed, hints, listed, tag, taken, held⟩ := kept_judge stores seals
  obtain ⟨J, rfl⟩ := src_onto judge formed
  refine ⟨Proofs.Surface.hashed pinned, J, read, stated, hints, listed, fun p => ?_⟩
  refine ⟨Proofs.Picked.takes_of (Proofs.Picked.raw_src raw (outers J p) taken).1 _ (.head _), fun C π given log => ?_⟩
  intro C' mark stored
  let b (l : List UInt8) : ByteArray := ⟨l.toArray⟩
  let files : KL.Klv.Shared := ⟨b π.weights.commitString, b π.weights.copy, b π.batch, b π.safeguard.commitString, b π.safeguard.copy⟩
  let links := (π.weights.link.map b, π.safeguard.link.map b)
  refine ⟨fun second m text file k => ?_, fun served plain text h => ?_⟩
  · obtain ⟨label, ⟨terms, allows, shut⟩, same⟩ := held given log (C, C') files links mark second m text file k
    refine ⟨(Proofs.Surface.label_iff ..).1 label, terms, ?_, fun log batch => ?_⟩; swap
    · rw [KL.Klv.verifyHeld_eq, show KL.Klv.shutHeld (some file) = some file from Option.filter_some_pos (by rw [shut]; rfl)]
      exact (congrArg (KL.Klv.byCalls · _) allows).trans (answers_of J raw p (f := { π with batch }) taken (@same log (b batch) ⟨false⟩))
    have passes := KL.Final.Once.Proof.holdPasses stores seals m (J := src J) read
    have back : (Quick.Run.L ∘ fun l : List UInt8 => (⟨l.toArray⟩ : ByteArray)) = id := rfl
    simp only [links, KL.Final.Links.files, Option.map_map, back, Option.map_id, id, KL.Final.PickedJudge.holdUnder, FlashProve.Compiler.Check.at_bind, FlashProve.Compiler.Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff] at passes
    obtain ⟨_, -, _, -, _, u, _, v, -⟩ := passes
    exact Proofs.Picked.published_of raw (outers J p) taken (C, C') π (byKernel% (Option.isSome_of_eq_some u)) ⟨(ownFrames J).protocols.safeguard.get rfl, byKernel% (Option.get_mem (o := (ownFrames J).protocols.safeguard) rfl), byKernel% (Option.isSome_of_eq_some v)⟩
  have refused := KL.Final.Once.sealedJudgesFilesAreRefused seals plain text log C C' files links
  exact ⟨(refused h).1, not_split seals plain _, not_sides seals plain _ _, fun second m D D' h' other => ⟨(refused _).2 given second m D D' h, not_joined seals plain m ..⟩⟩

open KL.Klv in
theorem Proofs.tails_of_renewals {T : Papers} {X : Scrolls} {n} (few : n + 2 ≤ X.spare T.pair / Scrolls.reads T.pair) (g) :
    symbolsOpened (listedOneTimeProgram T X g false).moves.1 1 + n * symbolsOpened (listedOneTimeProgram T X g true).moves.1 1 + 2 ≤ (halfOf T g).code.reach (halfOf T g).tail := by
  have one : 0 < Scrolls.reads T.pair := Nat.pos_of_ne_zero fun e => by rw [e, Nat.div_zero] at few; omega
  have all := (Nat.le_div_iff_mul_le one).1 few
  have link : symbolsOpened (listedOneTimeProgram T X g true).moves.1 1 ≤ Scrolls.reads T.pair := by
    refine le_of_eq_of_le (b := KL.asked ((T.pair.side g).link false).moves KL.given) ?_ ?_
    · rw [Counts.opened_eq]; cases g <;> rfl
    · cases g <;> simp [Scrolls.reads, KL.most]
  have room : X.spare T.pair ≤ (halfOf T g).code.reach (halfOf T g).tail - symbolsOpened (listedOneTimeProgram T X g false).moves.1 1 := by
    rw [Counts.opened_eq]
    cases g; exacts [(min_le_left ..).trans (Nat.sub_le_sub_left (Nat.le_add_left ..) _), (min_le_right ..).trans (Nat.sub_le_sub_left (Nat.le_add_left ..) _)]
  have := Nat.mul_le_mul_left n link
  rw [Nat.add_mul] at all; omega

theorem Proofs.Judges.programValidatesJudgeProverDescription : delta% Statements.Was.programValidatesJudgeProverDescription := by
  intro J texts read pin contents report runs yes
  simp only [KL.Klp.judged, KL.Main.pinned, read.1, read.2.1, Option.ite_none_right_eq_some, Option.some.injEq] at runs
  obtain ⟨-, rfl⟩ := runs
  simp only [KL.Klp.Report.yes, Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨ok, links, some, room⟩, -⟩, -⟩, h⟩ := yes
  refine ⟨⟨⟨contents, ok, 0, 0, 0⟩, rfl⟩, Counts.serves_eq .., some,
    (Counts.renews_eq ..).2 ⟨links, ⟨min_le_right .., (Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.div_mul_le_self ..)⟩, le_rfl⟩,
    ⟨_, _, takes_of_room J (start := none) (text := [_, _]) le_rfl room⟩, (KL.Klv.Scrolls.signsRead_some h).2, fun _ g few => Proofs.tails_of_renewals few g⟩
