-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestJudge.lean: klv judge gives each request the bit of a request that the judge's verifier accepts. -/
import KL.FinalOnceJudgeRun
import KL.FinalRequestAny
import KL.RequestRun
namespace KL.Final.OnRequests
open KL.Klv KL.Bridge KL.Ends KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
attribute [local irreducible] DeterministicOracleAlgorithm.evaluate onSealedHeld verifyHeld in
theorem Proof.heard (judge : Judge) (tag sealed ids) (shared : Shared) (links log file) (same : (Thin.papers file).allows = judge.schedules.allows) (batch)
    (runs : @Judge.OnceAnswers judge ⟨false⟩ tag sealed ids { shared with batch } links (@onSealedHeld ⟨false⟩ log (some file) batch none)) {all x} (yes : (x, true) ∈ List.zip all (verifyHeld log (some file) batch none all []).1) :
    (judge.requestVerifier.verify ids x.request ((((), tag), L sealed, Shared.files { shared with batch } ids.2 x.client.2.2, links.files), L x.opening)).evaluate blake2b = true := by
  obtain e | ⟨_, ⟨⟩, -, e⟩ := (program_runsTheSteps log batch none).2 (some file) <;> rw [e] at yes
  · exact absurd (Final.Proof.zipped (f := fun _ => false) yes) nofun
  obtain ⟨a, u, v⟩ := byCalls_yes yes; obtain ⟨k, k'⟩ := runs [x.client] [x.opening]
  rw [k] at u; replace k' := congrFun k' x.veiled.slot; simp only [cond, v, List.map_cons, List.map_nil, Option.map_some] at k'
  refine (judge.follows.same ..).2 ⟨(congrFun same _).symm.trans a, u, ?_⟩
  erw [k']; rfl
/-- The proof in the files that klv judge reads: seals, held files, a batch, and a line's receipt and opening. -/
def _root_.KL.Final.Judge.proofIn (judge : Judge) (tag : KL.Tag) (sealed : ByteArray) (ids : Commitment × Commitment) (shared : Shared) (links : Links) (batch : ByteArray) (line : Entry.Sent) : judge.requestVerifier.Proof :=
  ((((), tag), L sealed, Shared.files { shared with batch } ids.2 line.receipt, links.files), L line.opening)
attribute [local irreducible] Entry.Judge.keep Entry.sealingAll Entry.holding Entry.held blake verifyHeld onSealedHeld in
/-- **Behind one's own keep, seal and hold, a bit of klv judge is paired with the request's text**: the judge has no room and the bit is 1, or its verifier accepts the proof in the files, on the request for this text with bits that begin so. -/
theorem judge_isTheVerifier {pin texts certificates oneTimeNames batchNames statement build kept mark sealed out} (keeps : Entry.Judge.keep pin texts certificates oneTimeNames batchNames statement build = some kept)
    (seals : Entry.sealingAll mark (blake false kept) kept sealed = some out) :
    ∃ judge : Judge, (L (pinOf texts) = L pin ∧ papers texts = .ok (judge.schedules, true) ∧ laidBy (laidOf texts) = judge.layout ∧ Entry.hashed texts judge.schedules ∧ judge.schedules.lists = []) ∧ judge.statement = statement ∧ judge.FormedOnce ∧
      ∃ tag, ∀ given log (ids : Commitment × Commitment) shared links mark, ∀ held ∈ Entry.holding given log ids.1 ids.2 shared links mark (blake false out) out,
        ∀ second, ∀ file ∈ Entry.held (some second) ids.1 ids.2 mark (blake false held) held, Entry.label (some second) = Entry.label (some statement) ∧ ∀ log start (batches : List (ByteArray × List Entry.Sent)) owns own bit,
          (own, some bit) ∈ List.zip owns (Entry.Judge.verify (Entry.Judge.within file.papers.terms statement) (Says.Judging.ofText statement).length start (batches.map fun b => (verifyHeld log (some file) b.1 none, b.2)) owns) →
          judge.Paired start (fun prompt reply reading => ∃ b ∈ batches, ∃ line ∈ b.2, (judge.requestVerifier.verify ids ⟨prompt, reply, reading.2⟩ (judge.proofIn tag sealed ids shared links b.1 line)).evaluate blake2b = true) (own.prompt ++ own.reply) bit := by
  obtain ⟨J, read, rfl, formed, tag, all⟩ := Once.keptSealedAndHeld_giveJudge (reads := ⟨false⟩) keeps seals
  refine ⟨J, read, rfl, formed, tag, fun given log ids f links mark held m second file u => ?_⟩
  obtain ⟨label, ⟨terms, same⟩, run⟩ := all given log ids f links mark held m second file u
  refine ⟨label, fun log start batches owns own bit a => ?_⟩; rw [terms] at a
  refine (Entry.Judge.verify_some a).imp_right (.imp_right (.imp_right fun ⟨_, m, s, i, _, yes, bit⟩ => ?_))
  obtain ⟨b, j, rfl⟩ := List.mem_map.1 m
  exact ⟨((), s.bits), ⟨b, j, s, i, Proof.heard J tag sealed ids f links log file same b.1 (run log b.1) yes⟩, bit⟩
end KL.Final.OnRequests
