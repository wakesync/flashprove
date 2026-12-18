-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The guarantee of "main judge" is that of "klv judge".

   Top.lean's lists of what is trusted and what isn't claimed hold here too. lowerJudge needn't be read.
   KL has judges in whole slots. A bit speaks of the text alone. Lower compares the statement with the sealed file's note, and takes start from
   KL.Entry.Judge.names on the served spec, as klv does. main puts together the judge's requests. The commitments must be told ahead. -/
import FV.Proof.JudgeGuarantee
import KL.FinalRequestPolicy
import KL.RequestJudge
namespace FV
open KL KL.Main
open Quick.Run (L)

example := @Final.OnRequests.judge_isTheVerifier
example := @Final.Judge.soundnessOnRequests
example := @Final.OnRequests.soundnessOfThePolicy
example := @Final.Judge.paired_isBit

/-- **The guarantee.** Suppose that "klv keep" has accepted a judge's files, "klv seal" its seals, and that programs and numbers are made from the file sealed and the statement.
Then the files are a judge of the form that KL's theorems ask for, and the seals have a tag. If the one-time proofs pass and the Rust answers on a text, they pass in KL too, and
the bit is paired with the text: it is 1 since the judge has no room, or else the lowest of a request with the answer's words that the Lean verifier accepts on the files given. -/
theorem judge_sound {pin texts certificates oneTimeNames batchNames statement build build' kept seals sealed start terms} {programs : fv.files.Programs}
    (keeps : Entry.Judge.keep pin texts certificates oneTimeNames batchNames statement build = some kept)
    (takes : Entry.sealingAll build' (Hash.blake false kept) kept seals = some sealed)
    (lowers : lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (own : lowerJudge sealed statement start = some (file terms)) :
    ∃ picked : Final.Once.BringsJudge, let judge := picked.1.judge
      (L (pinOf texts) = L pin ∧ picked.1.texts = texts ∧ judge.statement = statement ∧ picked.1.requestVerifier = judge.requestVerifier) ∧ judge.FormedOnce ∧
      ∃ tag : Tag, (let own := (L seals).take judge.kernel.ownLength; tag.1 = Klv.sealId judge.schedules.indexFrame own ++ (own.drop 32).take 32) ∧
      ∀ weights safeguard head head' text answer (batch : fv.files.Batch),
        fv.once.check programs.weights.deref weights = .ok head → fv.once.check programs.safeguard.deref safeguard = .ok head' →
        fv.judge.asked terms.deref text = .ok answer →
        let ids := (weights.commitment, safeguard.commitment); let tokens := text.val.map (·.val)
        let files receipt := ((batch.shared weights safeguard).files ids.2 receipt, Final.Links.files (weights.link.map file, safeguard.link.map file))
        (picked.1.onceHold ids (picked.1.kernel.stampAt picked.1.kernel.ownLength · (L seals)) (files .empty)).evaluate FlashProve.blake2b = true ∧
        (answer = none → judge.Paired start (fun _ _ _ => False) tokens true) ∧ ∀ last, fv.batch.check programs.batch.deref head.deref head'.deref batch = .ok last →
            ∀ c ∈ batch.clients.val, answer = some (c.prompt, c.output) → judge.Paired start (fun prompt reply reading => (judge.requestVerifier.verify ids ⟨prompt, reply, reading.2⟩
              ((((), tag), L seals, files (file c.receipt)), L (file c.opening))).evaluate FlashProve.blake2b = true) tokens (c.bits.val.testBit 0) :=
  Guarantee.judge keeps takes lowers own
end FV
