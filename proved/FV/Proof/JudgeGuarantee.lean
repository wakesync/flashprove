-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The proof of TopJudge.lean. -/
import FV.Proof.Guarantee
import FV.Proof.Judge
import KL.FinalOnceJudgeHeads
namespace FV.Guarantee
open KL KL.Main
open Quick.Run (L)

attribute [local irreducible] VerifiableInference.DeterministicOracleAlgorithm.evaluate Klv.onSealed in
theorem judge {pin texts certificates oneTimeNames batchNames statement build build' kept seals sealed start terms} {programs : fv.files.Programs}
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
              ((((), tag), L seals, files (file c.receipt)), L (file c.opening))).evaluate FlashProve.blake2b = true) tokens (c.bits.val.testBit 0) := by
  obtain ⟨k, read, closed, accepts⟩ := lowered lowers
  obtain ⟨picked, reads, formed, ⟨same, listed, lists⟩, holds, tag, tagged, answers⟩ := Final.Once.Proof.onSealed_judge keeps takes read
  let judge := picked.1.judge
  refine ⟨picked, reads, formed, tag, tagged, fun weights safeguard head head' text answer batch one two asks => ?_⟩
  obtain ⟨long, said⟩ := Judge.asked_spec read (by rw [Tie.o_deref]; exact own) _ _ asks
  rw [same, ← reads.2.2.1] at said
  refine ⟨holds (_, _) _ _ (accepts _ _ _ _ batch one two).2.2, by rintro rfl; exact ⟨long, .inl ⟨said, rfl⟩⟩, fun _ three c mem e => ?_⟩
  subst e
  have seats := (Bool.and_eq_true_iff.1 closed).2
  obtain ⟨allowed, three⟩ := (accepts _ _ _ _ _ one two).2.1 three
  have passes := (accepts _ _ _ _ _ one two).1 three
  have yes := ((alone seats allowed passes).2.1 c mem).2
  obtain ⟨-, places, -, laid, -⟩ := passes
  obtain rfl : places = none := by simpa [lists] using laid.2.1.symm
  rw [← places_eq seats laid] at yes
  obtain ⟨u, v⟩ := answers ⟨false⟩ (weights.commitment, safeguard.commitment) (batch.shared weights safeguard) (weights.link.map file, safeguard.link.map file) [c.asked.client] [file c.opening]
  erw [yes] at u v
  replace v := congrFun v c.asked.veiled.slot
  refine ⟨long, .inr ⟨said.1, ((), c.bits.val), ?_, rfl⟩⟩
  rw [show judge.asking start _ = (c.request.prompt, c.request.reply) from Eq.symm said.2]
  refine (judge.follows.same ..).2 ⟨(congrFun listed _).symm.trans (allowed c mem), (List.head_eq_of_cons_eq u).symm, ?_⟩
  simp only [cond, List.map_cons, List.map_nil, Option.bind_some, List.lookup, beq_self_eq_true, Option.map_some] at v
  erw [v]; rfl
end FV.Guarantee
