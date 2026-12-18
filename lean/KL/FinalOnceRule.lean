-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceRule.lean: what the verifier under keys for batch and one-time files is made of, and its rounds. After KL/FinalKeyedRule. -/
import KL.FinalOnce

noncomputable section
namespace KL.Final.Once
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
/-- **The verifier under all keys.** It tests the batch's seal and those of the one-time programs, checks each one-time file under its key and each link at the tag, and goes on as the verifier under a key (Keyed.system_isCompiled) with the digests of these files kept.
Without a one-time index that is the library's check of links. Behind the indexers' seals, the keys' rounds are those of the system with the tags in its first bytes, once the true words are read in the place of their openings. -/
theorem system_isCompiled (files : PublicFiles) (places : files.Places) (tag : Tag) (sealed : Bytes) (prover : files.KeyedProver) : let S := files.kernel; let P := files.tagged.linked (places, tag); let own := sealed.take S.ownLength
    (files.onceSystem prover).commit = files.commit ∧
    (∀ commitments (proof : ProofFiles) links, files.outer.batch commitments ((places, tag), sealed, proof, links) = (do
      S.unseals files.indexFrame (places, tag) own
      S.takePacked files.onceFrame S.ownLength sealed
      let found ← Paths.resolve P.toProtocol P.links (S.onceAtPacked S.ownLength sealed) commitments proof links
      (files.sealing.key (places, tag) own).batch commitments found.1 found.2)) ∧
    (∀ commitments proof links, Paths.resolve P.toProtocol P.links (none, none) commitments proof links = P.resolve P.links commitments proof links) ∧
    (∀ made, Paths.held files.tagged (S.directOf made) = (Guarded.onceTagged S (S.tagsOf made)).taggedModes files.schedules.describe.length S.bareKinds id) ∧
    (files.FormedOnce → ∀ hash, files.outer.Honest hash (files.outer.make.evaluate hash)) :=
  ⟨rfl, fun _ _ _ => by simp only [Paths.Outer.batch, Paths.Outer.front, bind_assoc]; rfl, fun _ _ _ => rfl, Guarded.held_eq _ _ _ _, fun F h => Guarded.FormedOnce.honest _ _ _ _ _ F.2.1 h⟩
/-- **Round by round.** The proofs at all places, tags and seals are one family: each round errs by 2^-128 with work credited, each seal's sample by 2^-140, and all files of one check by 23/2^124 beside these, at each good string. -/
theorem rounds_areSound (setup : Setup) (formed : setup.FormedOnce) : ∃ clients front fronts, front = setup.schedules.describe.length ∧
    AnyFiles.Roster (Guarded.underAll (fun _ : Σ _ : Unit, setup.Places => setup.kernel) (·.2) clients front (fun _ => setup.indexFrame) fun _ => setup.onceFrame) (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140)) Final.Proof.Fine (Guarded.allPlace front fronts) fun _ _ _ => True :=
  let ⟨w, n, m, e, R⟩ := Proof.roster (Proof.alone formed) fun _ => (Final.Proof.checked setup.accepted).1.count.1; ⟨w, n, m, e (), R⟩
end KL.Final.Once
