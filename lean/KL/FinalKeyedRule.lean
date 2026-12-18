-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedRule.lean: under a key, the rule over kits and over files that are brought, and how the verifier comes from the compiler. -/
import KL.FinalKeyedAny
import KL.FinalKeyedSets
import KL.KeyedSlot
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
namespace Keyed
/-- **The verifier under a key is written around the compiler's checks.** Its protocol is the compiler's layout of the interactive oracle proof at first bytes with the tag; commitments, links and extractors are those without a key.
It tests the seal, checks the links, and runs the compiler's check of the batch with the key's rounds and the seal's root as one root more. Client and bit check then end as in the compiler; the bit check opens all slots or some.
These rounds are a laid-out oracle verifier, and behind a seal that is taken they are the protocol's once the true word is read in the place of its opening. -/
theorem system_isCompiled (files : PublicFiles) (places : files.Places) (tag : Tag) (sealed : Bytes) (prover : files.KeyedProver) :
    let S := files.kernel.tagged files.schedules.describe.length; let T := S.kinds files.kernel.bareKinds id; let P := files.tagged.linked (places, tag); let key := files.sealing.key (places, tag) sealed
    let run (rounds : List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Rounds P.Name P.Outcome) more commitments (found : ProofFiles × KeptDigests) :=
      Prod.snd <$> Paths.batchBy P.toProtocol (fun string options data data' transcript roots => letI := P.names; (rounds string options data data').run transcript (roots ++ more)) commitments found.1 found.2
    P = (Iop.Family.at (T := T) S.strings (places, tag)).laidOutWithLinks (Iop.FamilyLayout.at (T := T) S.strings S.spun (places, tag)) ∧
    (P.model, P.safeguard, P.links.model, P.links.safeguard) = (files.protocols.model, some files.safeguardPart, files.protocols.modelLink, files.protocols.safeguardLink) ∧ (files.keyedSystem prover).commit = files.commit ∧
    (∀ hash commitments found, Check.at hash (P.checkBatch commitments found.1 found.2) = Check.at hash (run P.rounds [] commitments found)) ∧
    (∀ commitment prompt output (proof : ProofFiles) links, let both := (commitment, proof.safeguardCommitment)
      (files.keyedSystem prover).verify commitment prompt output ((places, tag), sealed, proof, links) = files.keyedVerify commitment prompt output ((places, tag), sealed, proof, links) ∧
      files.sealing.check false commitment prompt output ((places, tag), sealed, proof, links) = (do
        files.kernel.unseals files.indexFrame (places, tag) sealed
        let found ← P.resolve P.links both proof links
        P.clientRest false prompt output proof (← run key.rounds [(key.name, key.shape, sealed.take 32)] both found))) ∧
    (∀ commitments (proof : ProofFiles) links evidence, let joined : files.KeyedProof := ((places, tag), sealed, proof, links)
      let batch := do
        files.kernel.unseals files.indexFrame (places, tag) sealed
        run key.rounds [(key.name, key.shape, sealed.take 32)] commitments (← P.resolve P.links commitments proof links)
      (∀ kept, P.bitCheck commitments proof evidence kept = P.checkBatch commitments proof kept >>= Paths.asBitsRead P.toProtocol evidence ∧ P.toProtocol.bitCheckSome commitments proof evidence kept = P.checkBatch commitments proof kept >>= P.toProtocol.readSome evidence) ∧
      ∀ hash, let at' {α} (check : Check α) := Check.at (endRule.on hash) check
        (∀ prompt output, (files.keyedBitCheck.check commitments prompt output joined).evaluate hash = ((files.keyedVerify commitments.1 prompt output joined).evaluate hash && decide (proof.safeguardCommitment = commitments.2))) ∧ ∀ slot,
        (files.keyedBitCheck.read commitments joined evidence).evaluate hash slot = ((at' (batch >>= Paths.asBitsRead P.toProtocol evidence)).bind (·.lookup slot)).map (places, ·) ∧
        (files.keyedBitCheckSome.read commitments joined evidence).evaluate hash slot = ((at' (batch >>= P.toProtocol.readSome evidence)).bind (·.lookup slot)).map (places, ·)) ∧
    (files.Formed → ∀ hash, let string := (drawString P.randomString).evaluate hash; ∀ options data data',
      (∃ verifier : Iop.Verifier ℕ _, key.rounds string options data data' = verifier.dress (files.kernel.batchLayout (Iop.isSecond options)) 0 0 0) ∧
      (Check.at hash (files.kernel.unseals files.indexFrame (places, tag) sealed) = some () →
        Paths.inline indexWord (column files.kernel.indexSizes.2.2 ((files.kernel.at string).trueWord places)) (key.rounds string options data data') = P.rounds string options data data')) := by
  refine ⟨rfl, rfl, rfl, fun h c found => (Paths.batch_eq ..).trans ?_, fun c p o π l => ⟨rfl, ?_⟩, fun c π l y => ⟨fun _ => ⟨rfl, rfl⟩, fun h => ⟨fun p o => ?_, fun i => ?_⟩⟩, fun F h o d d' => ⟨let ⟨v, e, _⟩ := (Guarded.Formed.calm F ..).2; ⟨v, e⟩, fun taken => Guarded.Formed.inlined_plain F _ (places, tag) ?_ ..⟩⟩
  · simp only [Paths.at_map, List.append_nil]
  · simp only [Paths.Sealing.check, Paths.Sealing.batch, Paths.Sealing.front, bind_assoc]; rfl
  · simp only [PublicFiles.keyedBitCheck, PublicFiles.keyedVerify, BitCheck.underRule, Paths.Sealing.bitCheck, evaluate_underRule, evaluate_bind, evaluate_pure, Bool.decide_and, Bool.decide_eq_true]
  · constructor <;> refine (congrFun ((evaluate_underRule ..).trans (evaluate_bind ..)) i).trans ?_ <;>
      simp only [Paths.Sealing.read, Paths.Sealing.readSome, Paths.Sealing.batch, Paths.Sealing.front, bind_assoc] <;> rfl
  · simp only [Guarded.unseals, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at taken
    obtain ⟨_, -, _, -, ⟨a, -, b⟩, -⟩ := taken
    rw [b, (Guarded.Formed.indexAt F ..).2, ← a]; rfl
end Keyed
end KL.Final
