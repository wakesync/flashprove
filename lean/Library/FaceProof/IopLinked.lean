-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopLinked.lean: soundness of the compiled proof system with links, and the queries of its check at every setup.
-/
import Face.IopCompileLinks
import Face.Final.FurtherIopCompileHides
import Face.ServiceBudget
import FaceProof.AdaptiveEachMove
import Face.ReleasedReply
import Plain.Quick.QLib_c
import QuickProof.RunHash
import FaceProof.NoiseGumbel
import FaceProof.OneTheoremBinding
import FaceProof.OneTheoremPrivacy
import Quick.NzH
import Face.Final.FurtherLinkedRounds

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace FlashProve.Iop.Proof.Family
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape) (provider : T.Provider) {mode : T.Mode} {errors : Errors}
  {bounds : Compiler.Errors} {total : ℝ≥0∞} {queries : ℕ}

theorem soundWithLinks {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds) (links : (family.at mode).RegularLinks (layout.at family mode) errors total)
    (few : ∀ commitment prompt output proof, ((family.linked layout mode).check false commitment prompt output proof).run.asExperimentStep.QueryBound queries) :
    SoundForWith (withLinks ((compile family layout provers draws nextToken claims other).system provider mode) (family.verifyWithLinks layout mode))
      (family.extractor layout) claim (Errors.compiled { bounds with total } queries) :=
  by
  obtain ⟨_, compiled, -, linked⟩ := laidOutRoundByRound sound regular
  obtain ⟨linked⟩ := linked total links
  let made := (withLinks ((compile family layout provers draws nextToken claims other).system provider mode) (family.verifyWithLinks layout mode))
  exact Compiler.Proof.sound_reading (system := compileLinked (family.linked layout mode) _ _ _) id (sample := made.sampleCommitmentRandomness) (commit := made.commit)
    (prove := made.prove) (Final.compilerSoundWithLinks (protocol := family.linked layout mode) compiled linked few (nextToken mode)
      (draws.sample.bind fun drawn => .done (provers.randomness drawn, draws.salts drawn)) fun _ _ _ _ => .done (other.noProof, none, none))

theorem soundAtEachWithLinks {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds) (links : (family.at mode).RegularLinks (layout.at family mode) errors total)
    (few : ∀ commitment prompt output proof, ((family.linked layout mode).check false commitment prompt output proof).run.asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAtEachWith (withLinks ((compile family layout provers draws nextToken claims other).system provider mode) (family.verifyWithLinks layout mode))
      (family.extractor layout) claim variants (Errors.compiled { bounds with total } (queries + n * 35)) :=
  by
  obtain ⟨_, compiled, -, linked⟩ := laidOutRoundByRound sound regular
  obtain ⟨linked⟩ := linked total links
  let made := (withLinks ((compile family layout provers draws nextToken claims other).system provider mode) (family.verifyWithLinks layout mode))
  exact Compiler.Proof.soundAtEach_reading (system := compileLinked (family.linked layout mode) _ _ _) id (sample := made.sampleCommitmentRandomness)
    (commit := made.commit) (prove := made.prove) (Final.compilerSoundAtEachWithLinks (protocol := family.linked layout mode) compiled linked few small variants n
      fewVariants (nextToken mode) (draws.sample.bind fun drawn => .done (provers.randomness drawn, draws.salts drawn)) fun _ _ _ _ => .done (other.noProof, none, none))

theorem verdictsWithLinks {textOnly IsRight} (guarded : family.safeguard.isSome) (sound : (family.at mode).RoundByRound ((family.at mode).verdictGoal textOnly IsRight) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds) (links : (family.at mode).RegularLinks (layout.at family mode) errors total)
    (few : ∀ commitment prompt output proof, ((family.linked layout mode).check textOnly commitment prompt output proof).run.asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (right : ∀ weights safeguard prompt output verdict, ∀ variant ∈ variants prompt,
      IsRight weights safeguard variant output verdict → IsRight weights safeguard prompt output verdict) :
    VerdictsSound ((family.bitCheckWithLinks layout mode textOnly).trying variants) (family.extractor layout) (family.safeguardExtractor layout) IsRight
      (Errors.compiled { bounds with total } (queries + n * 35 + 34)) :=
  by
  obtain ⟨_, compiled, -, linked⟩ := laidOutRoundByRound sound regular
  obtain ⟨linked⟩ := linked total links
  obtain ⟨scheme, mem⟩ := Option.isSome_iff_exists.1 guarded
  have all := Final.compilerKeepsVerdictsWithLinks (protocol := family.linked layout mode) compiled linked few small variants n fewVariants right
    (scheme.dress layout.safeguard).salted (by show Option.map _ (Option.map _ family.safeguard) = _; rw [mem]; rfl)
  rw [show (family.at mode).extractSafeguard = scheme.extract from funext fun sampled =>
    congrArg (fun found : Option (Scheme family.Name Safeguard) => found.bind (·.extract sampled)) mem] at all
  rwa [safeguardExtractor_eq layout mem]

end FlashProve.Iop.Proof.Family
