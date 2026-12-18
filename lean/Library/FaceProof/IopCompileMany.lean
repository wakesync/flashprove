-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopCompileMany.lean: many proofs and many answers, on a family of protocols and on a family of interactive oracle proofs, from the theorems on one protocol.
-/
import FaceProof.RoundManyVerdicts
import FaceProof.IopCompile

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace FlashProve.Compiler.Proof

theorem verdictsAdaptive_reading {Files : Type} {bitCheck : BitCheck} {Weights Safeguard : Type} (read : Files → bitCheck.ClientFiles) {variants}
    {first : Commitment → QueryLog → Option Weights} {second : Commitment → QueryLog → Option Safeguard} {IsRight} {ε : ℕ → ℕ → ℝ≥0∞}
    (sound : VerdictsSoundAdaptiveAtEach bitCheck variants first second IsRight ε) :
    VerdictsSoundAdaptiveAtEach ⟨Files, bitCheck.Shared, bitCheck.Evidence, bitCheck.Reading, fun files => bitCheck.shared (read files), fun files => bitCheck.slot (read files),
      fun c prompt output files => bitCheck.check c prompt output (read files), bitCheck.read⟩ variants first second IsRight ε := by
  intro cq pq n St com hc provider hp
  let other : BitCheck := ⟨Files, bitCheck.Shared, bitCheck.Evidence, bitCheck.Reading, fun files => bitCheck.shared (read files), fun files => bitCheck.slot (read files),
    fun c prompt output files => bitCheck.check c prompt output (read files), bitCheck.read⟩
  let f (x : List Token × List Token × Files × bitCheck.Evidence) : List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence := (x.1, x.2.1, read x.2.2.1, x.2.2.2)
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (sound cq pq n St com hc (fun s => (provider s).map f fun _ r => r) fun s => (hp s).map _ _)
  show eventProbability ((com.withQueryLog.bind fun a => ((provider a.1.2).interact (other.answer variants a.1.1)).bind fun r =>
      .done (first a.1.1.1 a.2, second a.1.1.2 a.2, r)).run h) _ ≤
    eventProbability ((com.withQueryLog.bind fun a => (((provider a.1.2).map f fun _ r => r).interact (bitCheck.answer variants a.1.1)).bind fun r =>
      .done (first a.1.1.1 a.2, second a.1.1.2 a.2, r)).run h) _
  rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
  refine ManyProofsKit.ep_bind_le fun a => ?_
  rw [ep_map, ep_map]
  refine AdaptiveParty.interact_move f (fun _ r => r) h _ _ (fun _ => rfl) _ _ _ ?_
  rintro r ⟨p, o, files, evidence, each, readings, variant, mem, rest⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.1 mem
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e
  exact ⟨p, o, read files, evidence, each, readings, variant, List.mem_map.2 ⟨_, hx, Prod.ext rfl e'⟩, rest⟩

open Protocols
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}
  (provers : Provers family Secrets Tape) (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles family Tape) (provider : T.Provider) {mode : T.Mode} {decode : Oracle → Option T.Weights} {decode' : Oracle → Option Safeguard}
  {error : Errors} {queries : ℕ}

theorem family_soundAdaptive {claim} {sound : (family.protocol mode).RoundByRound decode decode' ((family.protocol mode).replyGoal claim) error}
    (regular : sound.Regular)
    (few : ∀ commitment prompt output proof, ((family.protocol mode).verify commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : (family.protocol mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ)
    (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAdaptiveAtEachWith ((Protocols.compile family provers nextToken claims other).system provider mode) (family.offline.model.extractor decode) claim
      variants (error.compiledForMany (queries + n * 35)) := by
  rw [extractor_shared mode]
  exact SoundAdaptiveAtEachWith.sameDecisions (A := Compiler.compile (family.protocol mode) (nextToken mode)
      ((family.shared mode).symm ▸ provers.sample.bind fun drawn => .done (family.randomness drawn) :
        RandomizedOracleAlgorithm (family.protocol mode).commitments.model.Randomness) fun _ _ _ _ => .done (family.proof mode other.noProof))
    (family.proof mode) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ w _ found holds => ⟨w, found, holds⟩) (compile_soundAdaptive regular few small variants fewVariants)

theorem family_verdictsAdaptive (bitChecking : BitChecking provers other) {textOnly IsRight}
    {sound : (family.protocol mode).RoundByRound decode decode' ((family.protocol mode).verdictGoal textOnly IsRight) error} (regular : sound.Regular)
    (few : ∀ commitments shared, ((compileBitCheck (family.protocol mode) textOnly).read commitments shared []).asExperimentStep.QueryBound queries)
    (small : (family.protocol mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    ∀ part ∈ family.offline.safeguard,
      VerdictsSoundAdaptiveAtEach ((compileBitChecked family provers nextToken claims other bitChecking).bitCheck mode textOnly) variants
        (family.offline.model.extractor decode) (part.extractor decode') IsRight (error.compiledForMany (queries + n * 35 + (family.protocol mode).slots * 34)) := by
  intro part mem
  obtain ⟨own, mine, same⟩ := safeguard_shared mode decode' part mem
  rw [extractor_shared mode, same]
  exact verdictsAdaptive_reading (bitCheck := compileBitCheck (family.protocol mode) textOnly) (family.proof mode)
    (bitCheck_soundAdaptive regular few small variants fewVariants mine)

end FlashProve.Compiler.Proof

namespace FlashProve.Iop.Proof.Family
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape) (provider : T.Provider) {mode : T.Mode} {errors : Errors}
  {bounds : Compiler.Errors} {queries : ℕ}

theorem soundAdaptive {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitment prompt output proof,
      ((compile family layout provers draws nextToken claims other).verify mode commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAdaptiveAtEachWith ((compile family layout provers draws nextToken claims other).system provider mode) (family.extractor layout) claim variants
      (bounds.compiledForMany (queries + n * 35)) :=
  let ⟨_, compiled, _⟩ := laidOutRoundByRound sound regular
  Compiler.Proof.family_soundAdaptive (provers.laidOut family layout draws) nextToken claims other provider compiled few small variants n fewVariants

theorem verdictsAdaptive (bitChecking : BitChecking (provers.laidOut family layout draws) other) {textOnly IsRight}
    (sound : (family.at mode).RoundByRound ((family.at mode).verdictGoal textOnly IsRight) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitments shared, ((compileBitChecked family layout provers draws nextToken claims other bitChecking).read mode commitments shared []).asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    VerdictsSoundAdaptiveAtEach ((compileBitChecked family layout provers draws nextToken claims other bitChecking).bitCheck mode textOnly) variants
      (family.extractor layout) (family.safeguardExtractor layout) IsRight (bounds.compiledForMany (queries + n * 35 + (family.at mode).slots * 34)) := by
  obtain ⟨_, compiled, _⟩ := laidOutRoundByRound sound regular
  have part := Option.get_mem bitChecking.hasSafeguard
  obtain ⟨scheme, mem, same⟩ := scheme_of family layout _ part
  have all := Compiler.Proof.family_verdictsAdaptive (provers.laidOut family layout draws) nextToken claims other bitChecking compiled few small variants n fewVariants _ part
  rw [same, show (family.at mode).extractSafeguard = scheme.extract from funext fun sampled => congrArg (fun found : Option (Scheme family.Name Safeguard) => found.bind (·.extract sampled)) mem] at all
  rwa [safeguardExtractor_eq layout mem]

end FlashProve.Iop.Proof.Family
