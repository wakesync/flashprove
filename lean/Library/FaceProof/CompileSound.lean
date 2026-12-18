-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CompileSound.lean: the compiler's theorems on one protocol, carried to a family whose randomness and proofs are read through maps.
-/
import Face.Compile
import Face.Final.FurtherRoundEach

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace FlashProve.Compiler.Proof
theorem queryBound_map {α β : Type} (f : α → β) : ∀ (p : RandomizedOracleAlgorithm α) (n : ℕ), p.QueryBound n →
    (p.bind fun a => .done (f a)).QueryBound n
  | .done _, _, _ => trivial
  | .query _ _, 0, h => h.elim
  | .query _ k, n + 1, h => fun d => queryBound_map f (k d) n (h d)
  | .sample _ k, n, h => fun d => queryBound_map f (k d) n (h d)

theorem bind_map {α β γ : Type} (f : α → β) (k : β → RandomizedOracleAlgorithm γ) : ∀ p : RandomizedOracleAlgorithm α,
    (p.bind fun a => .done (f a)).bind k = p.bind fun a => k (f a)
  | .done _ => rfl
  | .query _ n => congrArg _ (funext fun d => bind_map f k (n d))
  | .sample _ n => congrArg _ (funext fun d => bind_map f k (n d))

theorem binds_reading {Secret Randomness Other : Type} {commit : Secret → Randomness → DeterministicOracleAlgorithm Commitment}
    {extractor ε} (read : Other → Randomness) (binds : Binds commit extractor ε) :
    Binds (fun secret randomness => commit secret (read randomness)) extractor ε := by
  intro sample cq pq St com hc opener ho
  have h := binds (sample.bind fun r => .done (read r)) cq pq St com hc
    (fun state => (opener state).bind fun opened => .done (opened.1, read opened.2)) fun state => queryBound_map _ _ _ (ho state)
  refine le_trans (le_of_eq (congrArg (Prob · _) (congrArg (com.withQueryLog.bind) (funext fun made => ?_)))) h
  exact (bind_map (fun opened : Secret × Other => (opened.1, read opened.2)) (fun opened => (commit opened.1 opened.2).asExperimentStep.bind fun recomputed =>
    .done (extractor made.1.1 made.2, made.1.1, opened.1, recomputed)) (opener made.1.2)).symm

variable {system : ArgumentSystem} {Files Drawn : Type} (read : Files → system.Proof)
  {sample : RandomizedOracleAlgorithm Drawn} {commit : system.Weights → Drawn → DeterministicOracleAlgorithm Commitment}
  {prove : system.Weights → Drawn → List Token → List Token → RandomizedOracleAlgorithm Files}
  {extractor : Commitment → QueryLog → Option system.Weights} {claim : system.Weights → List Token → List Token → Prop} {ε : ℕ → ℝ≥0∞}

/-- The system whose proofs are read through a map, with any honest side. -/
abbrev readThrough (system : ArgumentSystem) {Files Drawn : Type} (read : Files → system.Proof) (sample : RandomizedOracleAlgorithm Drawn)
    (commit : system.Weights → Drawn → DeterministicOracleAlgorithm Commitment)
    (prove : system.Weights → Drawn → List Token → List Token → RandomizedOracleAlgorithm Files) : ArgumentSystem :=
  ⟨system.Weights, Unit, fun _ => (), Drawn, Files, system.nextToken, sample, commit, prove, fun c prompt output proof => system.verify c prompt output (read proof)⟩

theorem sound_reading (sound : SoundForWith system extractor claim ε) : SoundForWith (readThrough system read sample commit prove) extractor claim ε := by
  intro cq pq St com hc prover hp
  have h := sound cq pq St com hc (fun state => (prover state).bind fun made => .done (made.1, made.2.1, read made.2.2))
    fun state => queryBound_map _ _ _ (hp state)
  refine le_trans (le_of_eq (congrArg (Prob · _) (congrArg (com.withQueryLog.bind) (funext fun first => ?_)))) h
  exact (bind_map (fun made : List Token × List Token × Files => (made.1, made.2.1, read made.2.2))
    (fun made => (system.verify first.1.1 made.1 made.2.1 made.2.2).asExperimentStep.bind fun accepted =>
      .done (extractor first.1.1 first.2, made.1, made.2.1, accepted)) (prover first.1.2)).symm

theorem verifyEach_reading (c : Commitment) (output : List Token) (proof : Files) : ∀ prompts : List (List Token),
    (readThrough system read sample commit prove).verifyEach c (prompts.map (·, output, proof)) = system.verifyEach c (prompts.map (·, output, read proof))
  | [] => rfl
  | prompt :: rest => congrArg (fun others : RandomizedOracleAlgorithm _ => (system.verify c prompt output (read proof)).asExperimentStep.bind fun accepted =>
      others.bind fun found => .done ((prompt, output, accepted) :: found)) (verifyEach_reading c output proof rest)

theorem soundAtEach_reading {variants} (sound : SoundAtEachWith system extractor claim variants ε) :
    SoundAtEachWith (readThrough system read sample commit prove) extractor claim variants ε := by
  intro cq pq St com hc prover hp
  have h := sound cq pq St com hc (fun state => (prover state).bind fun made => .done (made.1, made.2.1, read made.2.2))
    fun state => queryBound_map _ _ _ (hp state)
  refine le_trans (le_of_eq (congrArg (Prob · _) (congrArg (com.withQueryLog.bind) (funext fun first => ?_)))) h
  refine Eq.trans ?_ (bind_map (fun made : List Token × List Token × Files => (made.1, made.2.1, read made.2.2))
    (fun made => (system.verifyEach first.1.1 ((variants made.1).map (·, made.2.1, made.2.2))).bind fun checked =>
      .done (extractor first.1.1 first.2, checked)) (prover first.1.2)).symm
  refine congrArg (prover first.1.2).bind (funext fun made => ?_)
  exact congrArg (RandomizedOracleAlgorithm.bind · _) (verifyEach_reading read _ _ _ _)

theorem verdicts_reading {bitCheck : BitCheck} {Weights Safeguard : Type} (read : Files → bitCheck.ClientFiles) {first : Commitment → QueryLog → Option Weights}
    {second : Commitment → QueryLog → Option Safeguard} {IsRight} (sound : VerdictsSound bitCheck first second IsRight ε) :
    VerdictsSound ⟨Files, bitCheck.Shared, bitCheck.Evidence, bitCheck.Reading, fun files => bitCheck.shared (read files), fun files => bitCheck.slot (read files),
      fun c prompt output files => bitCheck.check c prompt output (read files), bitCheck.read⟩ first second IsRight ε := by
  intro cq pq St com hc prover hp
  have h := sound cq pq St com hc (fun state => (prover state).bind fun made => .done (made.1, made.2.1, read made.2.2.1, made.2.2.2))
    fun state => queryBound_map _ _ _ (hp state)
  refine le_trans (le_of_eq (congrArg (Prob · _) (congrArg (com.withQueryLog.bind) (funext fun start => ?_)))) h
  exact (bind_map (fun made : List Token × List Token × Files × bitCheck.Evidence => (made.1, made.2.1, read made.2.2.1, made.2.2.2))
    (fun made => (bitCheck.check start.1.1 made.1 made.2.1 made.2.2.1).asExperimentStep.bind fun accepted =>
      (bitCheck.read start.1.1 (bitCheck.shared made.2.2.1) made.2.2.2).asExperimentStep.bind fun readings =>
      .done (first start.1.1.1 start.2, second start.1.1.2 start.2, made.1, made.2.1, accepted, readings (bitCheck.slot made.2.2.1))) (prover start.1.2)).symm

section family
variable {T : ServiceTypes} {Safeguard Verdict Secrets Found : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}

theorem extractor_shared (mode : T.Mode) (decode : Oracle → Option Found) :
    family.offline.model.extractor decode = (family.protocol mode).model.extractor decode :=
  by rw [← family.shared mode]; rfl

theorem safeguard_shared (mode : T.Mode) (decode : Oracle → Option Found) : ∀ part ∈ family.offline.safeguard,
    ∃ own ∈ (family.protocol mode).safeguard, part.extractor decode = own.extractor decode := by
  rw [← family.shared mode]
  exact fun part mem => ⟨part, mem, rfl⟩

theorem publish_congr {Weights : Type} {a b : Protocol Weights Safeguard Verdict} (same : a = b) {x : a.Committers} {y : b.Committers} (held : x ≍ y) :
    a.publish x = b.publish y := by
  subst same; rw [eq_of_heq held]

theorem publish_shared (provers : Provers family Secrets Tape) (mode : T.Mode) (secrets : Secrets) (randomness : T.Randomness) :
    family.offline.publish (provers.offline secrets randomness) = provers.release mode secrets randomness :=
  (publish_congr (family.shared mode) (provers.shared mode secrets randomness)).symm

open Protocols
variable (provers : Provers family Secrets Tape) (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles family Tape) (provider : T.Provider) {mode : T.Mode} {decode : Oracle → Option T.Weights} {decode' : Oracle → Option Safeguard}
  {error : Errors} {queries : ℕ}

theorem family_sound {claim} {sound : (family.protocol mode).RoundByRound decode decode' ((family.protocol mode).replyGoal claim) error}
    (regular : sound.Regular)
    (few : ∀ commitment prompt output proof, ((family.protocol mode).verify commitment prompt output proof).asExperimentStep.QueryBound queries) :
    SoundForWith ((Protocols.compile family provers nextToken claims other).system provider mode) (family.offline.model.extractor decode) claim
      (error.compiled queries) := by
  rw [extractor_shared mode]
  let made := (Protocols.compile family provers nextToken claims other).system provider mode
  exact sound_reading (system := Compiler.compile _ _ _ _) (family.proof mode) (sample := made.sampleCommitmentRandomness) (commit := made.commit)
    (prove := made.prove) (Final.compilerSound regular few (nextToken mode) ((family.shared mode).symm ▸ provers.sample.bind fun drawn => .done (family.randomness drawn) :
      RandomizedOracleAlgorithm (family.protocol mode).commitments.model.Randomness) fun _ _ _ _ => .done (family.proof mode other.noProof))

theorem family_soundAtEach {claim} {sound : (family.protocol mode).RoundByRound decode decode' ((family.protocol mode).replyGoal claim) error}
    (regular : sound.Regular)
    (few : ∀ commitment prompt output proof, ((family.protocol mode).verify commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : (family.protocol mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ)
    (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAtEachWith ((Protocols.compile family provers nextToken claims other).system provider mode) (family.offline.model.extractor decode) claim
      variants (error.compiled (queries + n * 35)) := by
  rw [extractor_shared mode]
  let made := (Protocols.compile family provers nextToken claims other).system provider mode
  exact soundAtEach_reading (system := Compiler.compile _ _ _ _) (family.proof mode) (sample := made.sampleCommitmentRandomness) (commit := made.commit)
    (prove := made.prove) (Final.compilerSoundAtEach regular few small variants n fewVariants (nextToken mode)
      ((family.shared mode).symm ▸ provers.sample.bind fun drawn => .done (family.randomness drawn) :
        RandomizedOracleAlgorithm (family.protocol mode).commitments.model.Randomness) fun _ _ _ _ => .done (family.proof mode other.noProof))

theorem family_verdicts (bitChecking : BitChecking provers other)
    {textOnly IsRight}
    {sound : (family.protocol mode).RoundByRound decode decode' ((family.protocol mode).verdictGoal textOnly IsRight) error} (regular : sound.Regular)
    (few : ∀ commitments prompt output proof,
      ((compileBitCheck (family.protocol mode) textOnly).check commitments prompt output proof).asExperimentStep.QueryBound queries)
    (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (right : ∀ weights safeguard prompt output verdict, ∀ variant ∈ variants prompt,
      IsRight weights safeguard variant output verdict → IsRight weights safeguard prompt output verdict) :
    ∀ part ∈ family.offline.safeguard,
      VerdictsSound (((compileBitChecked family provers nextToken claims other bitChecking).bitCheck mode textOnly).trying variants)
        (family.offline.model.extractor decode) (part.extractor decode') IsRight (error.compiled (queries + n * 35 + 34)) := by
  intro part mem
  obtain ⟨own, mine, same⟩ := safeguard_shared mode decode' part mem
  rw [extractor_shared mode, same]
  exact verdicts_reading (bitCheck := (compileBitCheck (family.protocol mode) textOnly).trying variants) (family.proof mode)
    (Final.compilerKeepsVerdictsTrying regular few variants n fewVariants right own mine)

theorem commit_congr {Weights : Type} {a b : Protocol Weights Safeguard Verdict} (same : a = b) {x : a.Committers} {y : b.Committers} (held : x ≍ y) :
    a.model.commit a.randomString x.model.secret x.model.randomness = b.model.commit b.randomString y.model.secret y.model.randomness := by
  subst same; rw [eq_of_heq held]

theorem checkClient_plain {Weights : Type} {protocol : Protocol Weights Safeguard Verdict} (plain : protocol.safeguard = none) (textOnly commitment prompt output)
    (files : ProofFiles) (other : Commitment) (weightsFile namesFile : Bytes) :
    protocol.checkClient textOnly commitment prompt output
        { files with safeguardCommitment := other, safeguardWeights := weightsFile, safeguardNames := namesFile } =
      protocol.checkClient textOnly commitment prompt output files := by
  simp only [Protocol.checkClient, Protocol.checkBatch, plain]

end family

end FlashProve.Compiler.Proof
