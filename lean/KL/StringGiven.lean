-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StringGiven.lean: protocols with their string written in, and soundness when some hash values are prescribed.
-/
import KL.StringApart
import Face.FixedString
import FaceProof.RoundFinal
import FaceProof.RoundEach

set_option autoImplicit false
noncomputable section S0
open scoped ENNReal

namespace FlashProve.Compiler.Proof
open VerifiableInference

variable {Name Secret Weights Safeguard Verdict : Type}

/-- The committed secret's part of a protocol at one string: leaves, answers and rounds no longer read their first argument. -/
def _root_.FlashProve.Compiler.Committed.withString (part : Committed Name Secret) (string : List Bytes) : Committed Name Secret :=
  { part with leaf := fun _ => part.leaf string, answer := fun _ => part.answer string, rounds := fun _ => part.rounds string }

/-- The protocol at one string: it draws no string. -/
def _root_.FlashProve.Compiler.Protocol.withString (protocol : Protocol Weights Safeguard Verdict) (string : List Bytes) :
    Protocol Weights Safeguard Verdict :=
  { protocol with
    randomString := []
    model := protocol.model.withString string
    safeguard := protocol.safeguard.map (·.withString string)
    rounds := fun _ => protocol.rounds string }

variable {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard}
  {error : Errors}

/-- Round-by-round soundness at a good string, as that of the protocol with the string written in. No string is bad. -/
def _root_.FlashProve.Compiler.Protocol.RoundByRound.withString {goal : protocol.Goal}
    (sound : protocol.RoundByRound extract extract' goal error) {string : List Bytes} (good : sound.Good string) :
    (protocol.withString string).RoundByRound extract extract' goal { error with string := 0 } where
  Good _ := True
  Fixes _ := sound.Fixes string
  FixesSafeguard _ := sound.FixesSafeguard string
  Separates := sound.Separates
  SeparatesSafeguard := sound.SeparatesSafeguard
  sampleError := sound.sampleError
  sample := ⟨sound.sample.1, fun part' member => by
    obtain ⟨part, inside, rfl⟩ := Option.mem_map.1 member
    exact sound.sample.2 part inside⟩
  modelErrors := sound.modelErrors
  safeguardErrors := sound.safeguardErrors
  batchErrors := sound.batchErrors
  string := by
    refine le_of_eq ?_
    unfold chance eventProbability
    simp
  total := sound.total
  model _ _ := sound.model string good
  safeguard _ _ part' member := by
    obtain ⟨part, inside, rfl⟩ := Option.mem_map.1 member
    exact sound.safeguard string good part inside
  batch _ _ options data data' copy copy' slots holds holds' := by
    have same : ((protocol.withString string).safeguard.toList.map fun part => (part.copy.1, copy')) =
        protocol.safeguard.toList.map fun part => (part.copy.1, copy') := by
      show ((protocol.safeguard.map _).toList.map _) = _
      cases protocol.safeguard <;> rfl
    have some : (protocol.withString string).safeguard.isSome = protocol.safeguard.isSome := Option.isSome_map ..
    rw [same]
    simp only [some]
    exact sound.batch string good options data data' copy copy' slots holds
      fun part inside => holds' (part.withString string) (Option.mem_map_of_mem _ inside)

end FlashProve.Compiler.Proof
end S0

set_option autoImplicit false

set_option autoImplicit false
noncomputable section S2
open scoped ENNReal

namespace VerifiableInference

variable (values : BitString → Option Digest)

/-- **Soundness with prescribed hash values**: SoundForWith for a hash function that has these values and is uniform at all other inputs.
Committer, prover and verifier query this one function; committer and prover may depend on the values. The extractor reads the committer's
queries at the other inputs only. A query at an input with a prescribed value counts toward the bound. -/
def SoundForWithValues (system : ArgumentSystem) (extractor : Commitment → QueryLog → Option system.Weights)
    (claim : system.Weights → List Token → List Token → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm (Commitment × State)),
    committer.QueryBound committerQueries →
    ∀ prover : State → RandomizedOracleAlgorithm (List Token × List Token × system.Proof),
      (∀ state, (prover state).QueryBound proverQueries) →
      ProbWithValues values (do
          let ((commitment, state), queryLog) ← committer.withQueryLog
          let (prompt, output, proof) ← prover state
          let accepted ← (system.verify commitment prompt output proof).asExperimentStep
          pure (extractor commitment (withoutValues values queryLog), prompt, output, accepted))
        {(extracted, prompt, output, accepted) | accepted = true ∧ ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output}
        ≤ ε (committerQueries + proverQueries)

/-- VerdictsSound in the same way. -/
def VerdictsSoundWithValues {Announced Weights Safeguard : Type} (bitCheck : BitCheck Announced)
    (extractor : Commitment → QueryLog → Option Weights) (extractor' : Announced → QueryLog → Option Safeguard)
    (IsRight : Weights → Safeguard → List Token → List Token → bitCheck.Reading → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries : ℕ) (State : Type)
    (committer : RandomizedOracleAlgorithm ((Commitment × Announced) × State)), committer.QueryBound committerQueries →
    ∀ prover : State → RandomizedOracleAlgorithm (List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence),
      (∀ state, (prover state).QueryBound proverQueries) →
      ProbWithValues values (do
          let ((commitments, state), queryLog) ← committer.withQueryLog
          let (prompt, output, files, evidence) ← prover state
          let accepted ← (bitCheck.check commitments prompt output files).asExperimentStep
          let readings ← (bitCheck.read commitments (bitCheck.shared files) evidence).asExperimentStep
          pure (extractor commitments.1 (withoutValues values queryLog), extractor' commitments.2 (withoutValues values queryLog), prompt,
            output, accepted, readings (bitCheck.slot files)))
        {(extracted, extracted', prompt, output, accepted, reading) |
          accepted = true ∧ ∃ r ∈ reading, ¬ ∃ weights ∈ extracted, ∃ safeguard ∈ extracted', IsRight weights safeguard prompt output r}
        ≤ ε (committerQueries + proverQueries)

end VerifiableInference
end S2

set_option autoImplicit false
noncomputable section S3
open scoped Classical ENNReal

namespace FlashProve.Compiler.Proof
open VerifiableInference MeasureTheory

local notation "Alg" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm

variable {α β : Type} (values : BitString → Option Digest)

theorem evaluate_withValues (h : Hash) : ∀ x : Alg α, (x.withValues values).evaluate h = x.evaluate (hashWithValues values h)
  | .done _ => rfl
  | .query i k => by
    rw [DeterministicOracleAlgorithm.withValues]
    cases e : values i with
    | some a =>
      show ((k a).withValues values).evaluate h = (k (hashWithValues values h i)).evaluate (hashWithValues values h)
      rw [hashWithValues, e]; exact evaluate_withValues h (k a)
    | none =>
      show ((k (h i)).withValues values).evaluate h = (k (hashWithValues values h i)).evaluate (hashWithValues values h)
      rw [hashWithValues, e]; exact evaluate_withValues h (k (h i))

theorem run_withValues (h : Hash) : ∀ x : RA α, (x.withValues values).run h = x.run (hashWithValues values h)
  | .done _ => rfl
  | .query i k => by
    rw [RandomizedOracleAlgorithm.withValues]
    cases e : values i with
    | some a =>
      show ((k a).withValues values).run h = (k (hashWithValues values h i)).run (hashWithValues values h)
      rw [hashWithValues, e]; exact run_withValues h (k a)
    | none =>
      show ((k (h i)).withValues values).run h = (k (hashWithValues values h i)).run (hashWithValues values h)
      rw [hashWithValues, e]; exact run_withValues h (k (h i))
  | .sample _ k => congrArg (PMF.bind _) (funext fun d => run_withValues h (k d))

theorem queryBound_succ : ∀ {x : RA α} {n : ℕ}, x.QueryBound n → x.QueryBound (n + 1)
  | .done _, _, _ => trivial
  | .query _ _, 0, q => q.elim
  | .query _ k, _ + 1, q => fun d => queryBound_succ (x := k d) (q d)
  | .sample _ k, _, q => fun d => queryBound_succ (x := k d) (q d)

theorem queryBound_withValues : ∀ {x : RA α} {n : ℕ}, x.QueryBound n → (x.withValues values).QueryBound n
  | .done _, _, _ => trivial
  | .query _ _, 0, q => q.elim
  | .query i k, n + 1, q => by
    rw [RandomizedOracleAlgorithm.withValues]
    cases values i with
    | some a => exact queryBound_succ (queryBound_withValues (q a))
    | none => exact fun d => queryBound_withValues (q d)
  | .sample _ k, _, q => fun d => queryBound_withValues (x := k d) (q d)

theorem bind_done_bind {γ : Type} (c : RA α) (f : α → β) (k : β → RA γ) : (c.bind fun r => .done (f r)).bind k = c.bind fun r => k (f r) := by
  induction c with
  | done => rfl
  | query _ _ ih => exact congrArg _ (funext ih)
  | sample _ _ ih => exact congrArg _ (funext ih)

/-- An algorithm with its log under the hash function with the values, against the algorithm that is given them: the second logs no
query at a given value. -/
theorem run_log_withValues (h : Hash) : ∀ (a : RA α) {k k' : α × QueryLog → RA β},
    (∀ r log, (k (r, log)).run (hashWithValues values h) = (k' (r, withoutValues values log)).run h) →
    (a.withQueryLog.bind k).run (hashWithValues values h) = ((a.withValues values).withQueryLog.bind k').run h
  | .done r, _, _, e => e r []
  | .query i n, k, k', e => by
    show (((n (hashWithValues values h i)).withQueryLog.bind _).bind k).run (hashWithValues values h) = _
    rw [bind_done_bind, RandomizedOracleAlgorithm.withValues]
    cases v : values i with
    | some a =>
      have o : hashWithValues values h i = a := by rw [hashWithValues, v]; rfl
      rw [o]
      refine run_log_withValues h (n a) fun r log => (e r _).trans ?_
      rw [withoutValues, List.filter_cons_of_neg (by simp [v])]; rfl
    | none =>
      have o : hashWithValues values h i = h i := by rw [hashWithValues, v]; rfl
      rw [o]
      show _ = ((((n (h i)).withValues values).withQueryLog.bind _).bind k').run h
      rw [bind_done_bind]
      refine run_log_withValues h (n (h i)) fun r log => (e r _).trans ?_
      rw [withoutValues, List.filter_cons_of_pos (by simp [v])]; rfl
  | .sample _ n, _, _, e => congrArg (PMF.bind _) (funext fun d => run_log_withValues h (n d) e)

end FlashProve.Compiler.Proof
end S3

set_option autoImplicit false
noncomputable section S4
open scoped Classical ENNReal

namespace FlashProve.Compiler.Proof
open VerifiableInference MeasureTheory

local notation "Alg" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm

variable {α β : Type}

theorem run_step_bind (h : Hash) (k : α → RA β) : ∀ x : Alg α, (x.asExperimentStep.bind k).run h = (k (x.evaluate h)).run h
  | .done _ => rfl
  | .query i n => run_step_bind h k (n (h i))

theorem run_bind_congr (h h' : Hash) {x x' : RA α} {k k' : α → RA β} (e : x.run h = x'.run h') (f : ∀ a, (k a).run h = (k' a).run h') :
    (x.bind k).run h = (x'.bind k').run h' := by
  rw [run_bind, run_bind, e]; exact congrArg _ (funext f)

variable {system : ArgumentSystem} {e : Commitment → QueryLog → Option system.Weights} {ε : ℕ → ℝ≥0∞}

theorem sound_same {claim} (sample commit prove) (verify : Commitment → List Token → List Token → system.Proof → Alg Bool)
    (same : ∀ h c p o π, (verify c p o π).evaluate h = (system.verify c p o π).evaluate h)
    (sound : SoundForWith system e claim ε) :
    SoundForWith { system with sampleCommitmentRandomness := sample, commit := commit, prove := prove, verify := verify } e claim ε := by
  intro cq pq St com hc pr hp
  refine le_trans (le_of_eq ?_) (sound cq pq St com hc pr hp)
  rw [HashCore.Sh.Game.sound_form, HashCore.Sh.Game.sound_form]
  exact lintegral_congr fun h => congrArg (eventProbability · _) (run_bind_congr h h rfl fun a => run_bind_congr h h rfl fun v => by
    rw [run_step_bind, run_step_bind, same])

theorem verdicts_same {W S Announced ClientFiles Shared Evidence Reading : Type} (shared : ClientFiles → Shared) (slot : ClientFiles → ℕ)
    {check check' : Commitment × Announced → List Token → List Token → ClientFiles → Alg Bool}
    {read read' : Commitment × Announced → Shared → Evidence → Alg (ℕ → Option Reading)}
    {e : Commitment → QueryLog → Option W} {e' : Announced → QueryLog → Option S} {IsRight : W → S → List Token → List Token → Reading → Prop}
    (same : ∀ h c p o f, (check' c p o f).evaluate h = (check c p o f).evaluate h)
    (same' : ∀ h c s v, (read' c s v).evaluate h = (read c s v).evaluate h)
    (sound : VerdictsSound (⟨ClientFiles, Shared, Evidence, Reading, shared, slot, check, read⟩ : BitCheck Announced) e e' IsRight ε) :
    VerdictsSound (⟨ClientFiles, Shared, Evidence, Reading, shared, slot, check', read'⟩ : BitCheck Announced) e e' IsRight ε := by
  intro cq pq St com hc pr hp
  refine le_trans (le_of_eq ?_) (sound cq pq St com hc pr hp)
  exact lintegral_congr fun h => congrArg (eventProbability · _) (run_bind_congr h h rfl fun a => run_bind_congr h h rfl fun v => by
    refine (run_step_bind h _ _).trans (Eq.trans ?_ (run_step_bind h _ _).symm)
    rw [same]
    refine (run_step_bind h _ _).trans (Eq.trans ?_ (run_step_bind h _ _).symm)
    rw [same'])

end FlashProve.Compiler.Proof
end S4

set_option autoImplicit false
noncomputable section S5
open scoped Classical ENNReal

namespace FlashProve.Compiler.Proof
open VerifiableInference MeasureTheory

local notation "Alg" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm

variable (values : BitString → Option Digest) {system : ArgumentSystem} {e : Commitment → QueryLog → Option system.Weights} {ε : ℕ → ℝ≥0∞}

theorem run_step_withValues {α β : Type} (h : Hash) (x : Alg α) {k k' : α → RA β}
    (f : ∀ a, (k a).run (hashWithValues values h) = (k' a).run h) :
    (x.asExperimentStep.bind k).run (hashWithValues values h) = ((x.withValues values).asExperimentStep.bind k').run h := by
  rw [run_step_bind, run_step_bind, evaluate_withValues, f]

theorem sound_conditioned {claim : system.Weights → List Token → List Token → Prop}
    (sound : SoundForWith (system.withValues values) e claim ε) : SoundForWithValues values system e claim ε := by
  intro cq pq St com hc pr hp
  refine le_trans (le_of_eq ?_) (sound cq pq St (com.withValues values) (queryBound_withValues values hc)
    (fun state => (pr state).withValues values) fun state => queryBound_withValues values (hp state))
  exact lintegral_congr fun h => congrArg (eventProbability · _) (run_log_withValues values h com fun r log =>
    run_bind_congr _ _ (run_withValues values h _).symm fun v => run_step_withValues values h _ fun _ => rfl)

theorem verdicts_conditioned {W S Announced : Type} {bitCheck : BitCheck Announced} {e : Commitment → QueryLog → Option W}
    {e' : Announced → QueryLog → Option S} {IsRight : W → S → List Token → List Token → bitCheck.Reading → Prop}
    (sound : VerdictsSound (bitCheck.withValues values) e e' IsRight ε) : VerdictsSoundWithValues values bitCheck e e' IsRight ε := by
  intro cq pq St com hc pr hp
  refine le_trans (le_of_eq ?_) (sound cq pq St (com.withValues values) (queryBound_withValues values hc)
    (fun state => (pr state).withValues values) fun state => queryBound_withValues values (hp state))
  exact lintegral_congr fun h => congrArg (eventProbability · _) (run_log_withValues values h com fun r log =>
    run_bind_congr _ _ (run_withValues values h _).symm fun v => run_step_withValues values h _ fun _ =>
      run_step_withValues values h _ fun _ => rfl)

end FlashProve.Compiler.Proof
end S5
