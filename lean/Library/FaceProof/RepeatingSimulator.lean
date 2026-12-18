-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RepeatingSimulator.lean: a simulator that repeats its first answer to a repeated query is consistent against every verifier,
and has the law of the given simulator wherever that one is consistent with probability 1.
-/
import Face.ProofServiceOneByOne
import FaceProof.OneTheoremPrivacy

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference.ProofService
open AtEveryRequest

theorem mem_of_firstAnswer {log : QueryLog} {input : BitString} {old : Digest} (found : firstAnswer log input = some old) :
    (input, old) ∈ log := by
  obtain ⟨entry, first, rfl⟩ := Option.map_eq_some_iff.1 found
  have same : entry.1 = input := by simpa using List.find?_some first
  exact same ▸ List.mem_of_find?_eq_some first

theorem not_mem_of_firstAnswer {log : QueryLog} {input : BitString} (none : firstAnswer log input = none) (answer : Digest) :
    (input, answer) ∉ log := by
  intro mem
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 none) _ mem
  simp at this

/-- A consistent log stays consistent when the first answer is repeated, or a new query is answered. -/
theorem consistent_append {log : QueryLog} (consistent : log.Consistent) (input : BitString) (fresh : Digest) :
    QueryLog.Consistent (log ++ [(input, (firstAnswer log input).getD fresh)]) := by
  intro q a a' mem mem'
  rw [List.mem_append, List.mem_singleton] at mem mem'
  cases found : firstAnswer log input with
  | none =>
      rw [found] at mem mem'
      rcases mem with mem | mem <;> rcases mem' with mem' | mem'
      · exact consistent q a a' mem mem'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj mem'
        exact (not_mem_of_firstAnswer found _ mem).elim
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj mem
        exact (not_mem_of_firstAnswer found _ mem').elim
      · exact (congrArg Prod.snd mem).trans (congrArg Prod.snd mem').symm
  | some old =>
      rw [found] at mem mem'
      have first := mem_of_firstAnswer found
      rcases mem with mem | mem <;> rcases mem' with mem' | mem'
      · exact consistent q a a' mem mem'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj mem'
        exact consistent _ _ _ mem first
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj mem
        exact consistent _ _ _ first mem'
      · exact (congrArg Prod.snd mem).trans (congrArg Prod.snd mem').symm

variable {PP Told Proof : Type}

/-- The same for a simulator of an argument system. -/
def repeatingWith (simulator : SimulatorWithLeakage PP Told Proof) : SimulatorWithLeakage PP Told Proof where
  State := simulator.State × QueryLog
  start pp proofCount := (simulator.start pp proofCount).map fun started => (started.1, started.2, [])
  answerQuery state input := (simulator.answerQuery state.1 input).map fun answered =>
    let answer := (firstAnswer state.2 input).getD answered.1
    (answer, answered.2, state.2 ++ [(input, answer)])
  simulateProof state request told := (simulator.simulateProof state.1 request told).map fun made => (made.1, made.2, state.2)

variable (simulator : SimulatorWithLeakage PP Told Proof) (told : Request → Told) (chooser : View Proof → Option Request)

/-- Against every verifier, its log stays consistent. -/
theorem repeating_consistent (verifier : MaliciousVerifier Proof) : ∀ (remaining : ℕ) (view : View Proof) (state : simulator.State),
    view.queryLog.Consistent →
    ∀ final ∈ (AtEveryRequest.simulatedSteps (repeatingWith simulator) told chooser verifier remaining view (state, view.queryLog)).support,
      final.queryLog.Consistent := by
  induction verifier with
  | stop =>
      intro remaining view state consistent final mem
      rw [AtEveryRequest.simulatedSteps, PMF.mem_support_pure_iff] at mem
      exact mem ▸ consistent
  | query input next ih =>
      intro remaining view state consistent final mem
      rw [AtEveryRequest.simulatedSteps, PMF.mem_support_bind_iff] at mem
      obtain ⟨answered, made, mem⟩ := mem
      obtain ⟨inner, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 made
      exact ih _ remaining _ inner.2 (consistent_append consistent input inner.1) final mem
  | sample bound next ih =>
      intro remaining view state consistent final mem
      rw [AtEveryRequest.simulatedSteps, PMF.mem_support_bind_iff] at mem
      obtain ⟨draw, -, mem⟩ := mem
      exact ih draw remaining { view with randomSamples := view.randomSamples ++ [draw.val] } state consistent final mem
  | requestProof next ih =>
      intro remaining view state consistent final mem
      cases remaining with
      | zero =>
          rw [AtEveryRequest.simulatedSteps, PMF.mem_support_pure_iff] at mem
          exact mem ▸ consistent
      | succ remaining =>
          rw [AtEveryRequest.simulatedSteps] at mem
          cases chosen : chooser view with
          | none =>
              rw [chosen] at mem
              exact (PMF.mem_support_pure_iff _ _).1 mem ▸ consistent
          | some request =>
              rw [chosen] at mem
              obtain ⟨simulated, made, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
              obtain ⟨inner, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 made
              exact ih request inner.1 remaining { view with proofs := view.proofs ++ [(request, inner.1)] } inner.2 consistent final mem

/-- The log of a view only grows. -/
theorem log_grows (verifier : MaliciousVerifier Proof) : ∀ (remaining : ℕ) (view : View Proof) (state : simulator.State),
    ∀ final ∈ (AtEveryRequest.simulatedSteps simulator told chooser verifier remaining view state).support,
      ∀ entry ∈ view.queryLog, entry ∈ final.queryLog := by
  induction verifier with
  | stop =>
      intro remaining view state final mem
      rw [AtEveryRequest.simulatedSteps, PMF.mem_support_pure_iff] at mem
      exact mem ▸ fun _ h => h
  | query input next ih =>
      intro remaining view state final mem entry old
      rw [AtEveryRequest.simulatedSteps, PMF.mem_support_bind_iff] at mem
      obtain ⟨answered, -, mem⟩ := mem
      exact ih _ remaining _ _ final mem entry (List.mem_append_left _ old)
  | sample bound next ih =>
      intro remaining view state final mem
      rw [AtEveryRequest.simulatedSteps, PMF.mem_support_bind_iff] at mem
      obtain ⟨draw, -, mem⟩ := mem
      exact ih draw remaining { view with randomSamples := view.randomSamples ++ [draw.val] } state final mem
  | requestProof next ih =>
      intro remaining view state final mem
      cases remaining with
      | zero =>
          rw [AtEveryRequest.simulatedSteps, PMF.mem_support_pure_iff] at mem
          exact mem ▸ fun _ h => h
      | succ remaining =>
          rw [AtEveryRequest.simulatedSteps] at mem
          cases chosen : chooser view with
          | none =>
              rw [chosen] at mem
              exact (PMF.mem_support_pure_iff _ _).1 mem ▸ fun _ h => h
          | some request =>
              rw [chosen] at mem
              obtain ⟨simulated, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
              exact ih request simulated.1 remaining { view with proofs := view.proofs ++ [(request, simulated.1)] } simulated.2 final mem

theorem bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β} (same : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases zero : p a = 0
  · rw [zero, zero_mul, zero_mul]
  · rw [same a ((PMF.mem_support_iff _ _).2 zero)]

/-- Where the given simulator's log is consistent on every path, repeating changes nothing. -/
theorem repeating_eq (verifier : MaliciousVerifier Proof) : ∀ (remaining : ℕ) (view : View Proof) (state : simulator.State),
    (∀ final ∈ (AtEveryRequest.simulatedSteps simulator told chooser verifier remaining view state).support, final.queryLog.Consistent) →
    AtEveryRequest.simulatedSteps (repeatingWith simulator) told chooser verifier remaining view (state, view.queryLog) =
      AtEveryRequest.simulatedSteps simulator told chooser verifier remaining view state := by
  induction verifier with
  | stop =>
      intro remaining view state _
      rw [AtEveryRequest.simulatedSteps, AtEveryRequest.simulatedSteps]
  | query input next ih =>
      intro remaining view state consistent
      rw [AtEveryRequest.simulatedSteps, AtEveryRequest.simulatedSteps] at *
      refine (PMF.bind_map _ _ _).trans (bind_congr_support _ fun answered made => ?_)
      have onward : ∀ final ∈ (AtEveryRequest.simulatedSteps simulator told chooser (next answered.1) remaining
          { view with queryLog := view.queryLog ++ [(input, answered.1)] } answered.2).support, final.queryLog.Consistent :=
        fun final mem => consistent final ((PMF.mem_support_bind_iff _ _ _).2 ⟨answered, made, mem⟩)
      have same : (firstAnswer view.queryLog input).getD answered.1 = answered.1 := by
        cases found : firstAnswer view.queryLog input with
        | none => rfl
        | some old =>
            obtain ⟨final, mem⟩ := (AtEveryRequest.simulatedSteps simulator told chooser (next answered.1) remaining
              { view with queryLog := view.queryLog ++ [(input, answered.1)] } answered.2).support_nonempty
            have grows := log_grows simulator told chooser _ remaining _ _ final mem
            exact onward final mem input old answered.1 (grows _ (List.mem_append_left _ (mem_of_firstAnswer found)))
              (grows _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
      show AtEveryRequest.simulatedSteps (repeatingWith simulator) told chooser (next ((firstAnswer view.queryLog input).getD answered.1)) remaining
        { view with queryLog := view.queryLog ++ [(input, (firstAnswer view.queryLog input).getD answered.1)] }
        (answered.2, view.queryLog ++ [(input, (firstAnswer view.queryLog input).getD answered.1)]) = _
      rw [same]
      exact ih answered.1 remaining { view with queryLog := view.queryLog ++ [(input, answered.1)] } answered.2 onward
  | sample bound next ih =>
      intro remaining view state consistent
      rw [AtEveryRequest.simulatedSteps, AtEveryRequest.simulatedSteps] at *
      refine bind_congr_support _ fun draw made => ?_
      exact ih draw remaining { view with randomSamples := view.randomSamples ++ [draw.val] } state
        fun final mem => consistent final ((PMF.mem_support_bind_iff _ _ _).2 ⟨draw, made, mem⟩)
  | requestProof next ih =>
      intro remaining view state consistent
      cases remaining with
      | zero => rw [AtEveryRequest.simulatedSteps, AtEveryRequest.simulatedSteps]
      | succ remaining =>
          rw [AtEveryRequest.simulatedSteps, AtEveryRequest.simulatedSteps] at *
          cases chosen : chooser view with
          | none => rfl
          | some request =>
              rw [chosen] at consistent
              refine (PMF.bind_map _ _ _).trans (bind_congr_support _ fun simulated made => ?_)
              exact ih request simulated.1 remaining { view with proofs := view.proofs ++ [(request, simulated.1)] } simulated.2
                fun final mem => consistent final ((PMF.mem_support_bind_iff _ _ _).2 ⟨simulated, made, mem⟩)

/-! ## The experiments -/

variable (system : ArgumentSystem) {Told' : Type} (inner : SimulatorWithLeakage system.PublicParameters Told' system.Proof)
  (tells : system.Weights → Request → Told') (verifier : Commitment → MaliciousVerifier system.Proof)
  (picker : View system.Proof → Option Request) (weights : system.Weights) (proofCount : ℕ)

theorem repeatingExperiment_consistent :
    eventProbability (AtEveryRequest.simulatedExperiment system (repeatingWith inner) tells verifier picker weights proofCount)
      {view | ¬ view.queryLog.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun final mem bad => bad ?_)
  obtain ⟨started, made, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
  obtain ⟨first, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 made
  exact repeating_consistent inner (tells weights) picker (verifier first.1) proofCount ⟨first.1, [], [], []⟩ first.2
    (fun _ _ _ h => (List.not_mem_nil h).elim) final mem

theorem repeatingExperiment_eq
    (consistent : eventProbability (AtEveryRequest.simulatedExperiment system inner tells verifier picker weights proofCount)
      {view | ¬ view.queryLog.Consistent} = 0) :
    AtEveryRequest.simulatedExperiment system (repeatingWith inner) tells verifier picker weights proofCount =
      AtEveryRequest.simulatedExperiment system inner tells verifier picker weights proofCount := by
  have good := Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 consistent)
  refine (PMF.bind_map _ _ _).trans (bind_congr_support _ fun started made => ?_)
  exact repeating_eq inner (tells weights) picker (verifier started.1) proofCount ⟨started.1, [], [], []⟩ started.2
    fun final mem => not_not.1 (good ((PMF.mem_support_bind_iff _ _ _).2 ⟨started, made, mem⟩))

end VerifiableInference.ProofService
