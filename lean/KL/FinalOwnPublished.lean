-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnPublished.lean: the statements of KL/Published where safeguard and routine follow the weights, with the simulator named ahead of them. -/
import KL.FinalOwnForms
noncomputable section
namespace KL.Published
open KL.Klv KL.Final FlashProve0160 FlashProve0160.Bridge FlashProve0160.AtEveryRequest
open FlashProve.Compiler (ProofFiles)
open FlashProve.Compiler.CodeToy.Argument (noFiles)
open scoped ENNReal Classical
/-- The text of ZeroKnowledgeWhere in FlashProve 0.16.0 after its first quantifier, at all requests. -/
def HidesBy {Told : Type} (system : ArgumentSystem) (simulator : AtEveryRequest.Simulator system.PublicParameters Told system.Proof) (told : system.Weights → Request → Told) (error : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (weights : system.Weights) (chooser : FlashProve0160.View system.Proof → Option Request), (∀ view request, chooser view = some request → True) →
    ∀ (queries : ℕ) (verifier : Commitment → MaliciousVerifier system.Proof) (proofCount : ℕ), (∀ commitment, (verifier commitment).QueryBound queries) →
      statisticalDistance (Prob (realExperiment system verifier chooser weights proofCount)) (eventProbability (AtEveryRequest.simulatedExperiment system simulator told verifier chooser weights proofCount)) ≤ error queries proofCount ∧
      eventProbability (AtEveryRequest.simulatedExperiment system simulator told verifier chooser weights proofCount) {view | ¬ view.queryLog.Consistent} = 0
/-- It is that text. -/
theorem hidesBy_isTheirs {Told : Type} (system : ArgumentSystem) (told : system.Weights → Request → Told) (error) : ZeroKnowledgeWhere system (fun _ => True) told error ↔ ∃ simulator, HidesBy system simulator told error := Iff.rfl
namespace Proof
def reading {A B B' P : Type} (simulator : AtEveryRequest.Simulator A B P) (read : B' → B) : AtEveryRequest.Simulator A B' P := ⟨simulator.State, simulator.start, simulator.answerQuery, fun s r t => simulator.simulateProof s r (read t)⟩
theorem named {B B' : Type} {system : VerifiableInference.ArgumentSystem} {simulator told error} (read : B' → B) (k : VerifiableInference.ZeroKnowledgeWhereBy system simulator (fun _ => True) (fun w r => read (told w r)) error) :
    HidesBy (toPublished system) (reading (toldSimulatorEquiv _ _ _ simulator) read) told error := fun weights chooser picks queries verifier n bound => by
  rw [show AtEveryRequest.simulatedExperiment (toPublished system) (reading (toldSimulatorEquiv _ _ _ simulator) read) told verifier chooser weights n =
      AtEveryRequest.simulatedExperiment (toPublished system) (toldSimulatorEquiv _ _ _ simulator) (fun w r => read (told w r)) verifier chooser weights n from
    congrArg (PMF.bind _) (funext fun a : Commitment × simulator.State => readTold_steps (toldSimulatorEquiv _ _ _ simulator) read (told weights) chooser _ _ _ _)]
  exact (hides_iff (fun _ => True) error
    (real := fun verifier chooser n => VerifiableInference.Prob (VerifiableInference.realExperiment system verifier chooser weights n))
    (made := fun verifier chooser n => VerifiableInference.AtEveryRequest.simulatedExperiment system simulator (fun w r => read (told w r)) verifier chooser weights n)
    (real' := fun verifier chooser n => Prob (realExperiment (toPublished system) verifier chooser weights n))
    (made' := fun verifier chooser n => AtEveryRequest.simulatedExperiment (toPublished system) (toldSimulatorEquiv _ _ _ simulator) (fun w r => read (told w r)) verifier chooser weights n)
    (fun verifier chooser n => prob_realExperiment system verifier chooser weights n)
    (fun verifier chooser n => toldSimulatedExperiment_eq system simulator _ verifier chooser weights n)).1 (k weights) chooser picks queries verifier n bound
section
open FlashProve FlashProve.Compiler VerifiableInference
theorem yesBehind {A : VerifiableInference.ArgumentSystem} {words model w a b} (k : VerifiableInference.Proof.Yes A w (words ++ a) b) : VerifiableInference.Proof.Yes (behind A words model) w a b := k
end
end Proof
variable {setup : Final.Setup} (scoreClass : ℕ) (head : List Token) (exact : scoreClass % 7 = 0) (standIn : Provider setup) (places : setup.Places)
include exact
theorem Proof.validBy (provider : Provider setup) (routines w a b) : setup.ValidOutput w (scoreClass :: head ++ a) b ↔ CanServe setup scoreClass head w a b ∧ (systemBy scoreClass head provider routines).IsModelOutput w a b := by
  have := validOutput_atExactClass setup w scoreClass exact (head ++ a) b
  simp only [List.append_assoc] at this
  exact ⟨fun v => ⟨v.1, this.1 v⟩, (·.elim this.2)⟩
end KL.Published
