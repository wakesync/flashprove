-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalKeyedShown
import Proofs.Existence.Tables
import Proofs.Keys.Top
import Proofs.Late.Upgrade
import Proofs.Prover.More

/-! The simulators for one choice of files can make packages later, and the leaks split. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Late
open Statements Proofs.Prover
open Proofs.Witnesses (src requestsOf)
open FlashProve.Compiler (Later.Seated Later.alone_good Later.linked_good)
open KL.Final (Afterwards.graded_good Afterwards.seated Afterwards.after Afterwards.slots Afterwards.node)

theorem told_parts (c : List (Option ℕ)) : c.zipIdx.map (·.1) = c ∧ c.zipIdx.map (·.1.isSome) = c.map (·.isSome) ∧ c.zipIdx.map (·.2) = List.range c.length :=
  ⟨by simp, List.ext_getElem (by simp) (by simp), by simp [List.range_eq_range']⟩

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope}

theorem some_simulator {I : Interface} {A B : Type} (published : I.Published) (file : I.BatchString) (package : I.Package) : ∃ _ : ServiceSimulator I A B, True :=
  ⟨⟨Unit, fun _ => PMF.pure (default, published, ()), fun _ _ => PMF.pure default, fun _ _ _ _ => PMF.pure (file, fun _ => package, ()), fun _ _ _ _ => PMF.pure (none, ())⟩, trivial⟩

theorem few_requests {i} {p : (files.parameters i).BatchLayout} {l} (a : (files.parameters i).Admitted p l) : l.length ≤ 2 ^ 32 := by
  refine a.1.trans (le_trans ?_ (KL.Final.Proof.checked (files.accepted i)).2.2.le)
  dsimp only [batchShapeOf]; split
  exacts [Nat.div_le_self .., le_rfl]

section
variable {P : HolographicProtocol} (H : HonestProvers P) (secrets : P.Secrets)

theorem bitsRead_splits {admits} (few : ∀ p (l : List ClientRequest), admits p l → l.length ≤ 2 ^ 32) :
    Splits (H.leakWithBits secrets) admits (fun _ => id) id :=
  ⟨fun _ _ => H.score secrets.1, fun p l => (List.range (P.maxBatchSize p)).map (P.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 l)),
    fun _ a => ⟨(List.length_map _).symm.trans_le (few _ _ a), rfl, rfl⟩⟩

theorem renewing_splits {admits : P.BatchLayout → _ → Prop} (few : ∀ p (l : List ClientRequest), admits p l → l.length ≤ 2 ^ 32) :
    Splits (H.renewingLeak secrets) (fun mode l => mode.elim (l = []) (admits · l)) (fun _ => id) id := by
  refine ⟨fun _ _ => H.score secrets.1, fun p l => p.elim [] fun p => (List.range (P.maxBatchSize p)).map (P.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 l)), ?_⟩
  rintro ⟨_ | p, members⟩ a
  · obtain rfl : members = [] := List.map_eq_nil_iff.1 a
    exact ⟨Nat.zero_le _, rfl, rfl⟩
  · exact ⟨(List.length_map _).symm.trans_le (few _ _ a), rfl, rfl⟩
end

theorem Splits.sigma {ι A B C : Type} {M : ι → Type} {leak : ∀ i, Batch (M i) → PMF (A × B)} {admits : ∀ i, M i → List ClientRequest → Prop}
    {tell : ∀ i, M i → List (C × ℕ) → A} {dec} (each : ∀ i, Splits (leak i) (admits i) (tell i) dec) :
    Splits (fun b : Batch (Σ i, M i) => leak b.mode.1 ⟨b.mode.2, b.members⟩) (fun m => admits m.1 m.2) (fun m => tell m.1 m.2) dec := by
  choose own aud k using each
  exact ⟨fun m => own m.1 m.2, fun m => aud m.1 m.2, fun b => k b.mode.1 ⟨b.mode.2, b.members⟩⟩

/-- The error for late corruptions fits in the implementation's rounding. -/
theorem copy_error {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) {k q : ℕ} (few : k ≤ 2 ^ 15) (asked : q ≤ 2 ^ 64 + 2 ^ 33 := by omega) :
    keyedBound 0 k q (most files) + 1 / 2 ^ 192 ≤ files.zeroKnowledgeError := by
  unfold most ParsedVerifierDescription.zeroKnowledgeError
  split <;>
  · simp only [keyedBound, KL.Klv.linkBound]
    grw [few, asked]
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    norm_num

/-- A bound on the turns, as the implementation takes it. -/
@[reducible] def lifetime (t : StepCount) : Lifetime := ⟨t.1, t.2.1, t.2.2⟩

theorem renewal_bound {links most q : ℕ} (t : StepCount) (few : links ≤ 2 ^ 15) (m : most = 2 ^ 48 ∨ most = 2 ^ 51) (asked : q ≤ 2 ^ 64 + 2 ^ 33) :
    keyedBound links t q most + 1 / 2 ^ 192 ≤ renewalError t most := by
  letI := lifetime t
  show keyedBound links Lifetime.turns q most + 1 / 2 ^ 192 ≤ renewalError Lifetime.turns most
  obtain rfl | rfl := m <;> (simp only [keyedBound, KL.Klv.linkBound, renewalError]; grw [few, asked]; over_turns)

theorem renewal_error {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) {links q : ℕ} (t : StepCount) (few : links ≤ 2 ^ 15) (asked : q ≤ 2 ^ 64 + t + 2 ^ 32 := by omega) :
    keyedBound links t q (most files) + 1 / 2 ^ 192 ≤ files.renewalError t :=
  renewal_bound t few (by unfold most; split <;> simp) (by have := t.2.2; omega)

theorem renewalError_le {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) (t : ℕ) : files.renewalError t ≤ renewalError t := by
  simp only [ParsedVerifierDescription.renewalError, renewalError]; gcongr; split <;> norm_num

theorem with_keys {e d ε : ℝ≥0∞} (le : e + d ≤ ε) (p) : e + p + d ≤ ε + p := add_right_comm e d p ▸ add_le_add le le_rfl

end Proofs.Late
