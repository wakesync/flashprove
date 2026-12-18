-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkTop.lean: the verifier that takes links and the honest side that renews its copies, for a system with its string. -/
import KL.LinkCore
import KL.CardsThinHide
set_option linter.unusedSectionVars false
noncomputable section
namespace VerifiableInference.WithLinks
open CommitAndProve
open scoped ENNReal
variable {Ix X W PP IVK ISK Pf Pf' : Type} {g : Pf → Pf'} {R : IndexedRelation Ix X W PP} {A : Argument 256 Ix X W IVK ISK Pf} {B : Argument 256 Ix X W IVK ISK Pf'}
/-- Completeness passes through a map of the proofs, if the new verifier answers on honest proofs as the old one does. -/
theorem complete_mapped (commits : ∀ i h, (B.C i).run h = (A.C i).run h) (proves : ∀ h s x w, (B.P s x w).run h = ((A.P s x w).run h).map g)
    (checks : ∀ i x w, R.rel i x w → ∀ h, ∀ key ∈ ((A.C i).run h).support, ∀ π ∈ ((A.P key.2 x w).run h).support, (B.V key.1 x (g π)).run h = (A.V key.1 x π).run h) {α} (z : HasCompletenessError R A α) :
    HasCompletenessError R B α := fun i x w rel => by
  refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun h => congrArg (prob · _) ?_) (z i x w rel)
  simp only [completenessExp, sessionExp, CommitAndProve.run_bind, bind, commits, proves, PMF.bind_map]
  exact ProofService.bind_congr_support _ fun key m => ProofService.bind_congr_support _ fun π k => checks i x w rel h key m π k

/-- **Privacy under a quota.** It is not the definition's: it asks PrivacyFor only of environments that keep to order and quota in all that they choose. They may decline.
The definition's plain environment never declines, so none keeps a quota in all histories, and there is no plain form. -/
def HasIndexPrivacyUnderQuota (R : IndexedRelation Ix X W PP) (A : Argument 256 Ix X W IVK ISK Pf) (S : CommitAndProve.Simulator 256 PP IVK X Pf) (copy : X → ℕ) (budget : LinkBudget) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (i : Ix) (Z : ViewEnv 256 IVK X W Pf), Z.IsValid R i → (∀ v x w, Z v = some (x, w) → InTurn copy budget v.sessions x) → PrivacyFor R A S ζ i Z
/-- The primitive with privacy under a quota. Completeness and binding are the definition's. -/
structure IsZKCPArgUnderQuota (R : IndexedRelation Ix X W PP) (A : Argument 256 Ix X W IVK ISK Pf) (E : Extractor 256 Ix X W IVK Pf) (S : CommitAndProve.Simulator 256 PP IVK X Pf) (copy : X → ℕ) (budget : LinkBudget)
    (α : ℝ≥0∞) (ε ζ : ℕ → ℕ → ℝ≥0∞) : Prop where
  completeness : HasCompletenessError R A α
  indexBinding : HasIndexBindingWith R A E ε
  indexPrivacy : HasIndexPrivacyUnderQuota R A S copy budget ζ
end VerifiableInference.WithLinks

namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] (S : Spun p) (H : PairPlans) (W : S.Witnesses) (L : PairLinks) (first : S.Mode) (s : S.Bare) (mode : S.Mode) {round all : ℚ≥0}

/-- **The client's check of files with links or none**, under the rule that ends a search for work. It has neither tables nor safeguard among its arguments. -/
def checkLinked (c : Commitment) (prompt reply : List Token) (proof : ProofFiles × LinkFiles) : DeterministicOracleAlgorithm Bool :=
  (Iop.Family.verifyWithLinks (T := S.bitCheckKinds H) S.strings S.spun mode c prompt reply proof).underRule endRule
abbrev linkTrees : ℕ := max S.forest S.atLink.forest
/-- The key of the honest side with links: weights and safeguard, the randomness of the commitments, and that of each link. -/
abbrev Keys : Type := S.Secrets × (S.Both H × Salts) × List (S.Both H × Salts)
variable {X Y : Type} (place : X → PlacedRequest) (company : X → Y → Company) (copy : X → ℕ) (enters : X → Prop)
/-- V: a test of the instance alone, then the check with links. -/
def linkedVerifier (c : Commitment) (x : X) (proof : ProofFiles × LinkFiles) : CommitAndProve.OracleAlgorithm 256 Bool :=
  if enters x then (S.checkLinked H mode c (place x).prompt (place x).output proof).asExperimentStep.toCommitAndProve else .pure false
/-- **The argument on renewed copies**: C commits and draws the randomness of so many links, P proves on the copy that the instance has. -/
def argumentOnCopies (links : ℕ) : CommitAndProve.Argument 256 S.model.Weights X Y Commitment (S.Keys H) (ProofFiles × LinkFiles) :=
  (S.dressed H W first S.linkTrees).argumentOnCopies (S.later H W L first S.linkTrees) mode place copy endRule links (·, s) company (S.linkedVerifier H mode place enters)
/-- It has neither weights nor safeguard among its arguments. -/
def simulatorOnCopies : CommitAndProve.Simulator 256 Unit Commitment X (ProofFiles × LinkFiles) :=
  (S.dressed H W first S.linkTrees).simulatorOnCopies (S.later H W L first S.linkTrees) mode place copy

theorem run_linkedVerifier (c x π h) : (S.linkedVerifier H mode place enters c x π).run h = PMF.pure (decide (enters x) && (S.checkLinked H mode c (place x).prompt (place x).output π).evaluate h) := by
  by_cases e : enters x <;> simp only [linkedVerifier, e, if_true, if_false, RandomizedOracleAlgorithm.run_toCommitAndProve,
    DeterministicOracleAlgorithm.run_asExperimentStep, decide_true, decide_false, Bool.true_and, Bool.false_and, CommitAndProve.OracleAlgorithm.run]
theorem checkLinked_eq (trees c prompt reply π h) : (S.checkLinked H mode c prompt reply π).evaluate h =
    (Check.at (endRule.on h) (LinkedProtocol.check ⟨S.firstAt H mode, (S.later H W L first trees).links mode⟩ false c prompt reply π)).isSome := (evaluate_underRule ..).trans (Klv.some_eq ..)
end KL.Spun
