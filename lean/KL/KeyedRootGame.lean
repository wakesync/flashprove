-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootGame.lean: binding and soundness under a root, from two games after the honest indexer: one over the kits at their own digests, and one over the twins. After KL/KeyedKitsSound and KeyedKitsSealedSound. -/
import KL.KeyedRootSystem
import KL.KeyedKitsSealedSound
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing (Binding Soundness Relation)
open scoped ENNReal Classical
open Proof Proof.OneGame Proof.Sound
/-- As GameOn.via, where the answers may differ. -/
theorem Proof.OneGame.GameOn.worse {P C X Y R R' : Type} {pre : DeterministicOracleAlgorithm P} {answer : C → X → DeterministicOracleAlgorithm R} {bad ε} {answer' : C → Y → DeterministicOracleAlgorithm R'} {bad' : C → QueryLog → Y → R' → Prop}
    (g : GameOn pre answer bad ε) (f : Y → X) (worse : ∀ h c log y, bad' c log y ((answer' c y).evaluate h) → bad c log (f y) ((answer c (f y)).evaluate h)) : GameOn pre answer' bad' ε := fun a b St committer few prover few' => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (g a b St committer few (fun s log => (prover s log).bind fun y => .done (f y)) fun s log => VerifiableInference.queryBound_map _ _ _ (few' s log))
  generalize pre.asExperimentStep.bind committer = first
  simp only [through_run_bind, through_run_step, run_done, PMF.pure_bind, PMF.bind_bind, eventProbability_eq, CommitAndProve.prob_bind, CommitAndProve.prob_pure]
  refine CommitAndProve.expect_mono _ fun c => CommitAndProve.expect_mono _ fun y => ?_
  split_ifs with u v <;> first | exact le_rfl | exact zero_le | exact (v (worse _ _ _ _ u)).elim
theorem Proof.Sound.Rare.either {C St Answer : Type} {committer : CommitAndProve.OracleAlgorithm 256 (C × St)} {prover : C × St → CommitAndProve.OracleAlgorithm 256 Answer} {e e' δ δ'}
    (r : Rare committer prover e δ) (r' : Rare committer prover e' δ') {event : Hash → Set (((C × St) × QueryLog) × Answer)} (sub : ∀ hash, ∀ z ∈ event hash, ¬e' hash z.1 z.2 → e hash z.1 z.2) :
    ∫⁻ hash, CommitAndProve.prob (stages hash committer prover) (event hash) ∂uniformRandomOracle ≤ δ + δ' := by
  refine le_trans (MeasureTheory.lintegral_mono fun hash => ?_) ((MeasureTheory.lintegral_add_left r.1 _).trans_le (add_le_add r.2 r'.2))
  simp only [← eventProbability_eq, eventProbability]
  exact ((PMF.toOuterMeasure _).mono fun z m => (em _).symm.imp_left (sub hash z m)).trans (MeasureTheory.measure_union_le _ _)
namespace Kits.Root
variable {K : Kits} (R : K.Root) (e : ∀ kit, Commitment → QueryLog → Option (K.Weights kit)) (e' : ∀ kit, Commitment → QueryLog → Option (K.Safeguard kit)) (rows : Commitment → QueryLog → Option R.Rows)
/-- The digests of the root, of the kits' weights and of the safeguards' masters. -/
abbrev Digests (K : Kits) : Type := Commitment × (K.Kit → Commitment) × (Fin K.guards → Commitment)
def own (c : Digests K) (kit : K.Kit) : Commitment × Commitment := (c.2.1 kit, c.2.2 (K.guardOf kit))
def digests (model safeguard : Told K) : Digests K := (model.1.1, fun kit => (model.2 kit).1, fun master => (safeguard.2 (K.keeper master)).1)
variable {Named : K.Kit → Type} (reply : ∀ kit, Commitment × Commitment → Asked (Named kit) → DeterministicOracleAlgorithm Said)
  (Valid : ∀ kit, Named kit → K.Weights kit → List Token → List Token → Prop) (IsVerdict : ∀ kit, Named kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop)
  (Paired : ∀ kit, R.Rows → K.Weights kit → Prop) {P : Type} (pre : DeterministicOracleAlgorithm P)
/-- The root opens to the extracted rows alone. -/
def Opened (ε : ℕ → ℝ≥0∞) : Prop := GameOn pre (fun (_ : Commitment) (x : R.Rows × R.Coins) => R.commit x.1 x.2) (fun c log x digest => digest = c ∧ rows c log ≠ some x.1) ε
/-- What step 5 says of the model. -/
def passes (hash : Hash) (told : Told K) (shown : Shown K) : Bool := (Check.at (endRule.on hash) (checkKits told.2 shown.2)).isSome && (R.checkTwins told shown).evaluate hash
variable {R e e' rows reply Valid IsVerdict Paired pre} {ε ε' : ℕ → ℝ≥0∞}
theorem run_verifyModel (hash : Hash) (told shown) : (R.verifyModel told shown).run hash = PMF.pure (R.passes hash told shown) := by
  simp only [verifyModel, CommitAndProve.run_bind, run_decides, PMF.pure_bind, RandomizedOracleAlgorithm.run_toCommitAndProve, through_run_step, CommitAndProve.OracleAlgorithm.run, passes]
theorem passes_at {hash told shown} (yes : R.passes hash told shown) (kit) : Check.at (endRule.on hash) (checkOnce (K.modes kit).model (K.modes kit).randomString 0 (told.2 kit) (shown.2 kit)) = some () ∧
    (R.compares kit told.1.1 (told.2 kit).1 (R.given told shown kit)).evaluate hash = true := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 yes
  simp only [checkTwins, evaluate_bind, evaluate_pure, evaluate_mapM, List.all_map, List.all_eq_true] at b
  exact ⟨at_forM.1 (isSome_unit.1 a) kit (List.mem_finRange _), b kit (List.mem_finRange _)⟩
end Kits.Root
end KL.Keyed
