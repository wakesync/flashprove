-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.InSteps
import Proofs.Family.Published

/-! Binding and soundness of the arguments for batches. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Statements.BatchArgument
variable {R} (A : BatchArgument R)
/-- Batches of one request, without renewals. -/
@[reducible] def single : PreprocessingArgument R :=
  { A with Serves k r := A.Serves k [some r], Proof := A.Proof × A.Part, verify k C C' r x := A.verify k C C' r x.1 x.2 }
variable {A} (X : A.Extractor)
abbrev Extractor.single : A.single.Extractor := ⟨X.model, X.constraints⟩
set_option smartUnfolding false in
theorem Extractor.rarely_iff {ε Answer check Wrong} : X.RarelyFooled (Answer := Answer) ε check Wrong ↔ X.single.RarelyFooled (Answer := Answer) ε check Wrong := .rfl
end Statements.BatchArgument

namespace Proofs.Family
open Statements Proofs.Pair Proofs.Core

def OneProof {claim} (P : ExplicitProtocol claim) (E : Commitment → Trace → Option KL.Eval.LanguageModel) (E' : Commitment → Trace → Option KL.Eval.ConstraintSet) : Prop :=
    let X := P.batchExtractor E E'
    let (s, ε) := (claim.spec, soundnessErrorForOne)
    X.Binding ε ∧ X.Sound ε ∧
    X.RarelyFooled ε (fun _ (C, _) _ => P.iop.weights.passes
        (ofSafeguard := false) P.iop.drawString C)
      (fun model _ _ => ¬ ∃ M ∈ model, KL.Eval.IsMember s M) ∧
    X.RarelyFooled ε (fun _ _ (C', _) => P.iop.safeguard.passes
        (ofSafeguard := true) P.iop.drawString C')
      fun _ constraints _ =>
        ¬ ∃ B ∈ constraints, classRelation.AreConstraints s B

/-- The forgery may be rewritten with keys and commitments, and the keys are the indexer's. -/
theorem rarely_keyed {R R' : IndexedRelation} {N CK PK VK Cm : Type} {ix s S CP m c Pf v s' S' CP' m' c' Pf' v' ε A A'} (f : KeySet N CK PK VK → Cm → Cm → A' → A)
    {X : PreprocessingArgument.Extractor (R := R) ⟨s, N, CK, PK, VK, ix, S, Cm, CP, m, c, Pf, v⟩} {Y : PreprocessingArgument.Extractor (R := R') ⟨s', N, CK, PK, VK, ix, S', Cm, CP', m', c', Pf', v'⟩}
    {check Wrong check' Wrong'} (z : X.RarelyFooled ε (Answer := A) check Wrong)
    (le : ∀ h, ∀ k ∈ ix.evaluate h, ∀ C C' a Q, DeterministicAlgorithm.evaluate h (check' k C C' a) = true → Wrong' (Y.model C Q) (Y.constraints C' Q) a →
      DeterministicAlgorithm.evaluate h (check k C C' (f k C C' a)) = true ∧ Wrong (X.model C Q) (X.constraints C' Q) (f k C C' a)) : Y.RarelyFooled ε (Answer := A') check' Wrong' := fun n n' d => by
  let g k (y : (Cm × Cm) × Bounded n' A') := (y.1, mapped (f k y.1.1 y.1.2) y.2)
  have b : afterIndexer ix (fun k => mapped (g k) (d k)) = Option.map (fun y => (y.1, g y.1 y.2)) <$> afterIndexer ix d := by
    unfold afterIndexer; rw [map_bind]; congr 1; funext k
    cases k; · rfl
    simp only [Option.map_some, mapped, bind_map_left, map_bind, map_pure]
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (z n n' fun k => mapped (g k) (d k))
  erw [b, log_map, bind_map_left]
  simp only [RandomizedAlgorithm.run_bind]
  refine bind_le_on _ fun ⟨o, Q⟩ u => ?_
  obtain _ | ⟨k, ⟨C, C'⟩, p⟩ := o; · exact le_rfl
  have made : k ∈ ix.evaluate h := by
    replace u := log_support u
    simp only [afterIndexer, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind] at u
    cases e : ix.evaluate h <;> simp only [e, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at u
    · cases u
    · obtain ⟨_, -, ⟨⟩⟩ := u; rfl
  simp only [g, Option.map_some, mapped, bind_map_left, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure]
  refine Proofs.Picked.bind_le _ fun x => ?_
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  next y => exact (if_pos (le _ _ made _ _ _ _ y.1 y.2)).ge

section
variable {R : IndexedRelation} {P : HolographicProtocol} {s : R.Spec} {m : P.Weights → R.Model} {c : P.Safeguard → R.Constraints} {q : R.Request → ProofRequest} {ε : ℕ → ℝ≥0∞} {E : Commitment × Bytes → Trace → Option R.Model} {E' : Commitment × Bytes → Trace → Option R.Constraints}
def KeysPass (P : HolographicProtocol) : Prop := ∀ hash, ∀ keys ∈ P.generateKeys.evaluate hash, ∀ p,
  ∀ check ∈ [P.keyPasses p (keys.indexKey p), P.weights.keyPasses keys.commitKeys.weights, P.safeguard.keyPasses keys.commitKeys.safeguard], check.evaluate hash = true
set_option smartUnfolding false in
theorem rarely_batches {Answer check Wrong} : BatchArgument.Extractor.RarelyFooled (A := P.compileBatches (R := R) s m c q) ⟨E, E'⟩ ε (Answer := Answer) check Wrong ↔
    PreprocessingArgument.Extractor.RarelyFooled (A := P.compile s m c q) ⟨E, E'⟩ ε (Answer := Answer) check Wrong := .rfl
set_option smartUnfolding false in
theorem binding_batches : BatchArgument.Extractor.Binding (A := P.compileBatches (R := R) s m c q) ⟨E, E'⟩ ε ↔ PreprocessingArgument.Extractor.Binding (A := P.compile s m c q) ⟨E, E'⟩ ε := .rfl

attribute [local irreducible] PreprocessingArgument.Extractor.RarelyFooled BatchArgument.Extractor.RarelyFooled Encoding.verify HolographicProtocol.verifyRequest decides
/-- Soundness for batches gives soundness for one request. -/
theorem sound_single (z : BatchArgument.Extractor.Sound (A := P.compileBatches (R := R) s m c q) ⟨E, E'⟩ ε) : PreprocessingArgument.Extractor.Sound (A := P.compile s m c q) ⟨E, E'⟩ ε := by
  refine rarely_mono (fun x : (Bytes × Bytes) × P.BatchLayout × R.Request × RequestProof => (x.1, none, x.2.1, x.2.2.1, (x.2.2.2.copy, x.2.2.2.copy', x.2.2.2.batch), x.2.2.2.slotString, x.2.2.2.opening))
    (rarely_batches.1 z) fun k C C' ⟨⟨π, π'⟩, p, r, x⟩ h Q yes no => ⟨?_, no⟩
  simp only [Option.getD_none, Option.elim_none, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_true] at yes ⊢
  exact yes
/-- The checks in steps pass only if the full request check passes. -/
theorem sound_batches (pass : KeysPass P) (z : PreprocessingArgument.Extractor.RarelyFooled (A := P.compile s m c q) ⟨E, E'⟩ ε
      (fun _ C C' (x : R.Request × P.Proof × Bytes) => decides (P.checkAll C.1 C'.1 (q x.1) x.2.1 x.2.2)) fun M B x => ¬ ∃ w ∈ M, ∃ g ∈ B, R.Holds s w g x.1) :
    BatchArgument.Extractor.Sound (A := P.compileBatches (R := R) s m c q) ⟨E, E'⟩ ε := by
  refine rarely_batches.2 (rarely_keyed (fun (k : P.Keys) (C C' : Commitment × Bytes) (((π, π'), renewed, p, r, (copy, copy', batch), client, opening) :
      (Bytes × Bytes) × Option (((Commitment × Bytes) × Bytes) × (Commitment × Bytes) × Bytes) × P.BatchLayout × R.Request × (Bytes × Bytes × Bytes) × Bytes × Bytes) => (r, (p, k.indexKey p,
    ⟨⟨C.2 ++ π, copy, renewed.map fun y => y.1.1.2 ++ y.1.2, k.commitKeys.weights⟩, ⟨C'.2 ++ π', copy', renewed.map fun y => y.2.1.2 ++ y.2.2, k.commitKeys.safeguard⟩, C'.1, batch, client⟩), opening)) z
    fun h k made C C' ⟨⟨π, π'⟩, renewed, p, r, ⟨copy, copy', batch⟩, client, opening⟩ Q yes no => ⟨?_, by exact no⟩)
  have ok := pass h k made p
  simp only [List.forall_mem_cons] at ok
  cases (DeterministicAlgorithm.evaluate_bind ..).symm.trans made
  refine (Proved.checkAllInSteps ..).2 ⟨rfl, ok.1, ?_⟩
  obtain _ | ⟨⟨⟨D, a⟩, l⟩, ⟨D', a'⟩, l'⟩ := renewed <;>
    simp only [Option.getD_none, Option.getD_some, Option.elim_none, Option.elim_some, BatchArgument.links, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true] at yes
  · obtain ⟨⟨⟨u, v⟩, -⟩, last⟩ := yes
    simp only [Option.map, Option.getD, Steps.split_of_verify u, Steps.split_of_verify v]
    exact ⟨⟨ok.2.1, u, nofun⟩, ⟨ok.2.2.1, v, nofun⟩, last⟩
  · obtain ⟨⟨⟨u, v⟩, x, y⟩, last⟩ := yes
    erw [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq] at x y
    obtain ⟨⟨rfl, x⟩, rfl, y⟩ := And.intro x y
    have a := Steps.split_of_verify x; have b := Steps.split_of_verify y; dsimp only at a b
    simp only [Option.map, Option.getD, Option.mem_def, Option.some.injEq, forall_eq', Steps.split_of_verify u, Steps.split_of_verify v, a, b]
    exact ⟨⟨ok.2.1, u, x⟩, ⟨ok.2.2.1, v, y⟩, last⟩
end

attribute [local irreducible] PreprocessingArgument.Extractor.RarelyFooled BatchArgument.Extractor.RarelyFooled BatchArgument.Extractor.Sound
set_option smartUnfolding false in
theorem oneProof_of {claim} {P : ExplicitProtocol claim} {E E'} (old : Sound P E E') (new : (P.batchExtractor E E').Sound soundnessErrorForOne) : Family.OneProof P E E' :=
  ⟨binding_batches.2 old.1.1, new, rarely_batches.2 old.1.2.2.1, rarely_batches.2 old.1.2.2.2⟩
end Proofs.Family

namespace Proofs
open Statements Proofs.Family Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Pair KL.Final
attribute [local irreducible] PreprocessingArgument.Extractor.RarelyFooled PreprocessingArgument.RarelyFooled BatchArgument.Extractor.Sound decides in
theorem Closed.saysOneProof (c : Closed) (u) {w} : Family.OneProof (c.explicit (c.claim u) w) c.model c.constraints := by
  refine oneProof_of (c.saysSound u) (sound_batches c.makesKeys.1 ?_)
  letI := Closed.intake fun _ => c
  obtain ⟨_, -, all⟩ := Extra.Sharp.oldFixed
  obtain ⟨-, E, E', ⟨V, chose, more⟩, ⟨-, -, -, -, z⟩, -⟩ := all (Closed.before (fun _ => c) 0)
  obtain rfl : c.V = V := unique (Closed.is (fun _ => c) 0) chose.is
  have mem := @Closed.model_mem c
  rw [← Closed.keyed (fun _ => c) 0] at mem
  rw [Closed.explicit_eq (fun _ => c) 0]
  simp only [errors] at z
  refine rarely_raw (fun x => (encode c.spec.resolvedText x.1, x.2)) (rarely_one z) fun _ C C' x _ Q yes no => ⟨by exact yes, ?_⟩
  rintro ⟨_, a, _, b, k, -⟩
  obtain ⟨W, i, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨G, j, rfl⟩ := Option.map_eq_some_iff.1 b
  exact no ⟨_, mem ((more C.1 Q).1 W i), _, Option.mem_map_of_mem _ ((more C'.1 Q).2 G j),
    (holds_iff (Closed.passes (fun _ => c) 0)).1 (Tie.holds_of (Closed.before (fun _ => c) 0).toPublicParameters _ _ _ k)⟩

theorem Rejects.oneProof {claim E E'} : Family.OneProof (.rejecting claim) E E' :=
  oneProof_of Rejects.sound ((BatchArgument.Extractor.rarely_iff _).2 (Rejects.rarely fun _ _ _ _ a => a.2.2.1.elim))
end Proofs
