-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Headline
import Proofs.Closed.TwinSound

/-! Soundness and binding for the same-weights proofs of closed protocols. -/

noncomputable section
open scoped Classical ENNReal Proofs.Conditions
set_option maxRecDepth 20000
set_option smartUnfolding false
namespace Proofs.ClosedTwin
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Extra.Equal

theorem under {Cs Cs' M : Type} {check : Cs → M → DeterministicAlgorithm Bool} {Wrong ε} (z : RarelyFooledRepeatedly check Wrong ε) (f : Cs' → Cs) :
    RarelyFooledRepeatedly (check <| f ·) (Wrong <| f ·) ε := fun n n' k c => by
  refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun h => ?_) (z n n' k ⟨(fun x => (f x.1, x.2)) <$> c.1, (Games.queryBound_map ..).2 c.2⟩)
  simp only [RandomizedAlgorithm.run_bind, Steps.logged_map, PMF.bind_map]; rfl

/-- The extractor of reference weights. Twins with one reference format share it. -/
abbrev tensors {V} (t : ClosedTwin V) := tensorsIn t.E.reference

theorem published {V} (t : ClosedTwin V) (d) : ∃ a b c w p, (t.protocol d).toKeyed.under ((ownLabels V).withReference (t.protocol d).publishedSeparators) =
    ⟨t.E.iop, a, b, c, w, fun m => tensorsOf t.E.reference.layout (arrayOf m.1), p⟩ := by
  have k (I : KeyedIOP (ProverDescription × KL.Klv.Scrolls)) {P g} (e : (⟨I.iop, I.safeguard⟩ : Σ P : HolographicProtocol, P.Safeguard → Tensors) = ⟨P, g⟩) : ∃ a b c w p, I = ⟨P, a, b, c, w, g, p⟩ := by
    obtain ⟨P, a, b, c, w, g, d⟩ := I; cases e; exact ⟨a, b, c, w, d, rfl⟩
  exact k _ (Sigma.ext (Picked.withFrames_self t.E.iop rfl rfl rfl rfl (fun _ => rfl) nofun) HEq.rfl)

/-- The claims, for a protocol P and a same-weights IOP J that compares x. -/
def Sound {D D'} (P : InferenceProtocol D) (J : KeyedIOP D') (x : Compared) (E E' X : TensorExtractor) : Prop :=
    let I := P.toKeyed.under P.publishedSeparators; let s := P.spec.onTensors P.read
    let ε (y : ℝ≥0∞) (n k : ℕ) := let m : ℝ≥0∞ := (n + 2 ^ 49 * k : ℕ); n / 2 ^ 128 + k * (47 / 2 ^ 125) + (16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250) + y
    let tie C M := fun ((p, r, proof, opening) : J.iop.BatchLayout × ProofRequest × ProofStrings × Bytes) => decides (J.iop.checkAll C M r (p, {}, proof) opening)
    RarelyFooledRepeatedly (fun (C, M) => tie C M)
      (fun (C, M) Q (_, r, _) accepted => accepted ∧ ¬ ∃ W ∈ E C Q, ∃ W' ∈ X M Q, sameWeightsRelation.IsValid x W W' r) (ε (1 / 2 ^ 124)) ∧
    RarelyFooledRepeatedly (fun ((M, C, C'), π) ((r, proof, opening) : ProofRequest × I.iop.Proof × Bytes) => do pure ((← tie C M π) && (← decides (I.iop.checkAll C C' r proof opening))))
      (fun ((M, C, C'), _) Q (r, _) accepted => accepted ∧ ¬ ∃ w g, I.weights w ∈ E C Q ∧ I.safeguard g ∈ E' C' Q ∧ s.Holds (I.weights w) (I.safeguard g) r ∧
        (∃ i < P.shapes.variants, s.WellFormed r (P.shapes.longest i)) ∧ ∃ W' ∈ X M Q, sameWeightsRelation.IsValid x (I.weights w) W' r)
      (fun n k => ε setupError n k + ε (1 / 2 ^ 124) n 1) ∧
    IsStable X fixedBindingError ∧
    let A := (J.iop.safeguard.scheme (ofSafeguard := true) J.iop.drawString).onTensors J.safeguard
    ∀ (n n' : ℕ) (committer : Bounded n (Commitment × Bounded n' ((IndexKey × Tensors) × A.Opening))),
      Prob (do
          let ((M, opener), Q) ← committer.val.withTrace
          let ((key, W), opening) ← opener.val
          let opens ← (A.opens key (M, []) W opening).toRandomized
          pure (opens = true ∧ X M Q ≠ some W))
        {won | won} ≤ fixedBindingError (n + n')

attribute [local irreducible] decides HolographicProtocol.checkAll RarelyFooledRepeatedly in
theorem sound (c : Closed) (t : ClosedTwin c.V) (d) : let P := c.protocol; let S := t.protocol d
    Sound P (S.toKeyed.under (P.publishedSeparators.withReference S.publishedSeparators)) S.compared (fun C Q => (c.tensors false C Q).filter (· ∈ Set.range P.weights)) (c.tensors true) t.tensors := by
  obtain ⟨_, _, _, _, _, e⟩ := published t d
  refine (congrArg (Sound _ · _ _ _ _) e).mpr ?_
  unfold Sound; intro I s ε tie; let E C Q := (c.tensors false C Q).filter (· ∈ Set.range c.protocol.weights); let X := t.tensors; let x := (t.protocol d).compared
  have one : RarelyFooledRepeatedly (fun (C, M) => tie C M) (fun (C, M) Q (_, r, _) accepted => accepted ∧ ¬ ∃ W ∈ E C Q, ∃ W' ∈ X M Q, sameWeightsRelation.IsValid x W W' r) (ε (1 / 2 ^ 124)) :=
    Family.repeatedly' (·.2) t.ties (fun ⟨_, _⟩ ⟨_, _, _, _⟩ => rfl) fun ⟨C, _⟩ Q ⟨_, _, _, _⟩ => by rw [← show c.tensors false = own c.V from funext₂ own_eq]; rfl
  refine ⟨one, ?_, t.stable, t.binds⟩
  have two := behind (under c.bindsAndIsSound.2 fun x : Commitment × Commitment × Commitment => x.2) (under one fun x => (x.2.1, x.1))
  refine Closed.repeatedly_of two ?_
  rintro ⟨⟨M, C, C'⟩, _, _, _⟩ Q ⟨r, _⟩ _
  refine .imp_right (mt fun ⟨⟨w, g, a, b, u, v⟩, W, k, y⟩ => ⟨w, g, Option.filter_eq_some_iff.2 ⟨a, decide_eq_true ⟨w, rfl⟩⟩, b, u, v, ?_⟩)
  exact Option.some.inj ((Option.filter_eq_some_iff.1 k).1.symm.trans a) ▸ y
end Proofs.ClosedTwin
