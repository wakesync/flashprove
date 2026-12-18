-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HidesPick
import Proofs.Goals.Corollaries

/-! Two provers that are near one simulator are near each other. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.Alike
open Statements MeasureTheory Proofs.Core.At

theorem log_map {α β} (f : α → β) (a : RandomizedAlgorithm α) : (a >>= fun x => pure (f x)).withTrace = a.withTrace >>= fun y => pure (f y.1, y.2) := by
  induction a with
  | done => rfl
  | sample b k ih => exact congrArg (RandomizedAlgorithm.sample b) (funext ih)
  | query q k ih =>
    refine congrArg (RandomizedAlgorithm.query q) (funext fun r => ?_)
    simp only [RandomizedAlgorithm.bind_eq, ih, bind_assoc]; rfl

theorem triangle {α} {a b c : Set α → ℝ≥0∞} {ε} (u : statisticalDistance a c ≤ ε) (v : statisticalDistance b c ≤ ε) : statisticalDistance a b ≤ 2 * ε := by
  refine iSup_le fun E => ?_
  have u := max_le_iff.1 (iSup_le_iff.1 u E); have v := max_le_iff.1 (iSup_le_iff.1 v E)
  rw [two_mul]
  exact max_le (tsub_le_tsub_add_tsub.trans (add_le_add u.1 v.2)) (tsub_le_tsub_add_tsub.trans (add_le_add v.1 u.2))

theorem steps_same {K X W W' Pf State : Type} {draw answer} {prove : State → X → RandomizedAlgorithm (Pf × State)} {Z : InstanceView K X Pf → Option (X × W)}
    {Z' : InstanceView K X Pf → Option (X × W')} (same : ∀ v, (Z v).map (·.1) = (Z' v).map (·.1)) (V : InstanceVerifier X Pf) :
    ∀ k v s, V.steps draw answer (fun s x _ => prove s x) Z k v s = V.steps draw answer (fun s x _ => prove s x) Z' k v s := by
  induction V with
  | stop => intro k v s; simp only [InstanceVerifier.steps]
  | query q next ih => intro k v s; simp only [InstanceVerifier.steps, ih]
  | sample b next ih => intro k v s; simp only [InstanceVerifier.steps, ih]
  | requestProof next ih =>
    rintro (_ | k) v s <;> simp only [InstanceVerifier.steps, ih]
    have := same v
    revert this
    rcases Z v with _ | ⟨x, u⟩ <;> rcases Z' v with _ | ⟨x', u'⟩ <;> rintro ⟨⟩ <;> rfl

variable {Parameters : Type} {Keys K X Pf C : Parameters → Type} {index : ∀ pp, DeterministicAlgorithm (Option (Keys pp))}

abbrev Shown (Keys K X Pf : Parameters → Type) := Option (Σ pp, Keys pp × (K pp → InstanceVerifier (X pp) (Pf pp)) × InstanceView (K pp) (X pp) (Pf pp))

/-- A picker whose second choice is mapped. -/
theorem mapped {C' : Parameters → Type} {n₀ n₁} (picker : ParameterAdversary Keys C n₀ n₁) (f : ∀ pp, C pp → C' pp) : ∃ picker' : ParameterAdversary Keys C' n₀ n₁,
    picker'.run index = picker.run index >>= fun y => pure (y.1.map fun x => ⟨x.1, x.2.1, f _ x.2.2⟩, y.2) := by
  refine ⟨⟨picker.1 >>= fun x => pure ⟨x.1, fun keys => ⟨(x.2 keys).1 >>= fun c => pure (f _ c), bound_bind (n := 0) (x.2 keys).2 fun _ => trivial⟩⟩,
    bound_bind (n := 0) picker.2 fun _ => trivial⟩, (congrArg RandomizedAlgorithm.withTrace ?_).trans
      (log_map (Option.map fun x : Σ pp, Keys pp × C pp => (⟨x.1, x.2.1, f _ x.2.2⟩ : Σ pp, Keys pp × C' pp)) _)⟩
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun _ => bind_congr fun | none => rfl | some _ => ?_
  simp only [bind_assoc, pure_bind]; rfl

theorem half {Z : ∀ pp, StatefulProver (Keys pp) (K pp) (X pp) (Pf pp)} {S N ζ} (hides : StatefulProver.ZeroKnowledge index Z S N ζ) {n₀ n₁ n₂ k}
    (picker : ParameterAdversary Keys C n₀ n₁) (f : ∀ pp, C pp → (Z pp).Session n₂ (min k (N pp))) :
    statisticalDistance (α := Shown Keys K X Pf) (Prob (picker.run index >>= fun y => y.1.elim (pure none) fun x =>
        (f _ x.2.2).real x.2.1 >>= fun v => pure (some ⟨x.1, x.2.1, (f _ x.2.2).verifier, v⟩)))
      (Prob (picker.run index >>= fun y => y.1.elim (pure none) fun x =>
        ideal (S x.1) (f _ x.2.2) x.2.1 >>= fun v => pure (some ⟨x.1, x.2.1, (f _ x.2.2).verifier, v⟩))) ≤ ζ (n₀ + n₁ + n₂) k := by
  obtain ⟨picker', e⟩ := mapped (index := index) picker f
  have near := hides_iff.1 hides n₀ n₁ n₂ k picker'
  dsimp only at near
  refine iSup_le fun E => le_of_eq_of_le ?_ (iSup_le_iff.1 near ((Option.map fun x => ⟨x.1, x.2.1, x.2.2.1.verifier, x.2.2.2⟩) ⁻¹' E))
  have both {a b c d : ℝ≥0∞} (u : a = c) (v : b = d) : max (a - b) (b - a) = max (c - d) (d - c) := by rw [u, v]
  refine both (lintegral_congr fun h => ?_) (lintegral_congr fun h => ?_) <;>
    refine Eq.trans (congrArg (PMF.toOuterMeasure · E) ?_) (PMF.toOuterMeasure_map_apply ..) <;> rw [e]
  all_goals
    rw [← RandomizedAlgorithm.run_map, bind_assoc, map_bind]
    refine congrArg _ (bind_congr fun | (none, _) => rfl | (some ⟨_, _, _⟩, _) => ?_)
    rw [pure_bind]
    exact Eq.trans (by rfl) (map_bind (m := RandomizedAlgorithm) ..).symm

end Proofs.Core.Alike
open Statements Proofs.Core.At Proofs.Core.Alike

theorem Proved.hidingProversLookAlike : delta% Statements.Goal.hidingProversLookAlike := by
  intro Parameters Keys K X Pf index Z Z' S N ζ hides hides' n₀ n₁ n₂ k picker real
  have u := half hides picker fun _ x => x.1.1
  have v := half hides' picker fun _ x => x.1.2
  refine le_of_eq_of_le ?_ (triangle u (le_of_eq_of_le (congrArg _ ?_) v))
  · refine congrArg₂ statisticalDistance (congrArg Prob ?_) (congrArg Prob ?_) <;> refine bind_congr fun | (none, _) => rfl | (some ⟨_, _, x⟩, _) => ?_
    · rfl
    · simp only [Option.elim_some, x.2.1]; rfl
  · refine congrArg Prob (bind_congr fun | (none, _) => rfl | (some ⟨_, _, x⟩, _) => ?_)
    simp only [Option.elim_some, ideal, x.2.1, x.2.2.1, steps_same x.2.2.2]
