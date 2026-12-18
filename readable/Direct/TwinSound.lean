-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The program of a twin is sound. -/
import Direct.Once
noncomputable section
namespace Readable.Direct
open KL
variable [S : Setting] {f : Frame} {n : ℕ} {C : ℕ → KL.Code}
/-- **Both copies are near their codes, and have the same entries.** -/
theorem twin_enforces {choices P P' B} : let rows := f.cards * f.rows.sum
    let value (word n : ℕ) := valueF S.ground.pt (S.start word) (S.start (word + 1)) (S.start (word + 2)) rows (C n)
    rows ≠ 0 → (∀ n t, Code.decoded { n, t, randomness := f.randomness, padStart := padStartOf f.randomness, length := f.length } = C n) →
    S.parameters = (twinText f n).parameters → (twinText f n).expand choices = .ok P → P.Within P' → P'.Tidy B → (∀ i ∈ B.shown, ¬Numbered i) →
    S.future = (twinText f n).future choices → Generates P'.kinds → S.rows = P'.indexShape.2 → Starts f.copy 1 → Starts { f with n } 8 →
    outsideF S.ground.pt (S.start 1) (S.start 3) rows (C f.copy.n) → outsideF S.ground.pt (S.start 8) (S.start 10) rows (C n) →
    P'.Enforces [] fun _ _ => ∀ r < rows, (∃ u, rowF S.ground.pt u (S.start 1) (S.start 2) (S.start 3) r (C f.copy.n)) ∧
      (∃ u, rowF S.ground.pt u (S.start 8) (S.start 9) (S.start 10) r (C n)) ∧
      ∀ i < f.length, value 1 f.copy.n [f.randomness + i, r] = value 8 n [f.randomness + i, r] := by
  intro rows value none code same run within tidy old future kinds sized a b x y
  have text : twinText f n = ⟨S.parameters, (twinText f n).run⟩ := by rw [same]
  rw [text] at run future
  have cards : 0 < cardCount := by rw [cardCount, same]; exact Nat.pos_of_ne_zero (left_ne_zero_of_mul none)
  refine Text.enforced (out := fun _ => []) run (fun _ _ => by constructor <;> first | rfl | exact List.Subset.refl _) within
    (den_app (den_app (den_app proveTwin.den (den_stack a)) (den_stack b)) (den_app Frame.oracles.den (den_refl ..)))
    (fun _ _ _ _ _ _ => .nil) nofun ?_ tidy old future kinds sized fun _ _ => .inl (by rw [same]; rfl)
  refine wp_then (M := V) (wp_newStack rfl fun t _ => code _ t ▸ x) (fun z _ ⟨e, fine, all, t, is⟩ =>
    wp_then (wp_newStack rfl fun t _ => code _ t ▸ y) fun z' _ ⟨e', fine', all', t', is'⟩ => wp_run' ?_) _ _ fun _ _ h => if_pos h
  subst_vars
  have u := (all 0 .none .start).oracle none; have v := (all' 0 .none .start).oracle none
  refine wp_mono (wp_twin (fine_start (μ := 0) (stack := #[]) start_fine ⟨cards, by rw [same]; simp [twinText, Parameters.seldom]⟩ (by simp))
    (by simpa using ⟨⟨fine, u.2.2.2.1⟩, fine', v.2.2.2.1⟩) rfl ⟨rfl, (dvd_mul_of_dvd_left (dvd_mul_right ..) _).trans u.2.2.1⟩) fun _ _ h => ?_
  unfold value; rw [← code n t', ← code f.copy.n t]; exact h
end Readable.Direct
