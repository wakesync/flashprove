-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/FairLabels.lean: the coins that the labels give are fair, at the start and in a batch.
-/
import Hide.Twin2.Lost
import Hide.Twin2.MakerI

set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

theorem fair_batch (S : Finset Bd) {K : ℕ} (inside : ∀ k < K, ∀ j < 2 ^ 97, Bd.proof (.cell k j) ∈ S) : Fair (Addr.labLaw S) (tossesAt · Bd.proof) K :=
  fair_labels S (fun k j => .proof (.cell k j)) (fun _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) inside

theorem fair_start (S : Finset At) (shape : ℕ → TreeShape) {K : ℕ} (inside : ∀ i < 2, ∀ k < K, ∀ j < 2 ^ 97, At.proof i false (.cell k j) ∈ S) (seals : ℕ → Digest × Digest) :
    ∀ i < 2, Fair (fun ω => Addr.labLaw S ω * if (fun i => ((coinsOf shape ω i).root, (coinsOf shape ω i).point)) = seals then 1 else 0) (fun ω => (coinsOf shape ω i).tosses) K := by
  intro i two k hk j hj
  have stable := Stable.mul (k := fun ω => if (fun i => ((coinsOf shape ω i).root, (coinsOf shape ω i).point)) = seals then 1 else 0) (labLaw_stable (inside i two k hk j hj))
    (Keeps.relabel fun ω d => ?_)
  refine ⟨fun d ω => Function.update ω (At.proof i false (.cell k j)) d, by unfold relabel at stable; convert stable, fun d ω => ?_⟩
  swap
  · have tree (s) : TL.of (Function.update ω (At.proof i false (.cell k j)) d) (At.anchor s) 0 = TL.of ω (At.anchor s) 0 := by simp [TL.of]
    have e : (fun s => ((coinsOf shape (Function.update ω (At.proof i false (.cell k j)) d) s).root, (coinsOf shape (Function.update ω (At.proof i false (.cell k j)) d) s).point)) =
        fun s => ((coinsOf shape ω s).root, (coinsOf shape ω s).point) := funext fun s => by simp [coinsOf, tree]
    convert congrArg (fun f => if f = seals then (1 : ℝ≥0∞) else 0) e
  · funext k' j'
    simp only [coinsOf]
    by_cases ek : k' = k
    · subst ek
      by_cases ej : j' = j <;> simp [ej]
    · simp [ek]

end FlashProve.Compiler.Twin2
