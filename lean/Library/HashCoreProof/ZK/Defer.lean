-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/ZK/Defer.lean: definitions and lemmas for comparing the run with real hashing and the run with labels.
-/
import HashCoreProof.ZK.Game

noncomputable section
open scoped ENNReal Classical
namespace HashCore.ZK
open Prob VerifiableInference

variable {ι S α : Type} [Fintype ι] [Fintype S] [Nonempty S] {key : BitString → Option (ι × S)}

/-- The salts: those already shown, else τ. -/
def ov (K : ι → Option S) (τ : ι → S) (i : ι) : S := (K i).getD (τ i)

/-- The real table R is T with the inputs that are committed and not opened. -/
def TabRel (T R : Ans) (C : Coms ι S) (K : ι → Option S) (τ : ι → S) : Prop :=
  (∀ i x l, K i = none → C i = some (x, l) → R (x (τ i)) = some l) ∧
    ∀ y, (∀ i x l, K i = none → C i = some (x, l) → y ≠ x (τ i)) → R y = T y

theorem expect_resample (i : ι) (Φ : (ι → S) → ℝ≥0∞) :
    expect (unif (ι → S)) Φ =
      expect (unif S) fun s => expect (unif (ι → S)) fun τ => Φ (Function.update τ i s) := by
  let e : S × (ι → S) ≃ S × (ι → S) :=
    ⟨fun z => (z.2 i, Function.update z.2 i z.1), fun z => (z.2 i, Function.update z.2 i z.1),
      fun z => by simp, fun z => by simp⟩
  have h1 : expect (unif (S × (ι → S))) (fun z => Φ z.2) = expect (unif (ι → S)) Φ := by
    rw [← map_snd_unif (C := S) (D := ι → S), expect_map]
  have h2 : expect (unif (S × (ι → S))) (fun z => Φ z.2)
      = expect (unif (S × (ι → S))) (fun z => Φ (e z).2) := by
    conv_lhs => rw [← map_unif_equiv e, expect_map]
  rw [← h1, h2, unif_prod, expect_prod]
  rfl

theorem expect_le_one {β : Type} (p : PMF β) {f : β → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    expect p f ≤ 1 := (expect_mono p hf).trans_eq (expect_const p 1)

end HashCore.ZK
