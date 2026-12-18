-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardModes.lean: with a safeguard, the prover names a mode in each proof. -/
import KL.CardsKit
import Face.Final.IopKeepsOnce
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {round total : ℚ≥0}
def Pair.charge (S : Pair) : FileKind → ℚ≥0 := let most (f : Bool → List ℚ≥0) := max (f false).sum (f true).sum
  fun | .offline => most (S.creditedOnce false false) | .link => most (S.creditedOnce false true) | .safeguardOffline => most (S.creditedOnce true false)
      | .safeguardLink => most (S.creditedOnce true true) | .online => most fun b => (S.dues b).map fun q => q.2 / 2 ^ q.1 | .sample => S.sample
theorem Pair.le_charge (S : Pair) (b) : up ((S.dues b).map fun q => q.2 / 2 ^ q.1).sum ≤ up (S.charge .online) := by
  dsimp only [Pair.charge]; cases b; exacts [up_mono (le_max_left ..), up_mono (le_max_right ..)]
theorem Pair.charged_le {S : Pair} (count : S.bounded round total) (c q m : ℕ) (pos : 1 ≤ m) {most : FileKind → ℕ} (h : ∀ k, most k ≤ m) :
    chargedOnceError (up round) 0 (up <| S.charge ·) 1 c q m most ≤ Errors.compiledForMany ⟨up round, up total, 0⟩ c q m := by
  have pick (f : Bool → List ℚ≥0) : ∃ b, max (f false).sum (f true).sum = (f b).sum := (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)
  have : S.charge .sample + S.charge .sample + S.charge .offline + S.charge .link + S.charge .safeguardOffline + S.charge .safeguardLink + S.charge .online ≤ total := by
    obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩, ⟨b, hb⟩, ⟨b', hb'⟩, c, hc⟩ := And.intro (pick (S.creditedOnce false false)) (And.intro (pick (S.creditedOnce false true)) (And.intro (pick (S.creditedOnce true false))
      (And.intro (pick (S.creditedOnce true true)) (pick fun b => (S.dues b).map fun q => q.2 / 2 ^ q.1))))
    simp only [Pair.bounded, decide_eq_true_eq, List.sum_append] at count
    simp only [Pair.charge, ha, ha', hb, hb', hc]
    exact le_trans (le_of_le_of_eq (le_self_add (b := 2 * S.sample)) (by ring)) (count a a' b b' c).2
  have all := mul_le_mul_right (up_mono this) (m : ℝ≥0∞)
  rw [Final.chargedOnceError_eq, Final.collisionAsForOneProof (by omega), Errors.compiledForMany]
  refine add_le_add_left (add_le_add_left (le_trans ?_ (add_le_add_right all _)) _) _
  simp only [up_add, mul_add, add_mul, ← add_assoc]
  gcongr <;> first | exact h _ | exact_mod_cast pos
theorem few_linked {W S V : Type} {P : Protocol W S V} {links n l} (h : P.Sized n) (k : P.CheapLinks links l) (c files later) : Counted.Few (P.bitCheckLinked links c files later []) (2 * n + 2 * l + 12) Any :=
  Counted.step (h.resolve k ..) (fun _ _ => few_le (Counted.step (h.batch ..) (fun ⟨_, _⟩ _ => Counted.step (a := 0) (P := Any) (Counted.done trivial)
    (fun _ _ => Counted.step (guardC _) (fun _ _ => Counted.done trivial) (Nat.zero_le _)) (Nat.zero_le _)) le_rfl) (by omega)) (by omega)
end KL
