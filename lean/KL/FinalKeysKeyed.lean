-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysKeyed.lean: statements 4 and 5 for one copy of the weights under the safeguards of several kits, under keys. No links. -/
import KL.FinalKeysMany
import KL.FinalKeyedRooms
import KL.RecastAll
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
abbrev TaggedPlaces : Type := Σ kit, Σ room, ((sets kit).setup room).Places × Tag
abbrev taggedFace : Interface := proofsOnly (TaggedPlaces sets) (Posts (last := last)) ℕ
/-- The posted files of the weights and of a kit's safeguard. -/
def firstOf (posts : Posts (last := last)) (kit : Fin (last + 1)) : ProofFiles := ⟨posts.1.2.1, posts.1.2.2, [], [], (posts.2 kit).1, (posts.2 kit).2.1, (posts.2 kit).2.2⟩
abbrev keyedAsRun : Interface := (taggedFace sets).as (Places sets) (Posts (last := last)) ((Tag × Bytes) × (taggedFace sets).BatchFile)
abbrev keyedInterface : Interface := naming (keyedAsRun sets)
variable {sets}
namespace Keeper
variable (keeper : Keeper sets)
abbrev tagged : Band p128 := Band.of (fun k => (keeper.staff k).tagged.best) (fun k (w : Weights sets) => w.1 k) keeper.blank (fun kit => (keeper.staff kit).tables.blank) (2 ^ 26)
variable (safeguards : Safeguards sets) (weights : Weights sets) (hash : Hash)
instance : Inhabited (taggedFace sets).Package := ⟨(0, none)⟩
end Keeper
variable (keeper : Keeper sets) (safeguards : Safeguards sets) (weights : Weights sets) (formed : ∀ kit, (sets kit).Formed)
namespace Proof
abbrev taggedFitting : keeper.tagged.Admits := fun k => (keeper.staff k).tagged.Fits (weights.1 k, safeguards k)
include formed
theorem taggedSteady (k) : (keeper.tagged.C k).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) := (Keyed.Proof.steady (formed k) (keeper.staff k)).1
theorem taggedLends : keeper.tagged.Lends := Band.of_lends (taggedSteady keeper formed) keeper.one.sameOnce (fun k w => w.2 k) keeper.deaf keeper.one.unfed
omit formed in
theorem taggedFirm {once} (le : 2 ^ 48 ≤ once) : keeper.tagged.model.Firm (2 ^ 24) once (1 / 2 ^ 180) ∧ ∀ k, (keeper.tagged.guard k).Firm (2 ^ 24) once (1 / 2 ^ 180) := band_firm keeper.staff keeper.blank _ le
omit formed in
set_option exponentiation.threshold 600 in
theorem smallUpTo {K : Keys ℕ ℕ} {b opens q : ℕ} (few : K.n ≤ 16) (le : b ≤ 2 ^ 16) (fewer : q ≤ 2 ^ 67) :
    K.error ⟨opens, b, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ (2 ^ 54) b q + 1 / 2 ^ 250 ≤ 1 / 2 ^ 131 := by
  have none : overload 1 b b = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)) (lt_irrefl _)
  have lone {c} (u : c ≤ 27 * 2 ^ 52) : Keys.loneError ⟨opens, b, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ (2 ^ 54) b (q + (b + 1) * c) ≤ 1 / 2 ^ 137 := by
    simp only [Keys.loneError, hidingErrorWithLinks, min_self, none, mul_zero, add_zero, zero_add, Nat.cast_zero]
    grw [u, le, fewer]
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
    norm_num
  unfold Keys.error
  grw [lone (by simp only [Keys.Guard.cost]; omega), lone (by simp only [Keys.Guard.cost]; omega), few]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
end Proof
end KL.Final.Sets
