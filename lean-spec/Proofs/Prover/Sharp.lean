-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Prover.Source

/-! The implementation's zero knowledge for any numbers of batches and queries, with its error as a formula. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Prover
open KL KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference

theorem leak_linked {opens serves spare n slots start most w b : ℕ} {ε guess : ℝ≥0∞} (none : overload 1 serves n = 0) (f : slots ≤ 2 ^ 24)
    (g : start ≤ 2 ^ 48) (rare : ε ≤ 1 / 2 ^ 180) (small : guess ≤ 1 / 2 ^ 381) (e : w ≤ 2 ^ 24) (i : b ≤ most) (q) :
    Compiler.hidingError ⟨opens, serves, spare, ε, guess⟩ ⟨2 * w + 1, 4 * w + 2, w, slots, start, b⟩ 1 n q ≤ linkBound 0 n q most := by
  simp only [Compiler.hidingError, none]
  grw [(add_le_add_left small _).trans guess_le, rare, e, f, g, i]
  refine le_of_eq ?_
  simp only [linkBound, div_eq_mul_inv]
  generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = x, ((2 : ℝ≥0∞) ^ 380)⁻¹ = y, ((2 : ℝ≥0∞) ^ 369)⁻¹ = z, ((2 : ℝ≥0∞) ^ 180)⁻¹ = t
  push_cast
  ring

theorem linkBound_mono {l k q q' most : ℕ} (le : q ≤ q') : linkBound l k q most ≤ linkBound l k q' most := by
  simp only [linkBound]
  grw [le]

theorem steady_with {I : Type} {C : Troupe HashCore.F128.p128 I} {w b s g ε b'} (k : C.Steady w b s g ε)
    (le : ∀ i, (C.room i).toPair.sizes.batch ≤ b') : C.Steady w b' s g ε :=
  ⟨fun string x => let r := k.1 string x
    ⟨r.base, r.each, r.plans, r.small.1, fun i => ⟨(r.small.2 i).1, le i, (r.small.2 i).2.2⟩⟩, k.2⟩

variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (staff : rooms.Staff) {most : ℕ}

theorem room_batch (i) : (staff.troupe.best.room i).toPair.sizes.batch = (rooms.files i).schedules.pair.sizes.batch :=
  congrArg (·.toPair.sizes.batch) (Rooms.Proof.own staff i)

/-- The rooms' bound on a batch's hash queries is the usual one, or any that their schedules meet. -/
theorem steady_at (le : most = 2 ^ 51 ∨ ∀ i, (rooms.files i).schedules.pair.sizes.batch ≤ most) :
    let links i := (staff.plans i).links (rooms.files i).schedules.pair
    staff.troupe.best.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧
      (staff.troupe.best.atLink (links 0) links).Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) := by
  have r := (Rooms.Proof.steady staff).1
  obtain rfl | le := le
  · exact r
  exact ⟨steady_with r.1 fun i => (room_batch staff i).trans_le (le i), steady_with r.2 fun i => (room_batch staff i).trans_le (le i)⟩

theorem tagged_steady (formed : rooms.Formed) (le : most = 2 ^ 51 ∨ ∀ i, (rooms.files i).schedules.pair.sizes.batch ≤ most) :
    let links i := (staff.plans i).links (rooms.files i).schedules.pair
    staff.tagged.best.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧
      (staff.tagged.best.atLink (links 0) links).Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) :=
  Troupe.best_tagged (Keyed.Proof.roomsFree formed staff · |>.1) (steady_at staff le) (Keyed.Proof.roomsFree formed staff · |>.2)

end Proofs.Prover
