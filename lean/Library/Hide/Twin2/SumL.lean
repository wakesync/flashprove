-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SumL.lean: the sum with links. lostL: what one side may lose but for the overloads; lost_leL: the pieces add up to at most that, each link paying a start's
terms at a full table; sum_links: both sides, the overloads and the seals are at most hidingErrorWithLinks. Arithmetic only.
-/
import Hide.Twin2.Sum
import Face.HidesLinks
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2

def allL (sizes : ProverSizes) (copies links b q : ℕ) : ℕ :=
  q + (links + 1) * (2 * sizes.start + sizes.states + copies + 8) + b * (sizes.batch + 8 * sizes.slots + 4)

/-- **What world I with links loses on one side, but for the overloads.** -/
def lostL (abort : ℝ≥0∞) (bounds : HidingBounds) (sizes : ProverSizes) (copies links b q : ℕ) : ℝ≥0∞ :=
  let all := allL sizes copies links b q
  let pairs := (b + 4 * (links + 1)) * eachOf sizes * (all + eachOf sizes)
  (b + (links + 1)) * abort + term bounds.guess (all * ((b + 5 + 8 * links) * (sizes.states + sizes.oracles + sizes.slots + 2) + (4 + 10 * links) * (copies + 2)))
    pairs pairs ((b + 2 * (links + 1)) * sizes.states)

/-- A question at the rows of a release, anchors and seals among them. -/
def rowErrorL (sizes : ProverSizes) (c : ℕ) : ℝ≥0∞ := 2 * (c + 2) / 2 ^ 256 + sizes.start / 2 ^ 512

/-- What a link may cost beside a dropped attempt: a start's misfit at a table of "all" inputs, and as many questions at its rows and at its hidden inputs. -/
def linkError (guess : ℝ≥0∞) (sizes : ProverSizes) (c all : ℕ) : ℝ≥0∞ :=
  startError guess sizes c all + all * rowErrorL sizes c +
    all * (2 * (sizes.oracles + 2) / 2 ^ 256 + sizes.start / 2 ^ 512 + 6 * sizes.oracles * sizes.start * guess)

section numbers
variable {st O s B M c R A E : ℕ} (hR : R ≤ A) (hA : M + (st + 5) + (c + 3) ≤ A) (hE : E = 3 * (O + 1) * (M + B + 8 * s))
include hR hA

theorem link_ones : R * (4 * c + 2 * st + 2 * O + 14) + (4 * (c + 3) * (c + 3) + (2 * st + 4) + (2 * st + 4) * (2 * st + 4) + M * (2 * c + 2 * O + 4)) +
    R * (2 * (c + 2)) + R * (2 * (O + 2)) ≤ A * (8 * (st + O + s + 2) + 10 * (c + 2)) := by
  generalize hY : 4 * c + 4 * st + 2 * O + 12 = Y
  have y2 : M * (2 * c + 2 * O + 4) ≤ M * Y := Nat.mul_le_mul_left _ (by omega)
  have y3 : (2 * st + 4) + (2 * st + 4) * (2 * st + 4) ≤ (st + 5) * Y := le_trans (by nlinarith) (Nat.mul_le_mul_left (st + 5) (show 4 * st + 4 ≤ Y by omega))
  have y4 : 4 * (c + 3) * (c + 3) ≤ (c + 3) * Y := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have y : (M + (st + 5) + (c + 3)) * Y ≤ A * Y := Nat.mul_le_mul_right _ hA
  have r : R * ((4 * c + 2 * st + 2 * O + 14) + 2 * (c + 2) + 2 * (O + 2)) ≤ A * ((4 * c + 2 * st + 2 * O + 14) + 2 * (c + 2) + 2 * (O + 2)) := Nat.mul_le_mul_right _ hR
  have fin : A * (((4 * c + 2 * st + 2 * O + 14) + 2 * (c + 2) + 2 * (O + 2)) + Y) ≤ A * (8 * (st + O + s + 2) + 10 * (c + 2)) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.add_mul] at y
  rw [Nat.mul_add R, Nat.mul_add R] at r
  rw [Nat.mul_add A] at fin
  omega

include hE
omit hA

theorem link_twos : R * M + 2 * M * M + R * M + R * M ≤ 4 * E * (A + E) := by
  have e : 3 * (M + B + 8 * s) ≤ E := by rw [hE]; exact Nat.mul_le_mul_right _ (by omega)
  have h4 : R * M ≤ A * E := Nat.mul_le_mul hR (by omega)
  have h5 : 2 * M * M ≤ E * E := Nat.mul_le_mul (by omega) (by omega)
  have : 4 * E * (A + E) = 4 * (A * E) + 4 * (E * E) := by ring
  omega

theorem link_parts : R * (6 * O * M) + 6 * O * M * (6 * O * M) + R * (6 * O * M) ≤ 4 * E * (A + E) := by
  have e1 : 3 * O * M ≤ E := hE ▸ Nat.mul_le_mul (by omega) (by omega)
  have e3 : 6 * O * M ≤ 2 * E := by have : 6 * O * M = 2 * (3 * O * M) := by ring
                                    omega
  have h4 : R * (6 * O * M) ≤ A * (2 * E) := Nat.mul_le_mul hR e3
  have h5 : 6 * O * M * (6 * O * M) ≤ 2 * E * (2 * E) := Nat.mul_le_mul e3 e3
  have : 4 * E * (A + E) = A * (2 * E) + A * (2 * E) + 2 * E * (2 * E) := by ring
  omega

end numbers

theorem onesL {st O s B M c b n q t R A : ℕ} (hn : n ≤ b) (hR : R ≤ t + 2 * M + q + n * (B + 6 * s + 4))
    (hA : A = q + t + 2 * M + st + c + 8 + b * (B + 8 * s + 4)) :
    ((t + M) * (4 * c + 2 * st + 2 * O + 14) + (4 * (c + 3) * (c + 3) + (2 * st + 4) + (2 * st + 4) * (2 * st + 4) + M * (2 * c + 2 * O + 4))) +
      (n * (s * s + (st + 1) + (st + 1) * (st + 1) + (2 * s + B) * O) + n * (R * (st + O + s + 2))) + (q + 4 * n) * (2 * (c + 2)) + R * (2 * (O + 2)) ≤
    A * ((b + 5) * (st + O + s + 2) + 4 * (c + 2)) := by
  obtain ⟨r1, r2, r3, r4⟩ := room hn hR hA
  have h1 : n * ((st + 1) + (st + 1) * (st + 1)) + n * (R * (st + O + s + 2)) ≤ b * (A * (st + O + s + 2)) := by
    rw [← Nat.mul_add]
    refine Nat.mul_le_mul hn (le_trans ?_ (Nat.mul_le_mul_right _ r1))
    have : (st + 1) * (st + 2) ≤ (st + 1) * (st + O + s + 2) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h2 : n * s * s ≤ A * s := Nat.mul_le_mul_right _ r3
  have h2' : n * (2 * s + B) * O ≤ A * O := Nat.mul_le_mul_right _ r2
  generalize hY : 4 * c + 4 * st + 2 * O + 14 = Y
  have y1 : (t + M) * (4 * c + 2 * st + 2 * O + 14) ≤ (t + M) * Y := Nat.mul_le_mul_left _ (by omega)
  have y2 : M * (2 * c + 2 * O + 4) ≤ M * Y := Nat.mul_le_mul_left _ (by omega)
  have y3 : (2 * st + 4) + (2 * st + 4) * (2 * st + 4) ≤ (st + 5) * Y := le_trans (by nlinarith) (Nat.mul_le_mul_left (st + 5) (show 4 * st + 4 ≤ Y by omega))
  have y4 : 4 * (c + 3) * (c + 3) ≤ (c + 3) * Y := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have y5 : (q + 4 * n) * (2 * (c + 2)) ≤ (q + 4 * n) * Y := Nat.mul_le_mul_left _ (by omega)
  have y : ((t + M) + M + (st + 5) + (c + 3) + (q + 4 * n)) * Y ≤ A * Y := Nat.mul_le_mul_right _ r4
  have h4 : R * (2 * (O + 2)) ≤ A * (2 * (O + 2)) := Nat.mul_le_mul_right _ (by omega)
  have fin : A * (s + O + Y + 2 * (O + 2)) ≤ A * (5 * (st + O + s + 2) + 4 * (c + 2)) := Nat.mul_le_mul_left _ (by omega)
  simp only [Nat.add_mul, Nat.mul_add] at h1 h2 h2' y1 y2 y3 y4 y5 y h4 fin ⊢
  nlinarith

theorem linkError_le {guess : ℝ≥0∞} {sizes : ProverSizes} {c all A : ℕ} (hR : all ≤ A) (hA : sizes.start + (sizes.states + 5) + (c + 3) ≤ A) :
    linkError guess sizes c all ≤ term guess (A * (8 * (sizes.states + sizes.oracles + sizes.slots + 2) + 10 * (c + 2)))
      (4 * eachOf sizes * (A + eachOf sizes)) (4 * eachOf sizes * (A + eachOf sizes)) (2 * sizes.states) := by
  refine le_trans (le_of_eq ?_) (term_mono (link_ones hR hA) (link_twos hR rfl) (link_parts hR rfl) le_rfl)
  simp only [linkError, startError, rowErrorL, term, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]; ring

/-- **The pieces add up**: n batches and k links among at most b turns; the setup's rows are asked by at most q + 4 n questions. -/
theorem lost_leL {abort : ℝ≥0∞} {bounds : HidingBounds} {sizes : ProverSizes} {c links b n k q t all : ℕ} (few : n ≤ b) (fewLinks : k ≤ links)
    (room : all ≤ t + 2 * (links + 1) * sizes.start + q + n * (sizes.batch + 6 * sizes.slots + 4)) {δ₀ δ ε e₁ e₂ eL : ℝ≥0∞}
    (first : δ₀ ≤ abort + startError bounds.guess sizes c (t + sizes.start))
    (batch : δ ≤ abort + sizes.states / 2 ^ 369 + draftApart sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess)
    (new : ε ≤ draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess)
    (rows : e₁ ≤ (q + 4 * n : ℕ) * rowErrorL sizes c)
    (others : e₂ ≤ all * (2 * (sizes.oracles + 2) / 2 ^ 256 + sizes.start / 2 ^ 512 + 6 * sizes.oracles * sizes.start * bounds.guess))
    (link : eL ≤ abort + linkError bounds.guess sizes c all) :
    δ₀ + (n * δ + n * (all * ε)) + e₁ + e₂ + k * eL ≤ lostL abort bounds sizes c links b (q + t) := by
  have room' : all ≤ t + 2 * sizes.start + (q + 2 * links * sizes.start) + n * (sizes.batch + 6 * sizes.slots + 4) := by
    have : 2 * (links + 1) * sizes.start = 2 * links * sizes.start + 2 * sizes.start := by ring
    omega
  generalize hA : allL sizes c links b (q + t) = A
  have big : q + 2 * links * sizes.start + t + 2 * sizes.start + sizes.states + c + 8 + b * (sizes.batch + 8 * sizes.slots + 4) ≤ A := by
    have : (links + 1) * (2 * sizes.start + sizes.states + c + 8) =
      2 * links * sizes.start + 2 * sizes.start + sizes.states + c + 8 + links * (sizes.states + c + 8) := by ring
    rw [← hA, allL]; omega
  obtain ⟨r1, -, -, r4⟩ := Twin2.room (st := sizes.states) (c := c) few room' rfl
  have more : (q + 4 * n : ℕ) ≤ (q + 2 * links * sizes.start + 4 * n : ℕ) := by omega
  have base : δ₀ + (n * δ + n * (all * ε)) + e₁ + e₂ ≤ abort + n * abort + term bounds.guess (A * ((b + 5) * (sizes.states + sizes.oracles + sizes.slots + 2) + 4 * (c + 2)))
      ((b + 4) * eachOf sizes * (A + eachOf sizes)) ((b + 4) * eachOf sizes * (A + eachOf sizes)) ((b + 2) * sizes.states) := by
    grw [first, batch, new, rows, others, more]
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl (term_mono ((onesL (O := sizes.oracles) few room' rfl).trans (Nat.mul_le_mul_right _ big))
      ((twos (O := sizes.oracles) few room' rfl rfl).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right big _)))
      ((parts (O := sizes.oracles) few room' rfl rfl).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right big _))) (f := 2 * sizes.states + n * sizes.states) ?_))
    · rw [draftNew_eq, draftApart_eq]
      simp only [startError, rowErrorL, term, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_eq_mul_inv]; ring
    · have := Nat.mul_le_mul_right sizes.states few
      rw [Nat.add_mul]; omega
  grw [base, link, linkError_le (A := A) (by omega) (by omega), fewLinks, few]
  refine le_of_eq ?_
  simp only [lostL, hA, term, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]; ring

/-- The same, kind by kind: the links' misfits, then rows and hidden inputs of all releases; γ is what else may be lost. -/
theorem lost_kinds_le {abort : ℝ≥0∞} {bounds : HidingBounds} {sizes : ProverSizes} {c links b n q t all : ℕ} (few : n ≤ b)
    (room : all ≤ t + 2 * (links + 1) * sizes.start + q + n * (sizes.batch + 6 * sizes.slots + 4)) {δ₀ δ ε eM e₁ e₂ γ : ℝ≥0∞}
    (first : δ₀ ≤ abort + startError bounds.guess sizes c (t + sizes.start))
    (batch : δ ≤ abort + sizes.states / 2 ^ 369 + draftApart sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess)
    (new : ε ≤ draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess)
    (link : eM ≤ abort + startError bounds.guess sizes c all)
    (rows : e₁ ≤ (q + 4 * n : ℕ) * rowErrorL sizes c + links * (all * rowErrorL sizes c))
    (others : e₂ ≤ (links + 1) * (all * (2 * (sizes.oracles + 2) / 2 ^ 256 + sizes.start / 2 ^ 512 + 6 * sizes.oracles * sizes.start * bounds.guess))) :
    δ₀ + (n * δ + n * (all * ε) + links * eM) + e₁ + (e₂ + γ) ≤ lostL abort bounds sizes c links b (q + t) + γ := by
  have h := lost_leL (k := links) few le_rfl room first batch new le_rfl le_rfl (le_refl (abort + linkError bounds.guess sizes c all))
  grw [← h, link, rows, others]
  refine le_of_eq ?_
  rw [linkError]; ring

/-- lostL, and an overload for each link. -/
def lostLC (abort : ℝ≥0∞) (bounds : HidingBounds) (sizes : ProverSizes) (copies : ℕ) (budget : LinkBudget) (b q : ℕ) : ℝ≥0∞ :=
  lostL abort bounds sizes copies budget.links b q + budget.links * overload copies bounds.serves (min b budget.batches)

/-- **Both sides, the overloads and the seals.** -/
theorem sum_links (abort crowd : ℝ≥0∞) (bounds : HidingBounds) (sizes : ProverSizes) (copies : ℕ) (budget : LinkBudget) (b q asked : ℕ)
    (seals : asked ≤ q + (budget.links + 1) * sizes.start + b * sizes.batch)
    (crowded : crowd ≤ (budget.links + 1) * overload copies bounds.serves (min b budget.batches)) :
    sealError b sizes.slots asked + crowd + lostLC abort bounds sizes copies budget b q + (crowd + 0 + lostLC abort bounds sizes copies budget b q) ≤
      hidingErrorWithLinks { bounds with abort } sizes copies budget b q := by
  have sealed : sealError b sizes.slots asked ≤
      ((2 * (allL sizes copies budget.links b q * ((b + 5 + 8 * budget.links) * (2 * sizes.slots))) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
    rw [sealError, ← Nat.cast_mul]
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    have a : asked + 4 * b * sizes.slots ≤ allL sizes copies budget.links b q := by
      have : b * (sizes.batch + 8 * sizes.slots + 4) = b * sizes.batch + 2 * (4 * b * sizes.slots) + 4 * b := by ring
      have : (budget.links + 1) * sizes.start ≤ (budget.links + 1) * (2 * sizes.start + sizes.states + copies + 8) := Nat.mul_le_mul_left _ (by omega)
      rw [allL]; omega
    calc _ ≤ allL sizes copies budget.links b q * (4 * (b + 5 + 8 * budget.links) * sizes.slots) := Nat.mul_le_mul a (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  grw [sealed, crowded]
  refine le_of_eq ?_
  simp only [lostLC, lostL, hidingErrorWithLinks, term, allL, eachOf, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

end FlashProve.Compiler.Twin2
