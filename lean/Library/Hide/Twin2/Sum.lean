-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Sum.lean: the sum. term a w g f = a / 2^256 + w / 2^512 + g guess + f / 2^369. lostBound: what one side of world I may lose but for the overload;
lost_le: the pieces' bounds add up to at most that; sum_new: both sides, the overloads and the seals are at most newError. Arithmetic only.
-/
import Hide.Twin2.Batch
import Hide.Twin2.DraftMisfit
import Hide.Twin2.StartMisfit
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2

def term (guess : ℝ≥0∞) (a w g f : ℕ) : ℝ≥0∞ := a / 2 ^ 256 + w / 2 ^ 512 + g * guess + f / 2 ^ 369

variable {guess : ℝ≥0∞} {a w g f a' w' g' f' : ℕ}

theorem term_mono (ha : a ≤ a') (hw : w ≤ w') (hg : g ≤ g') (hf : f ≤ f') : term guess a w g f ≤ term guess a' w' g' f' := by
  unfold term; gcongr

/-- The inputs that all parties ask, with room for the labels of states and of the copies' roots. -/
def allOf (sizes : ProverSizes) (copies b q : ℕ) : ℕ := q + 2 * sizes.start + sizes.states + copies + 8 + b * (sizes.batch + 8 * sizes.slots + 4)
def eachOf (sizes : ProverSizes) : ℕ := 3 * (sizes.oracles + 1) * (sizes.start + sizes.batch + 8 * sizes.slots)

/-- **What world I loses on one side, but for the overload**: dropped attempts, inputs that aren't new or apart, hits, failed searches. -/
def lostAll (abort : ℝ≥0∞) (bounds : HidingBounds) (sizes : ProverSizes) (copies b q : ℕ) : ℝ≥0∞ :=
  let all := allOf sizes copies b q
  let pairs := (b + 4) * eachOf sizes * (all + eachOf sizes)
  (b + 1) * abort + term bounds.guess (all * ((b + 5) * (sizes.states + sizes.oracles + sizes.slots + 2) + 4 * (copies + 2))) pairs pairs ((b + 2) * sizes.states)

/-- The start's misfit against a table of "known" inputs, and its failed searches. -/
def startError (guess : ℝ≥0∞) (sizes : ProverSizes) (c known : ℕ) : ℝ≥0∞ :=
  let (s, O, M) := (sizes.states, sizes.oracles, sizes.start)
  term guess (known * (4 * c + 2 * s + 2 * O + 14) + (4 * (c + 3) * (c + 3) + (2 * s + 4) + (2 * s + 4) * (2 * s + 4) + M * (2 * c + 2 * O + 4)))
    (known * M + 2 * M * M) (known * (6 * O * M) + 6 * O * M * (6 * O * M)) (2 * s)

/-- A question at the start's rows. -/
def rowError (sizes : ProverSizes) (c : ℕ) : ℝ≥0∞ := 2 * c / 2 ^ 256 + sizes.start / 2 ^ 512

theorem draftNew_eq (st O s N : ℕ) : draftNew st O s N guess = term guess (st + O + s + 2) N (3 * O * N) 0 := by
  simp [draftNew, term]

theorem draftApart_eq (st O s N : ℕ) : draftApart st O s N guess = term guess (s * s + (st + 1) + (st + 1) * (st + 1) + N * O) (2 * N * N) ((3 * O * N).choose 2) 0 := by
  simp [draftApart, term]

/-- StartKind's guessError, spelled out. -/
theorem guessError_eq (O N : ℕ) : 2 * ((O : ℝ≥0∞) + 2) / 2 ^ 256 + N / 2 ^ 512 + 6 * O * N * guess = term guess (2 * (O + 2)) N (6 * O * N) 0 := by
  simp [term]

/-- StartMisfit's bound and the start's failed searches. -/
theorem start_le {sizes : ProverSizes} {c n trees pos m known : ℕ} (hn : n ≤ 2 * sizes.states + 4) (ht : trees ≤ 2 * c + 2 * sizes.oracles + 4)
    (hp : pos ≤ 6 * sizes.oracles * sizes.start) (hm : m ≤ known) :
    2 * ((sizes.states : ℝ≥0∞) / 2 ^ 369) + (startApart c n trees pos sizes.start guess + m * startNew c n trees pos sizes.start guess) ≤ startError guess sizes c known := by
  refine le_trans (le_of_eq ?_) (term_mono (a := m * (2 * (c + 3) + n + trees) + (2 * (c + 3) * (2 * (c + 3)) + n + n * n + sizes.start * trees))
    (w := m * sizes.start + 2 * sizes.start * sizes.start) (g := m * pos + pos.choose 2) (f := 2 * sizes.states) ?_ ?_ ?_ le_rfl)
  · simp only [startApart, startNew, term, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]; ring
  · refine Nat.add_le_add (Nat.mul_le_mul hm (by omega)) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_of_eq (by ring)) hn) (Nat.mul_le_mul hn hn)) (Nat.mul_le_mul_left _ ht))
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
  · exact Nat.add_le_add (Nat.mul_le_mul hm hp) ((Nat.choose_le_pow _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul hp hp))

theorem rowError_eq (sizes : ProverSizes) (c : ℕ) : rowError sizes c = term guess (2 * c) sizes.start 0 0 := by
  simp [rowError, term]

section numbers
variable {st O s B M c b n q t R A E : ℕ} (hn : n ≤ b) (hR : R ≤ t + 2 * M + q + n * (B + 6 * s + 4))
  (hA : A = q + t + 2 * M + st + c + 8 + b * (B + 8 * s + 4)) (hE : E = 3 * (O + 1) * (M + B + 8 * s))
include hn hR hA

theorem room : R + (st + 1) ≤ A ∧ n * (2 * s + B) ≤ A ∧ n * s ≤ A ∧ (t + M) + M + (st + 5) + (c + 3) + (q + 4 * n) ≤ A := by
  have a : n * (B + 8 * s + 4) ≤ b * (B + 8 * s + 4) := Nat.mul_le_mul_right _ hn
  have e : n * (B + 8 * s + 4) = n * B + 8 * (n * s) + 4 * n := by ring
  have e' : n * (B + 6 * s + 4) = n * B + 6 * (n * s) + 4 * n := by ring
  have e'' : n * (2 * s + B) = n * B + 2 * (n * s) := by ring
  omega

theorem ones : ((t + M) * (4 * c + 2 * st + 2 * O + 14) + (4 * (c + 3) * (c + 3) + (2 * st + 4) + (2 * st + 4) * (2 * st + 4) + M * (2 * c + 2 * O + 4))) +
      (n * (s * s + (st + 1) + (st + 1) * (st + 1) + (2 * s + B) * O) + n * (R * (st + O + s + 2))) + (q + 4 * n) * (2 * c) + R * (2 * (O + 2)) ≤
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
  have y5 : (q + 4 * n) * (2 * c) ≤ (q + 4 * n) * Y := Nat.mul_le_mul_left _ (by omega)
  have y : ((t + M) + M + (st + 5) + (c + 3) + (q + 4 * n)) * Y ≤ A * Y := Nat.mul_le_mul_right _ r4
  have h4 : R * (2 * (O + 2)) ≤ A * (2 * (O + 2)) := Nat.mul_le_mul_right _ (by omega)
  have fin : A * (s + O + Y + 2 * (O + 2)) ≤ A * (5 * (st + O + s + 2) + 4 * (c + 2)) := Nat.mul_le_mul_left _ (by omega)
  simp only [Nat.add_mul, Nat.mul_add] at h1 h2 h2' y1 y2 y3 y4 y5 y h4 fin ⊢
  nlinarith

include hE

theorem twos : ((t + M) * M + 2 * M * M) + (n * (2 * (2 * s + B) * (2 * s + B)) + n * (R * (2 * s + B))) + (q + 4 * n) * M + R * M ≤ (b + 4) * E * (A + E) := by
  obtain ⟨r1, -, -, r4⟩ := room hn hR hA
  have e : 3 * (M + B + 8 * s) ≤ E := by rw [hE]; exact Nat.mul_le_mul_right _ (by omega)
  have h1 : n * (2 * (2 * s + B) * (2 * s + B)) ≤ b * (E * E) := Nat.mul_le_mul hn (Nat.mul_le_mul (by omega) (by omega))
  have h2 : n * (R * (2 * s + B)) ≤ b * (A * E) := Nat.mul_le_mul hn (Nat.mul_le_mul (by omega) (by omega))
  have h3 : ((t + M) + (q + 4 * n)) * M ≤ A * E := Nat.mul_le_mul (by omega) (by omega)
  have h4 : R * M ≤ A * E := Nat.mul_le_mul (by omega) (by omega)
  have h5 : 2 * M * M ≤ E * E := Nat.mul_le_mul (by omega) (by omega)
  have : (b + 4) * E * (A + E) = b * (E * E) + b * (A * E) + 4 * (A * E) + 4 * (E * E) := by ring
  rw [Nat.add_mul] at h3
  omega

theorem parts : ((t + M) * (6 * O * M) + 6 * O * M * (6 * O * M)) + (n * (3 * O * (2 * s + B)).choose 2 + n * (R * (3 * O * (2 * s + B)))) + R * (6 * O * M) ≤
    (b + 4) * E * (A + E) := by
  obtain ⟨r1, -, -, r4⟩ := room hn hR hA
  have e1 : 3 * O * M ≤ E := hE ▸ Nat.mul_le_mul (by omega) (by omega)
  have e2 : 3 * O * (2 * s + B) ≤ E := hE ▸ Nat.mul_le_mul (by omega) (by omega)
  have e3 : 6 * O * M ≤ 2 * E := by have : 6 * O * M = 2 * (3 * O * M) := by ring
                                    omega
  have h1 : n * (3 * O * (2 * s + B)).choose 2 ≤ b * (E * E) :=
    Nat.mul_le_mul hn ((Nat.choose_le_pow _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul e2 e2))
  have h2 : n * (R * (3 * O * (2 * s + B))) ≤ b * (A * E) := Nat.mul_le_mul hn (Nat.mul_le_mul (by omega) e2)
  have h3 : (t + M) * (6 * O * M) ≤ A * (2 * E) := Nat.mul_le_mul (by omega) e3
  have h4 : R * (6 * O * M) ≤ A * (2 * E) := Nat.mul_le_mul (by omega) e3
  have h5 : 6 * O * M * (6 * O * M) ≤ 2 * E * (2 * E) := Nat.mul_le_mul e3 e3
  have : (b + 4) * E * (A + E) = b * (E * E) + b * (A * E) + A * (2 * E) + A * (2 * E) + 2 * E * (2 * E) := by ring
  omega

end numbers

/-- **The pieces add up**: n batches of at most b, q questions, t prescribed values beside the string, all inputs known at the end. -/
theorem lost_le {abort : ℝ≥0∞} {bounds : HidingBounds} {sizes : ProverSizes} {c b n q t all : ℕ} (few : n ≤ b)
    (room : all ≤ t + 2 * sizes.start + q + n * (sizes.batch + 6 * sizes.slots + 4)) {δ₀ δ ε e₁ e₂ : ℝ≥0∞}
    (first : δ₀ ≤ abort + startError bounds.guess sizes c (t + sizes.start))
    (batch : δ ≤ abort + sizes.states / 2 ^ 369 + draftApart sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess)
    (new : ε ≤ draftNew sizes.states sizes.oracles sizes.slots (2 * sizes.slots + sizes.batch) bounds.guess)
    (rows : e₁ ≤ (q + 4 * n : ℕ) * rowError sizes c) 
    (others : e₂ ≤ all * (2 * (sizes.oracles + 2) / 2 ^ 256 + sizes.start / 2 ^ 512 + 6 * sizes.oracles * sizes.start * bounds.guess)) :
    δ₀ + (n * δ + n * (all * ε)) + e₁ + e₂ ≤ lostAll abort bounds sizes c b (q + t) := by
  grw [first, batch, new, rows, others]
  rw [draftNew_eq, draftApart_eq, guessError_eq, rowError_eq (guess := bounds.guess), startError, lostAll]
  have ab : abort + n * abort ≤ (b + 1) * abort := by
    rw [add_mul, one_mul, add_comm]; gcongr
  refine le_trans (le_of_eq ?_) (add_le_add ab (term_mono (ones few room rfl) (twos few room rfl rfl) (parts few room rfl rfl) (f := 2 * sizes.states + n * sizes.states) ?_))
  · simp only [term, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_eq_mul_inv]; ring
  · have := Nat.mul_le_mul_right sizes.states few
    rw [Nat.add_mul]; omega

/-- The error that the proof gives. -/
def newError (bounds : HidingBounds) (sizes : ProverSizes) (copies b q : ℕ) : ℝ≥0∞ :=
  let all : ℝ≥0∞ := q + 2 * sizes.start + sizes.states + copies + 8 + b * (sizes.batch + 8 * sizes.slots + 4)
  let each : ℝ≥0∞ := 3 * (sizes.oracles + 1) * (sizes.start + sizes.batch + 8 * sizes.slots)
  2 * ((b + 1) * bounds.abort + overload copies bounds.serves b +
    all * ((b + 5) * (sizes.states + sizes.oracles + 3 * sizes.slots + 2) + 4 * (copies + 2)) / 2 ^ 256 +
    (b + 4) * each * (all + each) * (bounds.guess + 1 / 2 ^ 512) + (b + 2) * sizes.states / 2 ^ 369)

/-- **Both sides, the overloads and the seals.** -/
theorem sum_new (abort : ℝ≥0∞) (bounds : HidingBounds) (sizes : ProverSizes) (copies b q n : ℕ) :
    sealError b sizes.slots (n + q + sizes.start + b * sizes.batch) + overload copies bounds.serves b + lostAll abort bounds sizes copies b (q + n) +
      (overload copies bounds.serves b + 0 + lostAll abort bounds sizes copies b (q + n)) ≤ newError { bounds with abort } sizes copies b (q + n) := by
  have seals : sealError b sizes.slots (n + q + sizes.start + b * sizes.batch) ≤
      ((2 * (allOf sizes copies b (q + n) * ((b + 5) * (2 * sizes.slots))) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
    rw [sealError, ← Nat.cast_mul]
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    have a : n + q + sizes.start + b * sizes.batch + 4 * b * sizes.slots ≤ allOf sizes copies b (q + n) := by
      have : b * (sizes.batch + 8 * sizes.slots + 4) = b * sizes.batch + 2 * (4 * b * sizes.slots) + 4 * b := by ring
      rw [allOf]; omega
    calc _ ≤ allOf sizes copies b (q + n) * (4 * (b + 5) * sizes.slots) := Nat.mul_le_mul a (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  grw [seals]
  refine le_of_eq ?_
  simp only [lostAll, newError, term, allOf, eachOf, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

end FlashProve.Compiler.Twin2
