-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part.
Hide/Twin2/Overload.lean: uniform choices of a copy, one after the other: the chance that some copy is chosen too often, as a potential; and the mean of a value (avg).
Shared with VCV-io (`avg_mono`, after Prob/Count.lean of FlashProve 0.16.0): CREDITS.md, section 4.
-/
import Face.CompilerHides

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {m : ℕ}

/-- Some copy has been chosen more often than it may serve. -/
def Crowded (serves : ℕ) (counts : Fin (m + 1) → ℕ) : Prop := ∃ copy, serves < counts copy

/-- One more choice of this copy. -/
def oneMore (counts : Fin (m + 1) → ℕ) (copy : Fin (m + 1)) : Fin (m + 1) → ℕ := fun c => counts c + if copy = c then 1 else 0

/-- The chance of being crowded after n more uniform choices. -/
def crowd (serves : ℕ) : ℕ → (Fin (m + 1) → ℕ) → ℝ≥0∞
  | 0, counts => if Crowded serves counts then 1 else 0
  | n + 1, counts => ∑' copy, PMF.uniformOfFintype (Fin (m + 1)) copy * crowd serves n (oneMore counts copy)

variable {serves : ℕ}

theorem Crowded.oneMore {counts : Fin (m + 1) → ℕ} (h : Crowded serves counts) (copy) : Crowded serves (oneMore counts copy) :=
  let ⟨c, lt⟩ := h; ⟨c, lt.trans_le (Nat.le_add_right _ _)⟩

theorem mean_const (x : ℝ≥0∞) : ∑' copy, PMF.uniformOfFintype (Fin (m + 1)) copy * x = x := by
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem crowd_of_crowded : ∀ (n : ℕ) {counts : Fin (m + 1) → ℕ}, Crowded serves counts → crowd serves n counts = 1
  | 0, _, h => if_pos h
  | n + 1, _, h => by simp only [crowd, crowd_of_crowded n (h.oneMore _), mean_const]

theorem crowd_le_succ : ∀ (n : ℕ) (counts : Fin (m + 1) → ℕ), crowd serves n counts ≤ crowd serves (n + 1) counts
  | 0, counts => by
    by_cases h : Crowded serves counts
    · rw [crowd_of_crowded 0 h, crowd_of_crowded 1 h]
    · rw [crowd, if_neg h]; exact zero_le
  | n + 1, counts => ENNReal.tsum_le_tsum fun copy => mul_le_mul_right (crowd_le_succ n _) _

theorem crowd_mono (counts : Fin (m + 1) → ℕ) : Monotone fun n => crowd serves n counts := monotone_nat_of_le_succ fun n => crowd_le_succ n counts

theorem uniform_cons (n : ℕ) : PMF.uniformOfFintype (Fin (n + 1) → Fin (m + 1)) =
    (PMF.uniformOfFintype (Fin (m + 1))).bind fun copy => (PMF.uniformOfFintype (Fin n → Fin (m + 1))).map (Fin.cons copy) := by
  ext choice
  rw [PMF.bind_apply, tsum_eq_single (choice 0) fun copy ne => ?_, PMF.map_apply, tsum_eq_single (Fin.tail choice) fun rest ne => ?_]
  · simp [PMF.uniformOfFintype_apply, pow_succ', ENNReal.mul_inv]
  · exact if_neg fun e => ne (by rw [e]; simp)
  · rw [PMF.map_apply]
    exact mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun rest => if_neg fun e => ne (by rw [e]; simp))

theorem crowd_eq : ∀ (n : ℕ) (counts : Fin (m + 1) → ℕ), crowd serves n counts = eventProbability (PMF.uniformOfFintype (Fin n → Fin (m + 1)))
    {choice | ∃ copy, serves < counts copy + (Finset.univ.filter (choice · = copy)).card}
  | 0, counts => by
    rw [crowd, eventProbability]
    split_ifs with h
    · exact ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ _ => by simpa [Crowded] using h).symm
    · exact ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_right.2 fun _ mem => (h (by simpa [Crowded] using mem)).elim)).symm
  | n + 1, counts => by
    rw [crowd, uniform_cons, eventProbability, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun copy => congrArg _ ?_
    rw [crowd_eq n, eventProbability, PMF.toOuterMeasure_map_apply]
    refine congrArg _ (Set.ext fun rest => exists_congr fun c => ?_)
    rw [Fin.card_filter_univ_succ']
    simp only [oneMore, Fin.cons_zero, Fin.cons_succ, Nat.add_assoc]

theorem crowd_zero (copies b : ℕ) : crowd (m := copies - 1) serves b (fun _ => 0) = overload copies serves b := by
  rw [crowd_eq, overload]
  simp only [Nat.zero_add]

/-! ## Along a world -/

variable {I : Interface}

/-- The mean of a value. -/
def avg {α : Type} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

theorem avg_bind {α β : Type} (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) : avg (p.bind k) f = avg p fun a => avg (k a) f := by
  simp only [avg, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem avg_pure {α : Type} (a : α) (f : α → ℝ≥0∞) : avg (PMF.pure a) f = f a := by
  rw [avg, tsum_eq_single a fun b ne => by simp [PMF.pure_apply, ne]]
  simp

theorem avg_map {α β : Type} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) : avg (p.map g) f = avg p fun a => f (g a) := by
  rw [PMF.map, avg_bind]
  simp only [Function.comp_def, avg_pure]

theorem avg_le {α : Type} (p : PMF α) {f : α → ℝ≥0∞} {x : ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ x) : avg p f ≤ x := by
  refine (ENNReal.tsum_le_tsum (g := fun a => p a * x) fun a => ?_).trans (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  by_cases zero : p a = 0
  · simp [zero]
  · exact mul_le_mul_right (h a zero) _

theorem avg_mono {α : Type} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) : avg p f ≤ avg p g :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases zero : p a = 0
    · simp [zero]
    · exact mul_le_mul_right (h a zero) _

theorem event_eq_avg {α : Type} (p : PMF α) (E : Set α) : eventProbability p E = avg p fun a => if a ∈ E then 1 else 0 := by
  rw [eventProbability, PMF.toOuterMeasure_apply, avg]
  exact tsum_congr fun a => by by_cases h : a ∈ E <;> simp [Set.indicator, h]

end FlashProve.Compiler.Twin
