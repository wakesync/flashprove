-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperFillCut.lean: every row that fits has a cut that meets the rules. -/
import KL.SuperFill
import KL.SuperBounds
import KL.SuperCut
namespace KL.Super
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries
variable {W : World} {B : Batch} {e : Env} {t r : Cell} {u : Ex} {C : Cut} {S : Site} {V : ℕ → ℤ} {ε Y H : ℤ}

/-- The step has its bits. -/
def Cut.Fits (C : Cut) (ε : ℤ) (V : ℕ → ℤ) : Prop := (∀ c < C.width, |V c| ≤ 2 ^ 126) ∧ C.squares V + ε < C.grain * C.width * ((2 ^ C.top - 1) * (2 ^ C.top - 1))
theorem Cut.fits_of {A} (h : ∀ c < C.width, |V c| ≤ A) (k : A ≤ 2 ^ 126 ∧ C.width * (A * A) + ε < C.grain * C.width * ((2 ^ C.top - 1) * (2 ^ C.top - 1))) : C.Fits ε V :=
  ⟨fun c hc => (h c hc).trans k.1, (add_le_add_left (abs_le.1 (abs_sum_le fun c hc => abs_mul_le (h c hc) (h c hc))).2 _).trans_lt k.2⟩
theorem Cut.step_lt (ho : 0 < C.grain * C.width) (hε : 0 ≤ ε) (k : C.Fits ε V) : C.step ε V < 2 ^ C.top := by
  obtain ⟨d0, d1, -⟩ := C.step_is ho hε V; have p := two_pow_pos C.top
  have := abs_lt_of_sq_lt_sq' (by simpa only [pow_two] using lt_of_mul_lt_mul_left (d1.trans_lt k.2) (by positivity))
    (show 0 ≤ (2 : ℤ) ^ C.top - 1 by omega)
  omega
def Cut.roots (C : Cut) (ε : ℤ) (V : ℕ → ℤ) : List (ℕ × ℤ) := let d := C.step ε V; let q := C.squares V + ε; let g : ℤ := C.grain * C.width
  [(C.cap + 1, min d (2 ^ (C.cap + 1) - 1)), (C.top, d - min d (2 ^ (C.cap + 1) - 1)), (C.room, g * (d * d) - 1 - q), (C.room, q - g * ((d - 1) * (d - 1)))]
theorem padded_of {w z} (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) w []) (hz : ∀ a ∈ z, a.val W e = 0) : (padded t w z).At W e := laid_of h (fun _ => s _) hz
theorem Cut.root_of (ho : C.ok) (hε : 0 ≤ ε) (z : C.grain * C.width * (2 * 2 ^ C.top) ≤ (2 : ℤ) ^ C.room) (d3 : C.step ε V < 2 ^ C.top) (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) 0 (C.roots ε V)) (hu : u.val W e = C.squares V + ε) :
    (C.root t u).At W e ∧ (C.full t).val W e = C.step ε V := by
  obtain ⟨d0, d1, d2⟩ := C.step_is ho.2.2.2.2.1 hε V
  have g : (0 : ℤ) ≤ C.grain * C.width := by positivity
  have m := mul_le_mul_of_nonneg_left d3.le g; have := two_pow_pos (C.cap + 1)
  obtain ⟨s1, s2, r1, r2, r3⟩ := s
  replace s1 := s1 (by omega) (by dsimp only; omega); replace s2 := s2 (by omega) (by dsimp only; omega); replace r1 := r1 (by omega) (by linarith); replace r2 := r2 (by omega) (by linarith)
  simp only [zero_add] at s1 s2 r1 r2 r3
  have v : (C.full t).val W e = C.step ε V := by simp [Cut.full, s1, s2]
  refine ⟨padded_of h r3 ?_, v⟩
  simp only [List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Ex.val_ofNat, Cell.val_number, r1, r2, hu, v, val_ones, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨by ring, by ring, ?_⟩
  by_cases c : C.step ε V < 2 ^ (C.cap + 1); · rw [Nemotron.none_of h (by omega), zero_mul]
  rw [all_ones h (s1.trans (min_eq_right (by omega)))]; simp

def Site.keys (S : Site) : List String := ["rest", "root", "factor", "value", "sums", "out", "features"].map (S.scope ++ ·)
/-- The excess over the box has its bits. The row's length is under Y + H. -/
def Site.boxed (S : Site) (Y H : ℤ) : Prop := let C := S.C; C.grain * C.width * (2 * 2 ^ C.top) ≤ (2 : ℤ) ^ C.room ∧
  (0 ≤ Y ∧ 0 ≤ H ∧ C.grain * C.width * (2 ^ C.top) ^ 2 ≤ (2 ^ C.shift * Y) ^ 2 ∧ C.width ≤ 4 * H ^ 2) ∧
  -2 ^ S.X.excess < (S.X.middle - (Y + H)) / 2 ^ S.X.low ∧ (Y + H + S.X.middle) / 2 ^ S.X.low - (2 ^ S.X.held - 1) < 2 ^ S.X.excess
instance : Decidable (S.boxed Y H) := by unfold Site.boxed; infer_instance
end KL.Super
