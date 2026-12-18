-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How many bf16 numbers the sets of formats have. -/
import Run.Numbers
import Protocol.Sets
noncomputable section
namespace Readable.Kernel
open Quick
def magnitude (w : ℕ) : ℕ := let shift := (w.div 128).mod 256 |>.sub 1; ((w.mod 32768).sub (shift.mul 128)).shiftLeft shift
theorem spelled (w) (h : w < 2 ^ 16) : (limbsOf w).foldr (· + 2 ^ 64 * ·) 0 = if w < 32768 then (magnitude w : ℤ) else -magnitude w := by
  have e : (magnitude w : ℤ) = (w % 2 ^ 15 - 128 * (w / 128 % 256 - 1 : ℕ)) * 2 ^ (w / 128 % 256 - 1) := by
    show (((w % 32768 - (w / 128 % 256 - 1) * 128) <<< (w / 128 % 256 - 1) : ℕ) : ℤ) = _; rw [Nat.shiftLeft_eq]; push_cast; congr 1; omega
  have s : (-1 : ℤ) ^ (w / 2 ^ 15) = if w < 32768 then 1 else -1 := by split <;> [rw [show w / 2 ^ 15 = 0 by omega]; rw [show w / 2 ^ 15 = 1 by omega]] <;> rfl
  rw [e, limbsOf, s]; have : w / 128 % 256 - 1 < 256 := by omega
  generalize w / 128 % 256 - 1 = k at *; generalize (_ - _ : ℤ) = m; rw [← Nat.div_add_mod k 64, pow_add]
  have : k / 64 < 4 := by omega
  simp only [Nat.div_add_mod]; generalize k / 64 = j at *; interval_cases j <;> simp [List.range_succ] <;> split <;> ring
/-- The numbers from -low to high that are multiples of step. -/
def among (low high step : ℕ) : ℕ := List.countP.quick (fun w => Bool.rec false (Nat.ble (magnitude w) (Bool.rec high low (Nat.ble 32768 w))) (Nat.beq (Nat.mod (magnitude w) step) 0)) (List.range.quick 65536)
theorem among_eq (low high unit : ℕ) : (Values.listed ⟨-low, high, some unit⟩).length = among (low * 2 ^ 133) (high * 2 ^ 133) (2 ^ (133 - unit)) := by
  rw [among, ← List.countP.quick_eq, ← List.range.quick_eq, Values.listed, ← List.countP_eq_length_filter, List.countP_map]
  refine List.countP_congr fun w m => ?_
  simp only [Function.comp, spelled w (List.mem_range.1 m), both, decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
  have d : (2 : ℤ) ^ (133 - unit) ∣ magnitude w ↔ (magnitude w).mod (2 ^ (133 - unit)) = 0 := .trans (by rw [← Int.natCast_dvd_natCast, Nat.cast_pow]; rfl) (Nat.dvd_iff_mod_eq_zero ..)
  rw [← d]; cases h : Nat.ble 32768 w <;> simp only [← Bool.not_eq_true, Nat.ble_eq] at h <;> [rw [if_pos (by omega)]; rw [if_neg (by omega), dvd_neg]] <;>
    generalize magnitude w = m <;> zify <;> constructor <;> rintro ⟨a, b⟩ <;> refine ⟨by first | exact b.2 | nlinarith, by first | nlinarith [b.1] | exact ⟨by nlinarith, a⟩⟩
def tallies : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 0, 3), (2, 2, 117, 28674), (2, 2, 52, 12034), (4, 4, 52, 12290), (7, 7, 133, 33218), (2, 2, 16, 2818), (2 ^ 128 - 1, 2 ^ 128 - 1, 133, 65280), (0, 6144, 64, 9026), (0, 5120, 64, 8994), (128, 128, 20, 5378), (0, 2 ^ 56 - 1, 64, 14593), (0, 1024, 64, 8706)]
set_option maxRecDepth 1000000 in set_option maxHeartbeats 0 in
theorem tallied : ∀ q ∈ tallies, among (q.1 * 2 ^ 133) (q.2.1 * 2 ^ 133) (2 ^ (133 - q.2.2.1)) = q.2.2.2 := by
  simp only [tallies, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
def _root_.Readable.Values.listed.quick (v : Values) : List (List ℤ) :=
  (tallies.find? fun q => v = ⟨-q.1, q.2.1, some q.2.2.1⟩).elim v.listed fun q => (List.range.quick q.2.2.2).map (v.listed[·]!)
theorem _root_.Readable.Values.listed.quick_eq : Values.listed = Values.listed.quick := by
  funext v; unfold Values.listed.quick; cases e : tallies.find? _; rfl
  rw [Option.elim, ← tallied _ (List.mem_of_find?_eq_some e), ← among_eq, ← of_decide_eq_true (List.find?_some e :), ← List.range.quick_eq]
  exact List.ext_getElem (by simp) (by simp +contextual)
end Readable.Kernel
