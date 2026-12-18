-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The places of long runs fit, at all sizes. -/
import KL.BridgePacked
open KL KL.Klv KL.Bridge
namespace Consts
theorem entry_runs (T : Papers) {j} (h : j < T.slots) : (Papers.entries (longRuns T))[j]! = if T.spans ≤ 64 ∧ 32 ≤ j % T.spans then 32 else 0 := by
  have s : (longRuns T).size = 4 * T.slots := by simp [longRuns, ByteArray.size]
  have e : Quick.Run.L ((longRuns T).extract (4 * j) (4 * j + 4)) = [if T.spans ≤ 64 ∧ 32 ≤ j % T.spans then 32 else 0, 0, 0, 0] := by
    refine List.ext_getElem (by simp [Quick.Run.L, longRuns]; omega) fun i _ b => ?_
    have : (4 * j + i) / 4 = j := by simp at b; omega
    simp only [Quick.Run.L, longRuns, ByteArray.data_extract, Array.getElem_toList, Array.getElem_extract, Array.getElem_map, Array.getElem_range, this, Nat.mul_add_mod]
    match i, b with | 0, _ | 1, _ | 2, _ | 3, _ => simp
  simp only [Papers.entries, s, Nat.mul_div_cancel_left _ (show 0 < 4 by omega)]
  rw [getElem!_pos _ _ (by simpa), Array.getElem_map, Array.getElem_range, e]; split <;> rfl
theorem runs_fit (T : Papers) (some : T.spans ≠ 0) (least : ∀ q ∈ T.lists, ∀ j < T.spans, q.2.2[j]! ≤ if T.spans ≤ 64 ∧ 32 ≤ j then 32 else 0) {n} (reach : n ≤ T.slots ∧ (n ≤ 32 ∨ 64 < T.spans)) :
    T.Fits (longRuns T) ∧ ∀ j < n, (Papers.entries (longRuns T))[j]! = 0 := by
  refine ⟨⟨by simp [longRuns, ByteArray.size, some], .inr fun j h => ?_⟩, fun j h => by have := Nat.mod_le j T.spans; rw [entry_runs T (by omega), if_neg (by omega)]⟩
  rw [entry_runs T h, entry_runs T (show j - 1 < _ by omega)]
  refine ⟨?_, fun q m => least q m _ (Nat.mod_lt _ (by omega))⟩
  by_cases z : j % T.spans = 0; · simp [z]
  have : (j - 1) % T.spans = j % T.spans - 1 := by
    have := Nat.mod_lt j (Nat.pos_of_ne_zero some)
    rw [show j - 1 = T.spans * (j / T.spans) + (j % T.spans - 1) by have := Nat.div_add_mod j T.spans; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [this]; split_ifs <;> omega
end Consts
