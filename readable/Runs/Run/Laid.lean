-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Forms of the layout in bf16 that evaluate each number once. -/
import Run.Veils
noncomputable section
namespace Readable.Kernel
open Model
variable {α β : Type}
def letters (s : String) : List ℕ := s.toList.map (·.toNat)
def before := delta% Quick.before
theorem before_eq (s t : String) : before (letters s) (letters t) = decide (s < t) := Bool.eq_iff_iff.2 ((Quick.before_iff ..).trans decide_eq_true_iff.symm)
variable [M : Bfloat] (oracles : List (String × List Shape))
def laid : List Kept :=
  let all := oracles.map fun o => nowAll (nowBoth now (nowBoth now now)) (o.2.map fun x => (volume x.rows / M.cards, volume x.columns, ceilDiv x.bits 8))
    (layTensors 0 0 M.cards (M.rowLength / 4 / M.cards) 1024 ·)
  nowAll (nowBoth (nowAll now) now) (oracles.zipWith (fun o k => (letters o.1, k.rows)) all) fun named =>
    named.zipWith (fun o k => { k with first := M.cards * ((named.filter (before ·.1 o.1)).map (·.2)).sum }) all
theorem laid_eq : Bfloat.layout oracles = laid oracles := by
  simp only [Bfloat.layout, layOracles, laid, now_eq, nowAll_eq, nowBoth_eq, List.zipWith_map_right, List.zipWith_map_left, List.zipWith_self, List.map_map, List.filter_map,
    Function.comp_def, before_eq]; rfl
def stacked : Frame := nowAll (nowBoth now now) ((laid oracles).map fun k => (k.first, k.rows)) fun l =>
  ⟨M.cards, M.symbols, 2 ^ 20, M.rowLength, (l.sortBy (·.1 ≤ ·.1)).map (·.2), if 2 ^ 28 < M.rowLength then 4 else 1⟩
theorem stacked_eq : Bfloat.stackFrame oracles = stacked oracles := by
  simp only [stacked, now_eq, nowAll_eq, nowBoth_eq, ← laid_eq, List.sortBy]; rw [← List.map_insertionSort (fun a b : Kept => decide (a.first ≤ b.first) = true) _ _ _ (by simp), List.map_map]; rfl
set_option maxHeartbeats 0 in
run_meta copies [``stacked]
end Readable.Kernel
open Readable
def Readable.Bfloat.layout.quick : type_of% @Bfloat.layout := @Kernel.laid.quick
theorem Readable.Bfloat.layout.quick_eq : @Bfloat.layout = @layout.quick := (funext₂ @Kernel.laid_eq).trans Kernel.laid.quick_eq
def Readable.Bfloat.stackFrame.quick : type_of% @Bfloat.stackFrame := @Kernel.stacked.quick
theorem Readable.Bfloat.stackFrame.quick_eq : @Bfloat.stackFrame = @stackFrame.quick := (funext₂ @Kernel.stacked_eq).trans Kernel.stacked.quick_eq
end
