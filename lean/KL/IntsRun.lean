-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsRun.lean: the curves' gates, run on all settings of the planes that they read. -/
import KL.Ints
namespace KL.Ints
open Finset Function Spec

def look (y : ℕ) (above below : ℤ) (g : ℕ) : Plane → ℤ
  | .low i => if y.testBit i then 1 else 0
  | .above => above
  | .below => below
  | .gate i => if g.testBit i then 1 else 0
/-- Runs the gates from the n-th on, each form within 0..3, and then asks the last question. -/
def run (p : ℕ → Plane → ℤ) (last : (Plane → ℤ) → Bool) : List Form → ℕ → ℕ → Bool
  | [], _, g => last (p g)
  | f :: fs, n, g => match f.val (p g) with
    | 0 | 1 => run p last fs (n + 1) g
    | 2 | 3 => run p last fs (n + 1) (g ||| 2 ^ n)
    | _ => false
def tail (f : Form) (n : ℕ) : Form := (f.1, f.2.drop n)
def expLast (p : Plane → ℤ) : Bool := 0 ≤ coarse.val p ∧ coarse.val p ≤ 16384 ∧ 1 ≤ (tail fine 1).val p ∧ (tail fine 1).val p ≤ 505
def shareLast (p : Plane → ℤ) : Bool := 0 ≤ (tail share 2).val p ∧ (tail share 2).val p ≤ 2045
theorem exp_top : run (look (1023 * 2 ^ 12) 0 1) (fun p => coarse.val p = 16384 ∧ (tail fine 1).val p = 505) exp.gates 0 0 := by decide +kernel
def runs (y : ℕ) : Bool := (run (look (y * 2 ^ 12) 0 0) expLast exp.gates 0 0 ∧ run (look (y * 2 ^ 12) 1 0) expLast exp.gates 0 0) ∧
  run (look (y * 2 ^ 22) 0 0) shareLast sigmoid.gates 0 0 ∧ run (look (y * 2 ^ 22) 1 0) shareLast sigmoid.gates 0 0 ∧ run (look (y * 2 ^ 22) 0 1) shareLast sigmoid.gates 0 0
set_option Elab.async false
theorem runs0 : ∀ y < 64, runs (64 * 0 + y) := by decide +kernel
theorem runs1 : ∀ y < 64, runs (64 * 1 + y) := by decide +kernel
theorem runs2 : ∀ y < 64, runs (64 * 2 + y) := by decide +kernel
theorem runs3 : ∀ y < 64, runs (64 * 3 + y) := by decide +kernel
theorem runs4 : ∀ y < 64, runs (64 * 4 + y) := by decide +kernel
theorem runs5 : ∀ y < 64, runs (64 * 5 + y) := by decide +kernel
theorem runs6 : ∀ y < 64, runs (64 * 6 + y) := by decide +kernel
theorem runs7 : ∀ y < 64, runs (64 * 7 + y) := by decide +kernel
theorem runs8 : ∀ y < 64, runs (64 * 8 + y) := by decide +kernel
theorem runs9 : ∀ y < 64, runs (64 * 9 + y) := by decide +kernel
theorem runs10 : ∀ y < 64, runs (64 * 10 + y) := by decide +kernel
theorem runs11 : ∀ y < 64, runs (64 * 11 + y) := by decide +kernel
theorem runs12 : ∀ y < 64, runs (64 * 12 + y) := by decide +kernel
theorem runs13 : ∀ y < 64, runs (64 * 13 + y) := by decide +kernel
theorem runs14 : ∀ y < 64, runs (64 * 14 + y) := by decide +kernel
theorem runs15 : ∀ y < 64, runs (64 * 15 + y) := by decide +kernel
theorem all_run (y) (h : y < 1024) : runs y := by
  have r := Nat.mod_lt y (show 0 < 64 by omega); have : y / 64 < 16 := by omega
  rw [← Nat.div_add_mod y 64]
  interval_cases y / 64
  exacts [runs0 _ r, runs1 _ r, runs2 _ r, runs3 _ r, runs4 _ r, runs5 _ r, runs6 _ r, runs7 _ r, runs8 _ r, runs9 _ r, runs10 _ r, runs11 _ r, runs12 _ r, runs13 _ r, runs14 _ r, runs15 _ r]
theorem exp_runs : ∀ y < 1024, run (look (y * 2 ^ 12) 0 0) expLast exp.gates 0 0 ∧ run (look (y * 2 ^ 12) 1 0) expLast exp.gates 0 0 := fun y h => (of_decide_eq_true (all_run y h)).1
theorem sigmoid_within : ∀ y < 1024, run (look (y * 2 ^ 22) 0 0) shareLast sigmoid.gates 0 0 := fun y h => (of_decide_eq_true (all_run y h)).2.1
theorem sigmoid_above : ∀ y < 1024, run (look (y * 2 ^ 22) 1 0) shareLast sigmoid.gates 0 0 := fun y h => (of_decide_eq_true (all_run y h)).2.2.1
theorem sigmoid_below : ∀ y < 1024, run (look (y * 2 ^ 22) 0 1) shareLast sigmoid.gates 0 0 := fun y h => (of_decide_eq_true (all_run y h)).2.2.2
end KL.Ints
