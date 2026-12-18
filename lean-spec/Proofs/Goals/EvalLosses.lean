-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.TableTest
import Statements.Nearness
import KL.EvalTop
set_option autoImplicit false
noncomputable section
open Finset KL.Eval
open scoped Classical
namespace Statements

def Goal.scanDecays : Prop :=
  ∀
    (passes : testFixedTables () = true),
    let E (z : ℤ) : ℝ := 2 ^ (z / 2 ^ 22 : ℝ)
    (∀ i < 48, |Hybrid.downscale i / 2 ^ 15 *
      E (Hybrid.downscaleLog i) - 1| ≤ 1 / 128) ∧
    ∀ (extended : Bool) (f : ℤ) (w δ ℓ : ℕ → ℤ) (j t : ℕ), 0 ≤ f → j ≤ t →
      let M (k : ℕ) : Hybrid.ScanState := walk ⟨-2 ^ 29, 0, 0, 0, 0⟩
        (fun i old => old.next extended f (w i) (δ i) (ℓ i)) (k + 1)
      let p : ℝ := (M j).coefficient (M t) / if extended then 16 else 1
      let level := (M t).logDecay / 16 + ℓ t
      f * 2 ^ 22 ≤ level ∧ (level < 30 * 2 ^ 22 → ∃ z : ℤ,
        |16 * z - (16 * (w j + ℓ t) - ∑ k ∈ Ioc j t, δ k)| < 16 ∧
        |p * (Hybrid.exp2Gain.value level / 2 ^ 12) - E z| ≤
          E z / 31 + 5 * E level)

def Goal.softmaxLosesLittle : Prop :=
  ∀ (f : ℤ → ℤ) (near : IsNearExp f),
    ∃ n : ℝ, 64 ≤ n ∧ ∀ t < 8192, ∀ score : ℕ → ℤ,
      let s := largest score t
      let p (j : ℕ) : ℤ := f (s - score j)
      let P := ∑ j ∈ range (t + 1), p j
      let y (j : ℕ) := Real.exp ((score j - s : ℤ) / n)
      let Y := ∑ j ∈ range (t + 1), y j
      |P / f 0 - Y| ≤ Y / 3 + 1 / 8 ∧
      ∑ j ∈ range (t + 1) with p j ≤ 0, y j ≤ 3 / 16 ∧
      ∀ σ, 18 * 8192 * f 0 ≤ σ → 16 ≤ σ / P

def Goal.blockwiseSoftmaxLosesLittle : Prop :=
  ∀
    (passes : testFixedTables () = true)
    (t : ℕ) (within : t < 2 ^ 17) (score : Vec ℤ),
    let p := Hybrid.Blockwise.weights ⟨8192, 2048, 22, 5⟩ score t
    let ρ : ℝ := 1877004 / 2 ^ 22
    let ν := 2 ^ 17 / Real.log (1 / ρ)
    let y j := Real.exp ((score j - largest score t : ℤ) / ν)
    let seen := range (t + 1)
    (∀ j ≤ t, |p j / 2 ^ 44 - y j| ≤ y j / 15 + 1 / 2000 + 1 / 2 ^ 21) ∧
    ∑ j ∈ seen with p j = 0, y j ≤ 65 / (2 ^ 9 * ρ) *
      ∑ j ∈ seen with p j ≠ 0, y j + (t + 1) / 2 ^ 21 ∧
    64 ≤ 2 ^ 68 / ∑ j ∈ seen, p j

end Statements
