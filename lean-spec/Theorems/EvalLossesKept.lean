-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.Nearness
import Proofs.Facts.Blockwise
import Proofs.Facts.Scan
import Proofs.Facts.Softmax
set_option autoImplicit false
noncomputable section
open Finset KL.Eval
open scoped Classical
namespace Statements

/-! **The scan of int_hybrid decays approximately exponentially.** Let the test of the fixed tables pass (`CheckerProgram`). For an integer $z$, let $E(z) = 2^{z / 2^{22}}$.
Each downscaling factor $S_i$ with $i < 48$ (`KL.Eval.Hybrid.downscale`) and its logarithm $\Lambda_i$ (`KL.Eval.Hybrid.downscale`) satisfy $|S_i E(\Lambda_i) / 2^{15} - 1| \le 2^{-7}$.
Take a scan mode (standard or extended scan), an integer $f \ge 0$ and, for each position $k$, integers $w_k$, $\delta_k$ and $\ell_k$. Let $M_k$ be the scan state after position $k$ (`KL.Eval.Hybrid.ScanState.next`), from the first scan state of `KL.Eval.Hybrid.Mamba2.gatedScan`. Take positions $j \le t$.

- Let $p$ be the coefficient of $M_j$ for $M_t$ (`KL.Eval.Hybrid.ScanState.next`), divided by $16$ if the scan is extended.
- Let $L = \lfloor \lambda / 16 \rfloor + \ell_t$, where $\lambda$ is the logarithmic decay of $M_t$.
Then $L \ge 2^{22} f$. Let $\Gamma$ be the value of the gain table at $L$ (`KL.Eval.Hybrid.exp2Decay`). If $L < 30 \cdot 2^{22}$, there is an integer $z$ with
$$\Big| z - \Big( w_j + \ell_t - \sum_{j < k \le t} \delta_k / 16 \Big) \Big| < 1,$$
$$\big| p\, \Gamma / 2^{12} - E(z) \big| \le E(z) / 31 + 5 E(L).$$ -/
theorem scanDecays
    (passes : validityChecker.fixedTablesPass () = true) :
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
          E z / 31 + 5 * E level) := by
  with_reducible_and_instances exact @Proved.scanDecays passes

end Statements
