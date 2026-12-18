-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Counting/Dist/Block.lean: the quick checker's numbers of a block for any count v of sums, any letter share q and any list ρ
(after Theory/Cube2/CkVBlock.lean).
-/
import Theory.Cube2.CkVBlock

set_option autoImplicit false

namespace Counting.Cert.Dk
open Finset HZ Cube Cube.Ck Cube2 Cube2.Ck Cube2.Ck.V

noncomputable section

/-- Entry i of rho over 2^48, rounded up, and above kap. -/
def rhG (kap : ℕ) (rho : List ℕ) (i : ℕ) : ℕ := mx (nth rho i >>. ♮152) kap +. ♮1

/-- h at entry i of rho, over 2^(48 v); θ = tn / 2^48. -/
def hG (v kap : ℕ) (rho : List ℕ) (tn i : ℕ) : ℕ :=
  fy (mx (rhG kap rho i) tn) fun mu => fy (mu -. kap) fun d => mu ^. v *. mx d tn /. d +. ♮1

/-- C(c, j) (h j - h 64) at j = i + 1. -/
def bG (v kap : ℕ) (rho : List ℕ) (c tn hJ i : ℕ) : ℕ :=
  fy (i +. ♮1) fun j => fy (j >>. ♮1) fun j2 => cho c j *. (hG v kap rho tn j2 -. hJ)

theorem rhG_eq (kap : ℕ) (rho : List ℕ) (i : ℕ) : rhG kap rho i = max (rho.getD i 0 / 2 ^ 152) kap + 1 := by
  unfold rhG
  rw [mx_eq, nth_eq, shr_eq]

theorem hG_eq (v kap : ℕ) (rho : List ℕ) (tn i : ℕ) : hG v kap rho tn i =
    max (rhG kap rho i) tn ^ v * max (max (rhG kap rho i) tn - kap) tn / (max (rhG kap rho i) tn - kap) + 1 := by
  unfold hG
  rw [fy_eq, fy_eq, mx_eq, mx_eq]
  rfl

theorem bG_eq (v kap : ℕ) (rho : List ℕ) (c tn hJ i : ℕ) :
    bG v kap rho c tn hJ i = c.choose (i + 1) * (hG v kap rho tn ((i + 1) / 2) - hJ) := by
  unfold bG
  rw [fy_eq, fy_eq, cho_eq, shr_eq]
  rfl

end

end Counting.Cert.Dk
