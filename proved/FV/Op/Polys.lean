-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The instruction of polys.rs. The word 0 ends a product, 1 ends a sum, which is the next entry, and the others name a factor, which may be an earlier entry. -/
import FV.Val
namespace FV.Op.Polys

/-- The state is the entries so far, the sum and the product. -/
def step {K : Type} [CommRing K] (cell : List K → ℕ → K) (s : List K × K × K) : ℕ → List K × K × K
  | 0 => (s.1, s.2.1 + s.2.2, 1)
  | 1 => (s.1 ++ [s.2.1], 0, 1)
  | t + 2 => (s.1, s.2.1, s.2.2 * cell s.1 t)
noncomputable def cell (R : Base) (x : List Val) (own : List R.K) (t : ℕ) : R.K := if t % 16384 = 16383 then own.getD (t / 16384) 0 else (x.getD (t % 16384) .none).tab R (t / 16384)
noncomputable def after (R : Base) (x : List Val) (w : List ℕ) : List R.K × R.K × R.K := w.foldl (step (cell R x)) ([], 0, 1)
noncomputable def eval (R : Base) (x : List Val) (w : List ℕ) : Val := .table R (after R x w).1.length ((after R x w).1.getD · 0)
end FV.Op.Polys
