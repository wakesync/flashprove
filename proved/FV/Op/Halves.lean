-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The instructions of halves.rs. -/
import FV.Val
namespace FV.Op.Table
variable (R : Base) (x : List Val) (w : List ℕ)

/-- What a bit weighs under the coin c. -/
def weight {K : Type} [CommRing K] (eq : Bool) (c : K) (set : Prop) [Decidable set] : K := if set then c else if eq then 1 - c else 1

/-- Gives a table one more bit, the lowest: each of the m entries that are read in a row becomes two, under the row's coin. -/
noncomputable def halve : Val :=
  let rows := w.getD 0 0; let m := w.getD 1 0; let first := w.getD 2 0; let stride := w.getD 3 0; let place := w.getD 4 0; let step := w.getD 5 0
  .table R (2 * m * rows) fun i => let d := i / (2 * m); let j := i % (2 * m)
    (x.getD 0 .none).tab R (first + stride * d + j / 2) * weight (w.getD 6 0 != 0) ((x.getD 1 .none).tab R (place + step * d)) (j % 2 = 1)

/-- y ^ e, or y ^ e + y, for the entries y from a place on. -/
noncomputable def raise : Val := .table R (w.getD 0 0) fun d => let y := (x.getD 0 .none).tab R (w.getD 1 0 + d)
  y ^ (w.getD 3 0 + 2 ^ 64 * w.getD 4 0) + if w.getD 2 0 = 0 then 0 else y
end FV.Op.Table
