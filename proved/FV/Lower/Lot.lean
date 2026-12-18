-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A leaf of Made.lot as jobs, which read its bytes as one-hots. -/
import FV.Lower.Job
namespace FV.Low.Lot
open KL (Var)

/-- The count groups from first on, which have n places each. The place y in a group is drawn by the digits n q + y under g. -/
def job (d : KL.Lot) (bytes : Reg) (first count n : ℕ) : Job :=
  let s : Var := ⟨d.S - 1, 0⟩; let j1 : Var := ⟨d.J1 - 1, 1⟩; let j2 : Var := ⟨d.J2 - 1, 2⟩; let k : Var := ⟨d.j - 1, 3⟩
  let i : Var := ⟨count - 1, 4⟩; let y : Var := ⟨n - 1, 5⟩; let q : Var := ⟨(d.g - 1) / n, 6⟩
  let G := d.groups
  let row := Lin.ofAff ⟨first, [(d.J1 * d.J2 * d.j * G, s), (d.J2 * d.j * G, j1), (d.j * G, j2), (G, k), (1, i)]⟩
  let place := Lin.ofAff ⟨d.g * first * d.J2, [(d.J1 * d.A * d.J2, s), (d.A * d.J2, j1), (1, j2), (d.g * d.J2, i), (d.J2, y)]⟩
  let byte := Lin.ofAff ⟨(d.q0 + first) * d.S, [(1, s), (d.J2 * d.w * d.S, j1), (d.w * d.S, j2), (d.Q * d.S, k), (d.S, i)]⟩
  let digit := Lin.ofAff ⟨0, [(1, y), (n, q)]⟩
  ⟨1, [s, j1, j2, k, i, y, q].filter (·.top ≠ 0), [row, place], [.within d.g digit, ⟨.byte bytes d.g, [byte, digit]⟩]⟩

/-- The full groups, and the short one. -/
def jobs (d : KL.Lot) (bytes : Reg) : List Job :=
  (if 0 < d.A / d.g then [job d bytes 0 (d.A / d.g) d.g] else []) ++ if 0 < d.A % d.g then [job d bytes (d.A / d.g) 1 (d.A % d.g)] else []
def Sized (d : KL.Lot) : Prop := 0 < d.S ∧ 0 < d.J1 ∧ 0 < d.J2 ∧ 0 < d.j ∧ 0 < d.g ∧ 0 < d.A
instance (d) : Decidable (Sized d) := by unfold Sized; infer_instance
end FV.Low.Lot
