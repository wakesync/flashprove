-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the layouts of index and stages must keep. -/
import Protocol.OpenOracles
import Protocol.Matrix
import Protocol.Table
namespace Readable
open KL List

/-- Tensors of these shapes lie apart in their parts, and the parts fit so many runs. -/
def laidApart (runs run : ℕ) (parts : List (ℕ × ℕ)) (tensors : List Placement) (shapes : List (List ℕ)) : Bool :=
  (parts.map (·.1)).sum ≤ runs ∧ (∀ q ∈ parts, q.2 ≤ run) ∧
  tensors.Pairwise (fun a b => a.part = b.part → a.first + a.rows * a.pitch ≤ b.first) ∧
  Forall₂ (fun t shape => t.rows = shape[1]! ∧ shape.getLast! ≤ t.pitch ∧ (1024 ∣ shape.getLast! → t.pitch = shape.getLast!) ∧
    t.first + t.rows * t.pitch ≤ parts[t.part]!.1 * parts[t.part]!.2) tensors shapes
/-- The tables differ, aren't empty and fit the rows, whose syndromes' bits fill Y. -/
def wellLaid (tables : List Placed) (A : Matrix) (Y : Table) (cards sides rows : ℕ) : Bool :=
  cards ∣ 64 ∧ sides ∣ cards ∧ 0 < rows ∧ (cards ≤ 8 ∧ cards * (tables.map fun t => t.places * t.rows).sum < 2 ^ 37) ∧
  Y.J2 * Y.rows = rows * A.width ∧ A.syndromes / 16 * A.committed / sides ≤ Y.A ∧
  (tables.all fun t => 0 < t.places * t.rows ∧ t.rows ≤ rows) ∧ (tables.map (·.id)).Nodup
end Readable
