-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of a stage's step 6. -/
import Direct.Twins.Rows
import Direct.StageHalfSums
import Protocol.Fold
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
twin_structure OneRow
variable [Setting]
namespace Mind
/-- A register may hold a function of n numbers. -/
def setForm (m : Mind) (i : ℕ) (f : Hid → (ℕ → F) → F) : Mind := m.set "stage" i fun h l => f h fun j => (l.getD j 0 : ℕ)
def form (m : Mind) (i n : ℕ) (h : Hid) (x : ℕ → F) : F := m.get "stage" i h ((List.range n).map fun j => (x j).val)
def onlyRows (w rows : ℕ) : Layout := ⟨0, w, 0, rows, []⟩
def cornersOf (x : TwoRows.V) (c : CoinV) : Samples F := ⟨(x.a [·]), (x.b [·]), c, 0, 0, 0, fun _ => none, 0⟩
/-- The held syndromes on (card, row, lane, number), folded at a point with k coordinates and weighed by z. -/
def sample (m : Mind) (h : Hid) (k rows held : ℕ) (z lambda point : ℕ → F) : F := ∑ n ∈ range held, z n *
  (onlyRows (k - 5) rows).fold lambda (KL.eqF (fun i => point (5 + i)) (k - 5)) (onLanes point) (m.get "stage" 1 h [·, ·, ·, n])
def samples (x : TwoRows.V) (held k : ℕ) (c : CoinV) (z ρ : List CoinV) (masks : SecretV) (m : Mind) : Mind := m.say fun h l =>
  let j := l[0]! / 4; let i := l[0]! % 4; let g := log2 held; let rows := Arr.size.V x.a
  m.sample h k rows held (KL.eqF (z[g * j + ·]!.val 0) g) ((cornersOf x c).corner (onlyRows 0 rows) i) (ρ[k * j + ·]!.val 0) +
    m.of masks h [j, i]
/-- Forms 2 and 3 are λ Q λ and λ l. -/
def corners (x : TwoRows.V) (c : CoinV) (m : Mind) : Mind :=
  let rows := Arr.size.V x.a; let lambda := (cornersOf x c).lambda (onlyRows 0 rows);
  let s (r) (l : List F) := ∑ j ∈ range 4, KL.eqF r 2 j * l.getD j 0
  { m with summand h r := s r [2⁻¹ ^ 2, -2⁻¹ ^ 2] * m.form 2 rows h (lambda r) + s r [2⁻¹, 2⁻¹] * m.form 3 rows h (lambda r) }
/-- Form 4 is what the rounds sum. A slope goes along coordinate a, with coins before it and the sample's point behind. -/
def lanes (y : OneRow.V) (m : Mind) : Mind := let k := y.points.length
  let value (a j : ℕ) (h) (r : ℕ → F) (t : F) :=
    m.sample h k y.lambda.shape.head! y.weights.shape[1]! (y.weights [j, ·]) (y.lambda [·]) fun b =>
      if b < a then r b else if b = a then t else y.points[b]! [j]
  { m with summand := m.form 4 k, further a j h r := value a j h r 1 - value a j h r 0 + m.of y.pads h [a, j] }
at_hint "samples" b : TwoRows × ℕ × ℕ × Coin × List Coin × List Coin × Secret =>
  samples b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2
at_hint "corners" b : TwoRows × Coin => corners b.1 b.2
at_hint "lanes" b : OneRow => lanes b
end Mind
end Readable.Direct
