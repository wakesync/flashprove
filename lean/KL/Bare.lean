-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bare.lean: the check on trees without salt, and the chance of guessing a part of a leaf. -/
import KL.Plan
namespace KL
open scoped ENNReal

def commits (ms : List Move) : List (ℕ × ℕ × ℕ) := ms.filterMap fun | .commit id n rows => some (id, n, rows) | _ => none
def madeIn (ms : List Move) : List (ℕ × ℕ × Made) := ms.flatMap fun | .draw _ _ made _ => made | _ => []
/-- The number of parts of a leaf without salt, or 0. -/
def Programs.parts (S : Programs) (tree : ℕ) : ℕ := if S.cards.getD tree 0 ∈ [1, 2, 4, 8] then S.cards.getD tree 0 else if S.cards.getD tree 0 = 16 then 1 else 0
namespace Plans
variable (S : Programs) (H : Plans)
/-- The tails have two points to spare. -/
def roomy : Item → Bool
  | .rows f _ cnt T => H.view.weight f * (H.view.answers.filter (·.2.1 = f)).length + asked (S.online false) f + 2 ≤ H.view.reach f T ∧ T * cnt ≤ H.size
  | _ => false
/-- The c parts of f's leaves, with the items that have room. A word is answered at far points only, a binary root once, at binary coins. -/
def veils (ds : List ℕ) (made : List (ℕ × ℕ × Made)) (good : List Item) (k c f rows : ℕ) : Bool :=
  (∀ a ∈ H.view.answers, a.2.1 = f → a.2.2 ∈ ds ∧ ∀ m ∈ made, m.1 = a.2.2 → (match m.2.2 with | .far _ => width f = 16 ∧ H.view.weight f = 2 | .many g n => width f = 16 ∧ g ≠ 0 ∧ H.view.weight f ≤ n | .ext n => width f ≠ 16 ∧ H.view.extra f < n | _ => false : Bool)) ∧
  if width f = 16 then c ∣ rows ∧ k ≤ rows / c ∧ ∀ a < c, ∀ u < k,
    good.any fun | .rows g lo cnt _ => g = f ∧ lo ≤ rows / c * (a + 1) - k + u ∧ rows / c * (a + 1) - k + u < lo + cnt | _ => false
  else c = 1 ∧ 2 * k < rows ∧ H.size ≤ 2 ^ 64 ∧ (H.view.answers.filter (·.2.1 = f)).length ≤ 1 ∧
    good.any fun | .rows g lo cnt T => g = f ∧ cnt = rows ∧ ((T + 2) * cnt ≤ H.size ∧ T + 2 ≤ 2 ^ 32) ∧ (lo = 1 → cnt = 16) | _ => false
/-- **Every part of a leaf without salt ends with k such rows**, or holds over 2 k rows of words, all such. -/
def shutBy (z : State) (k : ℕ) : Bool := let ms := S.online false
  ((commits ms).map (·.1)).Nodup ∧ ∀ q ∈ (commits ms).zipIdx, let (f, n, rows) := q.1; let c := S.parts q.2
    0 < c → f ∈ z.oracles ∧ (f, [n - 1, rows - 1]) ∈ z.fixed ∧ n ≤ 2 ^ 31 ∧ H.veils (drawn ms) (madeIn ms) (H.view.items.filter (roomy S H)) k c f rows
def shut (k : ℕ) : Bool := H.shutBy S (S.last true (S.online false)) k
def hidden : ℕ := Nat.findGreatest (shut S H ·) 8
end Plans
variable {p : ℕ} [Big p] (S : System p) (H : Plans)
/-- Far points miss the domain, as when the domain holds squares and g is none. -/
def System.Away : Prop := ∀ q ∈ madeIn (S.online false), ∀ g, q.2.2.two = .far g → ∀ i < 2 ^ 31, ∀ c ≠ 0, S.pt i ≠ g * c ^ 2
open Classical in
noncomputable def System.guess : ℝ≥0∞ := if S.cards = [] then 0 else if S.Away then 1 / p ^ H.hidden S.toPrograms else 1
theorem System.away_of_squares (squares : ∀ i < 2 ^ 31, IsSquare (S.pt i)) (none : ∀ q ∈ madeIn (S.online false), ∀ g, q.2.2.two = .far g → ¬IsSquare (g : ZMod p)) : S.Away :=
  fun id l g m i hi c ne e => none id l g m <| let ⟨r, h⟩ := squares i hi; ⟨r / c, by field_simp; rw [← e, h]; ring⟩
end KL
