-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Deferred terms are sorted size by size, and long loops go in runs. -/
import Run.Large
namespace Readable.Kernel
open List
variable {β : Type} (key : β → ℕ)
theorem insert_split {r : β → β → Prop} [DecidableRel r] (a) (A B : List β) :
    ((∀ x ∈ B, r a x) → orderedInsert r a (A ++ B) = orderedInsert r a A ++ B) ∧ ((∀ x ∈ A, ¬r a x) → orderedInsert r a (A ++ B) = A ++ orderedInsert r a B) := by
  induction A <;> cases B <;> grind [orderedInsert]
theorem sort_split (n : ℕ) (l : List β) :
    l.sortBy (key · ≥ key ·) = (l.filter (n < key ·)).sortBy (key · ≥ key ·) ++ (l.filter (key · ≤ n)).sortBy (key · ≥ key ·) := by
  unfold sortBy; induction l with | nil => rfl | cons a l ih =>
    rw [insertionSort_cons, ih]; by_cases h : n < key a
    · rw [filter_cons_of_pos (by simpa), filter_cons_of_neg (by simpa)]; exact (insert_split ..).1 (by simp; omega)
    · rw [filter_cons_of_neg (by simpa using h), filter_cons_of_pos (by simpa using h)]; exact (insert_split ..).2 (by simp; omega)
def inBuckets : ℕ → ℕ → List β → List β
  | 0, _, l => l.sortBy (key · ≥ key ·)
  | k + 1, n, l => inBuckets k (2 * n) (l.filter (n < key ·)) ++ (l.filter (key · ≤ n)).sortBy (key · ≥ key ·)
theorem inBuckets_eq (k n l) : inBuckets key k n l = l.sortBy (key · ≥ key ·) := by
  induction k generalizing n l with | zero => rfl | succ k ih => rw [inBuckets, ih, ← sort_split]
theorem sort_again (k n l) : (inBuckets key k n l).sortBy (key · ≥ key ·) = l.sortBy (key · ≥ key ·) ∧ ∀ p, (inBuckets key k n l).all p = l.all p := by
  have : Std.Total fun a b => decide (key a ≥ key b) = true := ⟨by grind⟩; have : IsTrans _ fun a b => decide (key a ≥ key b) = true := ⟨by grind⟩
  rw [inBuckets_eq]; exact ⟨(pairwise_insertionSort _ l).insertionSort_eq, fun _ => (perm_insertionSort _ l).all_eq⟩
def closeSorted (first : ℕ) : D (List (QueryTerm × List Coin)) := do
  let s ← modifyGet fun s => (s, { s with deferred := #[] }); closeTerms s.queries (inBuckets (·.room) 20 1 s.deferred.toList) first
def Sorted : Prop := @closeQueries = closeSorted
theorem sorted : Sorted := by funext; simp only [closeQueries, closeSorted, closeTerms, sort_again]
variable {m : Type → Type} [Monad m]
def forRun (l : List β) (f : β → m PUnit) : m PUnit := l.forM f
def inRuns (l : List β) (f : β → m PUnit) : m PUnit := (range (l.length / 160 + 1)).forM fun i => forRun ((l.drop (160 * i)).take 160) f
theorem inRuns_eq [LawfulMonad m] : @List.forM m _ β = inRuns := by
  funext l f; have : l.length < 160 * (l.length / 160 + 1) := by omega
  unfold inRuns forRun; generalize l.length / 160 + 1 = k at *
  induction k generalizing l with | zero => omega | succ k ih =>
    cases k; · simp [take_of_length_le this.le]
    have := ih (l.drop 160) (by simp; omega)
    rw [range_succ_eq_map]; simp only [forM_eq_forM, forM_cons, forM_map, drop_drop, Nat.mul_succ, Nat.add_comm _ 160] at this ⊢; simp [← this, ← forM_append]
def OnWords : Prop := @List.forM F _ Words = inRuns
def OnTensors : Prop := @List.forM F _ Tensor = inRuns
def OnTrees : Prop := @List.forM F _ (Products × Products × (Products → F Unit)) = inRuns
theorem onWords : OnWords := inRuns_eq
theorem onTensors : OnTensors := inRuns_eq
theorem onTrees : OnTrees := inRuns_eq
end Readable.Kernel
