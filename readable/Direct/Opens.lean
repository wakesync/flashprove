-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of a program with its index. -/
import Protocol.Key
namespace Readable
open KL
/-- Each draw has a toss, and the index's word, of n positions and so many rows, is opened at drawn positions. -/
def Opens (n rows : ℕ) : List Step → List Toss → List (ℕ × ℕ × Made) → Prop
  | [], _, _ => True
  | .draw :: _, [], _ => False
  | .draw :: l, t :: ts, made => Opens n rows l ts (t.made.toList ++ made)
  | .query _ f M s i r :: l, ts, made => (f = indexWord → i + 1 = n ∧ r + 1 = rows ∧ ∃ k, (M, k, .spots n (s + 1)) ∈ made) ∧ Opens n rows l ts made
  | _ :: l, ts, made => Opens n rows l ts made
def opened (n rows : ℕ) : Step → List Step := let i : Var := ⟨n - 1, 0⟩; let r : Var := ⟨rows - 1, 1⟩; fun
  | .query id 16777218 positions t .. => let s : Var := ⟨t, 2⟩
    [.define indexColumns [s, r] [⟨1, [i], [leaf positions [s, i], leaf indexWord [i, r]]⟩], .define id [s, r] [one (leaf indexColumns [s, r])]]
  | step => [step]
namespace Program
variable (P : Program)
/-- The index's positions and rows. -/
def indexShape : ℕ × ℕ := P.index.elim 0 fun q => (q.1, (indexSizes q.2).2)
def word (n length rows : ℕ) : Step := let i : Var := ⟨n - 1, 0⟩; let r : Var := ⟨rows - 1, 1⟩
  .define indexWord [i, r] [Public.encoding dom ⟨length - 1, 2⟩ i r, one (leaf indexErrors [i, r])]
def answers (length rows : ℕ) : Step := .define indexAns [⟨1, 0⟩, ⟨rows - 1, 1⟩] [Public.encoding indexZ ⟨length - 1, 2⟩ ⟨1, 0⟩ ⟨rows - 1, 1⟩]
/-- All steps, with queries of the index's word. -/
def whole : List Step := P.index.elim [] (fun q => let x := indexSizes q.2; q.2 ++ [word q.1 x.1 x.2, answers x.1 x.2]) ++ P.steps
def Opens : Prop := (∀ q ∈ P.index, ∀ x ∈ q.2, x matches .define ..) ∧ Readable.Opens P.indexShape.1 P.indexShape.2 P.steps P.tosses []
/-- Tosses make no matrices, and picks have no claims. -/
def Bare : Prop := (∀ t ∈ P.tosses, ∀ q ∈ t.made.toList, ¬q.2.2 matches .matrix ..) ∧ ∀ id a s c, .ghost id (.such a s c) ∈ P.steps → c = []
end Program
theorem opened_other {n rows id f M s i r} (h : f ≠ indexWord) : opened n rows (.query id f M s i r) = [.query id f M s i r] := by
  unfold opened; dsimp only; split; · rename_i e; cases e; exact absurd rfl h
  rfl
theorem Opens.none : ∀ {l ts made}, Opens 0 0 l ts made → l.flatMap (opened 0 0) = l
  | [], _, _, _ => rfl
  | .draw :: _, _ :: _, _, h | .send .. :: _, _, _, h | .commit .. :: _, _, _, h | .define .. :: _, _, _, h | .ghost .. :: _, _, _, h => congrArg (_ :: ·) (Opens.none (by simpa only [Opens] using h))
  | .query .. :: _, _, _, h => by simp only [Opens] at h; rw [List.flatMap_cons, opened_other fun e => nomatch (h.1 e).1]; exact congrArg (_ :: ·) h.2.none
theorem opens_defines {n rows l ts made} (h : Opens n rows l ts made) : ∀ {d : List Step}, (∀ x ∈ d, x matches .define ..) → Opens n rows (d ++ l) ts made ∧ d.flatMap (opened n rows) = d
  | [], _ => ⟨h, rfl⟩
  | x :: d, k => by
    have := opens_defines h fun x m => k x (.tail _ m)
    replace k := k _ (.head _); cases x <;> cases k
    exact ⟨by simpa only [Opens, List.cons_append] using this.1, congrArg (_ :: ·) this.2⟩
theorem Program.Opens.lines {P : Program} (h : P.Opens) : P.lines = P.whole.flatMap (opened P.indexShape.1 P.indexShape.2) ∧ Readable.Opens P.indexShape.1 P.indexShape.2 P.whole P.tosses [] := by
  unfold Opens Program.lines whole indexShape at *
  rcases e : P.index with _ | ⟨n, d⟩ <;> rw [e] at h
  · exact ⟨h.2.none.symm, h.2⟩
  have := opens_defines (d := d ++ [word n (indexSizes d).1 (indexSizes d).2, answers (indexSizes d).1 (indexSizes d).2]) h.2
    (List.forall_mem_append.2 ⟨h.1 _ rfl, by simp [word, answers]⟩)
  exact ⟨by erw [List.flatMap_append, this.2, List.append_assoc]; rfl, this.1⟩

end Readable
