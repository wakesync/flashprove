-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslWritten.lean: the text of a spec is its blocks' texts, and their digests name it. -/
import KL.DslDigest
import KL.DslTranslate
namespace KL.Dsl

theorem print_append (a b : Source) : print (a ++ b) = print a ++ print b := by
  simp only [print, Source.characters, spell, List.flatMap_append, String.ofList_append]
theorem printedAs_eq {α : Type} [DecidableEq α] {read : String → Except String α} {value tree text} (h : printedAs read value tree = .ok text) : text = print tree := by
  unfold printedAs at h; dsimp only at h; split at h <;> cases h; rfl
def Spec.proveText (spec : Spec) : String := print (spec.proves.toList.map fun k => .prove "M" s!"V{k + 1}")

/-- **The canonical text is the model block, the line prove and the blocks of constraints**, one behind the other. -/
theorem Spec.text_eq {spec : Spec} {whole model : String} {blocks : List String} (a : spec.text = .ok whole) (b : spec.modelAlone.text = .ok model)
    (c : List.Forall₂ (·.text = .ok ·) spec.blocks blocks) : whole = model ++ spec.proveText ++ blocks.foldr (· ++ ·) "" := by
  rw [printedAs_eq a, printedAs_eq b, toSource, toSource, print_append, print_append]
  simp only [modelAlone, Option.toList_none, List.map_nil, List.append_nil, proveText]; congr 1
  generalize spec.blocks = l at c; induction c with
  | nil => rfl
  | cons x _ ih => rw [List.map_cons, ← List.singleton_append, print_append, ih, List.foldr_cons, printedAs_eq x]

/-- **The blocks' digests and the variant name one spec**, unless two canonical texts are a collision. -/
theorem digests_name {a b : Spec} {x} {l : List (List UInt8)} (first : a.modelDigest = .ok x ∧ List.Forall₂ (·.digest = .ok ·) a.blocks l) (second : b.modelDigest = .ok x ∧ List.Forall₂ (·.digest = .ok ·) b.blocks l)
    (variant : a.proves = b.proves) : a = b ∨ ∃ s t, Collide s t ∧ ((a.modelAlone.text = .ok s ∧ b.modelAlone.text = .ok t) ∨ ∃ g ∈ a.blocks, ∃ g' ∈ b.blocks, g.text = .ok s ∧ g'.text = .ok t) := by
  obtain k | ⟨s, t, p, q, c⟩ := Spec.modelDigest_names first.1 second.1; swap; · exact .inr ⟨s, t, c, .inl ⟨p, q⟩⟩
  have blocks {u v : List Constraints} (y : List.Forall₂ (·.digest = .ok ·) u l) (z : List.Forall₂ (·.digest = .ok ·) v l) : u = v ∨ ∃ s t, Collide s t ∧ ∃ g ∈ u, ∃ g' ∈ v, g.text = .ok s ∧ g'.text = .ok t := by
    clear first second; induction y generalizing v with
    | nil => cases z; exact .inl rfl
    | cons p _ ih =>
      obtain _ | ⟨q, z⟩ := z
      obtain rfl | ⟨s, t, p, q, c⟩ := Constraints.digest_names p q; swap; · exact .inr ⟨s, t, c, _, .head _, _, .head _, p, q⟩
      exact (ih z).imp (congrArg _) fun ⟨s, t, c, g, m, g', m', e⟩ => ⟨s, t, c, g, .tail _ m, g', .tail _ m', e⟩
  refine (blocks first.2 second.2).imp (fun e => ?_) fun ⟨s, t, c, e⟩ => ⟨s, t, c, .inr e⟩
  cases a; cases b; simp_all [Spec.modelAlone]

/-- **A listed score is bounded by levels that the block writes.** A level that bounds nothing is listed only by the word any, or without Scored. -/
theorem Decoding.mem_scores {d : Decoding} {score : Nat} : score ∈ d.scores ↔ score < 42 ∧ levelAt sumGrid (score % 7) ∈ d.levels "sum_levels" ∧
    levelAt outlierGrid (score / 7 % 3) ∈ d.levels "outlier_levels" ∧ (21 ≤ score → d.score.isSome) := by
  simp only [scores, lists, List.mem_filter, List.mem_range, decide_eq_true_eq, and_self_left]
theorem Decoding.bounded {d : Decoding} {score : Nat} (listed : score ∈ d.scores) :
    (.word "any" ∉ d.levels "sum_levels" → score % 7 < sumGrid.length) ∧ (.word "any" ∉ d.levels "outlier_levels" → score / 7 % 3 < outlierGrid.length) := by
  have k {grid : List Nat} {i} {l : List Value} (m : levelAt grid i ∈ l) (no : .word "any" ∉ l) : i < grid.length :=
    Nat.lt_of_not_le fun h => no (by rwa [levelAt, List.getElem?_eq_none h] at m)
  exact ⟨k (mem_scores.1 listed).2.1, k (mem_scores.1 listed).2.2.1⟩

end KL.Dsl
