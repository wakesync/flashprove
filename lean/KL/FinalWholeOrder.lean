-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalWholeOrder.lean: the revealed bits of a spec with one judge, and their two parts. -/
import KL.FinalWholeValid
namespace KL.Eval
open Dsl
variable {spec : Spec} {l : List (String × Bool)}
theorem lookup_some {x} (m : x ∈ l.map (·.1)) : ∃ b, l.lookup x = some b := Option.isSome_iff_exists.1 (by simpa [List.lookup_isSome_iff] using m)
/-- An outer flag reads no hidden bit. -/
theorem withOuterFlag_congr (fine : ∀ rule ∈ spec.outerFlag, ∀ x ∈ rule.reads, (spec.inner.blocks.flatMap (·.shown) ++ spec.outerBits).count x = 1) (names : l.map (·.1) = spec.inner.blocks.flatMap (·.shown) ++ spec.outerBits) (f g) : withOuterFlag spec f l = withOuterFlag spec g l :=
  congrArg _ (List.map_congr_left fun rule k => congrArg _ (Rule.holds_congr fun x i => by
    obtain ⟨b, e⟩ := lookup_some (names ▸ List.count_pos_iff.1 ((fine rule (Option.mem_toList.1 k) x i).ge.trans_lt' one_pos)); rw [e]; rfl))
theorem filterMap_lookup : ∀ {r : List String} {p : String → Bool}, r.Nodup → l.map (·.1) = r.filter p → ∀ {all : List (String × Bool)}, (∀ x ∈ r, all.lookup x = l.lookup x) → r.filterMap (fun x => (all.lookup x).map (x, ·)) = l := by
  intro r p; induction r generalizing l with
  | nil => exact fun _ e _ _ => (List.map_eq_nil_iff.1 e).symm
  | cons x r ih =>
    intro all' e all same; obtain ⟨new, apart⟩ := List.nodup_cons.1 all'; clear all'; rw [List.filterMap_cons, same x (.head _)]; rw [List.filter_cons] at e; split at e
    · obtain ⟨⟨y, b⟩, t, rfl, rfl, e'⟩ := List.map_eq_cons_iff.1 e; simp only [List.lookup_cons, beq_self_eq_true, Option.map_some]
      exact congrArg _ (ih apart e' fun z m => (same z (.tail _ m)).trans (by rw [List.lookup_cons, beq_false_of_ne (a := z) (b := y) fun k => new (by subst k; exact m)]))
    have : l.lookup x = none := List.lookup_eq_none_iff.2 fun y m => bne_iff_ne.2 fun k => new (List.mem_filter.1 (show x ∈ r.filter p by rw [← e, k]; exact List.mem_map_of_mem m)).1
    rw [this]; exact ih apart e fun y m => same y (.tail _ m)
theorem names_sublist {all : List (String × Bool)} : ∀ r : List String, ((r.filterMap fun x => (all.lookup x).map (x, ·)).map (·.1)).Sublist r
  | [] => .slnil
  | x :: r => by rw [List.filterMap_cons]; cases all.lookup x; exacts [(names_sublist r).cons _, (names_sublist r).cons_cons _]
/-- **The list in order gives back its parts.** -/
theorem inOrder_parts {B x b f} (one : spec.blocks = [B]) (judge : B.judges = [x]) (apart : B.reveal.Nodup) (told : x.1 ∈ B.reveal) (names : l.map (·.1) = B.inner.shown) :
    let bits := inOrder spec (withOuterFlag spec f (l ++ [(x.1, b)]))
    bits.filter (fun y => y.1 ≠ x.1 ∧ ¬(spec.outerFlag.isSome ∧ y.1 = "flag")) = l ∧ bits.lookup x.1 = some b := by
  have flag : spec.outerFlag = B.outerFlag := by simp [Spec.outerFlag, one]
  have out : x.1 ∉ l.map (·.1) := fun m => (of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 (names ▸ m)).1).2).1 (by simp [Constraints.judgeNames, judge])
  have none : l.lookup x.1 = none := List.lookup_eq_none_iff.2 fun y m => bne_iff_ne.2 fun k => out (k ▸ List.mem_map_of_mem m)
  intro bits; simp only [bits, inOrder, one, List.flatMap_cons, List.flatMap_nil, List.append_nil]; refine ⟨?_, ?_⟩
  · refine .trans ?_ (filterMap_lookup (apart.filter _) names (all := withOuterFlag spec f (l ++ [(x.1, b)])) fun y m => ?_)
    · rw [List.filter_filterMap, List.filterMap_filter]; refine List.filterMap_congr fun y _ => ?_; cases List.lookup y _ <;> simp [Constraints.judgeNames, judge, flag, Option.filter_some]
    have k := (List.mem_filter.1 m).2; simp only [Constraints.judgeNames, judge, List.map_cons, List.map_nil, List.mem_singleton, decide_eq_true_eq, ← flag] at k
    simp only [withOuterFlag, List.lookup_append, List.lookup_cons, beq_false_of_ne k.1, List.lookup_nil, Option.or_none]
    cases e : spec.outerFlag; · simp
    simp [List.lookup_cons, beq_false_of_ne fun z => k.2 ⟨by simp [e], z⟩]
  refine lookup_once (List.mem_filterMap.2 ⟨_, told, by simp [withOuterFlag, List.lookup_append, none]⟩) (((names_sublist _).count_le _).trans (List.nodup_iff_count_le_one.1 apart _))
/-- A revealed item that is no decoding rule has one bit. -/
theorem reads_once {B x y} (one : spec.blocks = [B]) (judge : B.judges = [x]) (apart : B.reveal.Nodup) (items : ("flag" :: B.items.map (·.1)).Nodup) (told : y ∈ B.reveal) {v} (item : B.items.lookup y = some v) (bit : ¬v.isNode "Scored") :
    (spec.inner.blocks.flatMap (·.shown) ++ spec.outerBits).count y = 1 := by
  obtain ⟨new, items⟩ := List.nodup_cons.1 items; have m := mem_of_lookup item
  simp only [Spec.inner, Spec.outerBits, Spec.judges, one, judge, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, List.count_singleton]
  by_cases e : x.1 = y
  · rw [List.count_eq_zero.2 fun k => (of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 k).1).2).1 (by simp [Constraints.judgeNames, judge, e])]; simp [e]
  rw [List.count_eq_one_of_mem (l := B.inner.shown) ((apart.filter _).filter _) (List.mem_filter.2 ⟨List.mem_filter.2 ⟨told, by simp [Constraints.judgeNames, judge, Ne.symm e, show y ≠ "flag" from fun k => new (k ▸ List.mem_map_of_mem (f := (·.1)) m)]⟩, ?_⟩)]; · simp [e]
  cases k : B.inner.items.lookup y; · rfl
  have := List.inj_on_of_nodup_map items (List.mem_filter.1 (mem_of_lookup k)).1 m rfl; cases this; simpa using bit
end KL.Eval
