-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Specs

/-! The served part of a spec has no judge, and its relation is that of the resolved text. -/

namespace Proofs.Tie
open Statements KL KL.Dsl

/-- A block without judges. -/
def Plain (B : Constraints) : Prop := ∀ y ∈ B.items, Judge.read y.2 = none

theorem plain_inner (B : Constraints) : Plain B.inner := fun _ m => by simpa using (List.mem_filter.1 m).2
theorem Plain.judges {B} (k : Plain B) : B.judges = [] := List.filterMap_eq_nil_iff.2 fun y m => by simp [k y m]
theorem Plain.flag {B} (k : Plain B) : B.outerFlag = none := by
  rw [Constraints.outerFlag, Constraints.judgeNames, k.judges]; cases B.flag <;> simp
theorem Plain.inner {B} (k : Plain B) : B.inner = B := by
  have a : B.items.filter (Judge.read ·.2 = none) = B.items := List.filter_eq_self.2 fun y m => by simp [k y m]
  simp [Constraints.inner, Constraints.judgeNames, k.flag, k.judges, a]

/-- Named bits that stand in the order of distinct names are found again in this order. -/
theorem ordered : ∀ {names : List String} {l : List (String × Bool)}, (l.map (·.1)).Sublist names → names.Nodup → names.filterMap (fun x => (l.lookup x).map (x, ·)) = l
  | [], l, k, _ => by simpa using (List.map_eq_nil_iff.1 (List.sublist_nil.1 k)).symm
  | a :: names, l, k, apart => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.1 apart
    obtain k | ⟨r, e, k⟩ := List.sublist_cons_iff.1 k
    · have : l.lookup a = none := List.lookup_eq_none_iff.2 fun p m => by simpa using fun e : a = p.1 => fresh (k.subset (e ▸ List.mem_map_of_mem m))
      rw [List.filterMap_cons, this]; exact ordered k rest
    · obtain ⟨⟨_, b⟩, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e
      rw [List.filterMap_cons, List.lookup_cons_self]
      refine congrArg _ ((List.filterMap_congr fun x m => ?_).trans (ordered k rest))
      rw [List.lookup_cons, beq_false_of_ne (by rintro rfl; exact fresh m)]

theorem revealed_names {R r} : ∀ {sets : List Eval.ConstraintSet} {texts : List Constraints}, List.Forall₂ (·.Instantiates ·) sets texts →
    ((sets.flatMap (·.revealed R r)).map (·.1)).Sublist (texts.flatMap (·.reveal))
  | _, _, .nil => .slnil
  | B :: _, _ :: _, .cons h more => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
    refine .append ?_ (revealed_names more)
    rw [Eval.ConstraintSet.revealed, List.map_map, h.2.2.2.1]
    exact (List.map_id' _).symm ▸ List.filter_sublist

variable {t : Dsl.Spec} (k : ∀ B ∈ t.blocks, Plain B)
include k
theorem inner_eq : t.inner = t := by
  rw [Spec.inner, List.map_congr_left (g := id) fun B m => (k B m).inner, List.map_id]
theorem judges_eq : t.judges = [] := List.flatMap_eq_nil_iff.2 fun B m => (k B m).judges
theorem flag_eq : t.outerFlag = none := List.findSome?_eq_none_iff.2 fun B m => (k B m).flag
omit k

variable (s : Statements.Spec)
theorem inner_plain : ∀ B ∈ s.inner.blocks, Plain B := List.forall_mem_map.2 fun B _ => plain_inner B
theorem text_plain : ∀ B ∈ s.resolvedText.blocks, Plain B := List.forall_mem_map.2 (inner_plain s)
theorem served_text : s.served.resolvedText = s.resolvedText := congrArg (Eval.resolve · s.contents) (inner_eq (inner_plain s))
theorem served_model {M} : Statements.specRelation.IsModel s.served M ↔ Eval.IsMember s.resolvedText M := by rw [← served_text]
theorem served_constraints {B X} : Statements.specRelation.AreConstraints s.served ⟨B, X⟩ ↔ List.Forall₂ (Eval.ConstraintSet.IsMember s.resolvedText) [B] s.resolvedText.blocks ∧ X = [] := by
  rw [← served_text]
  refine and_congr ⟨fun ⟨_, e, k⟩ => e ▸ .cons k .nil, fun k => ?_⟩ ?_
  · generalize s.served.resolvedText.blocks = l at k ⊢
    obtain _ | ⟨k, _ | _⟩ := k; exact ⟨_, rfl, k⟩
  change List.Forall₂ _ s.inner.judges X ↔ _
  rw [judges_eq (inner_plain s), List.forall₂_nil_left_iff]
theorem served_valid {M B X r} (members : List.Forall₂ (·.Instantiates ·) [B] s.resolvedText.blocks) (apart : (s.resolvedText.blocks.flatMap (·.reveal)).Nodup) :
    Statements.specRelation.IsValid s.served M ⟨B, X⟩ r ↔ Eval.IsValid s.resolvedText M B r.1 r.2 := by
  change Eval.IsValidWithJudgeModels s.resolvedText _ M B X r.1 r.2 ↔ _
  have k := text_plain s
  simp only [Eval.IsValidWithJudgeModels, Eval.withOuterFlag, Eval.JudgeModels.bits, inner_eq k, judges_eq k, flag_eq k, List.zipWith_nil_left, List.append_nil, Option.toList_none, List.map_nil]
  have same {l} (a : Eval.IsValid s.resolvedText M B r.1 l) : Eval.inOrder s.resolvedText l = l := ordered (by simpa only [List.flatMap_singleton, ← a.2.2.1] using revealed_names (R := Eval.eval s.resolvedText M) (r := r.1) members) apart
  exact ⟨fun ⟨_, a, b⟩ => (b.trans (same a)) ▸ a, fun a => ⟨_, a, (same a).symm⟩⟩

end Proofs.Tie
