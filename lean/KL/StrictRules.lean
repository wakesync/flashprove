-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StrictRules.lean: the one-time rules that hold routers and groups of heads in bf16 to their words. -/
import KL.TurnRules
namespace KL.Bf16.Frame
open Spec Nemotron Whole
variable (Z : Frame) (i : ℕ)
/-- A layer of experts that is marked dense has a router of zeros. Layers without experts (hidden ≠ 0) get no such rule. -/
def routerRules : Rules := { zero := if Z.routers then ((List.range Z.layers).filter (Z.hidden · = 0)).map fun i => counted i "dense" [.num 0, .num 0] 0 * counted i "router" (each [Z.expert, Z.d]) 133 else [] }
/-- Row k - 1 stands for k key heads. -/
@[simps] def group : Var := ⟨(Z.sources + 7) / 8 * 8 - 1, 71⟩
/-- With k key heads, head h reads source s. -/
def reads (k h s : ℕ) : Prop := s = h % k ∧ h < Z.heads / k * k
instance {k h s} : Decidable (Z.reads k h s) := by unfold reads; infer_instance
def groupData : Data := if Z.groups then [(⟨.data, 0, "group/live"⟩, tops [Z.group], fun l => if l.getD 0 0 < min Z.heads Z.sources then 1 else 0),
  (⟨.data, 0, "group/reads"⟩, tops [Z.group, Z.head, Z.source], fun l => if Z.reads (l.getD 0 0 + 1) (l.getD 1 0) (l.getD 2 0) then 1 else 0)] else []
def counting : Ex := .leaf ⟨.data, 0, "group/live"⟩ (each [Z.group]) * .leaf ⟨.cell, 0, "group/hot"⟩ [.num 0, .on [Z.group]]
def due : Ex := .sum Z.group (Z.counting * .leaf ⟨.data, 0, "group/reads"⟩ (each [Z.group, Z.head, Z.source]))
/-- A head's source, or none: a word of bound frames, and else advice. -/
def heard : Ex := if Z.bound then counted i "heard" (each [Z.head, Z.source]) 0 else .leaf ⟨.cell, i, "group/heard"⟩ (.num 0 :: each [Z.head, Z.source])
def groupLayer : Rules :=
  { zero := Z.heard i * (1 - Z.due) :: if Z.bound then [] else [Z.heard i * (1 - counted i "sources" (each [Z.head, Z.source]) 0), (1 - Ex.sum Z.source (Z.heard i)) * counted i "o" (.on [Z.d] :: channel Z.head) 133]
    within := if Z.bound then [] else [(⟨.cell, i, "group/heard"⟩, each [Axis.limb 1, Z.head, Z.source], 0, 1)] }
/-- **One secret number k of key heads.** Head h reads source h mod k, or adds nothing. -/
def groupRules : Rules := if Z.groups then .all ({ zero := [.sum Z.group Z.counting - 1], within := [(⟨.cell, 0, "group/hot"⟩, each [Axis.limb 1, Z.group], 0, 1)] } :: (List.range Z.layers).map Z.groupLayer) else {}
variable {Z}
theorem strict_reads {keys D} (k : "group/hot" ∈ keys ∧ "group/heard" ∈ keys) (s : Z.groupData ⊆ D) : Z.routerRules.reads keys D ∧ Z.groupRules.reads keys D := by
  have up (n f) : (Ex.upTo n f).reads keys D = (List.range n).all fun k => (f k).reads keys D := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.reads]
  have add (a b : Ex) : (a * b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (a - b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (1 : Ex).reads keys D = true := ⟨rfl, rfl, rfl⟩
  have c (i key ixs u) : (counted i key ixs u).reads keys D := by simp [counted, up, add, Ex.reads, Spec.seen]
  refine ⟨by unfold routerRules; split <;> simp [Rules.reads, add, c], ?_⟩
  unfold groupRules; split; swap; · rfl
  rename_i g; rw [groupData, if_pos g] at s
  have a : seen keys D ⟨.data, 0, "group/live"⟩ (each [Z.group]) := decide_eq_true (.inr (.inr ⟨_, s (.head _), rfl, by simp [each, tops, Ix.top]⟩))
  have b : seen keys D ⟨.data, 0, "group/reads"⟩ (each [Z.group, Z.head, Z.source]) := decide_eq_true (.inr (.inr ⟨_, s (.tail _ (.head _)), rfl, by simp [each, tops, Ix.top]⟩))
  have h (i key ixs) (m : key ∈ keys) : seen keys D ⟨.cell, i, key⟩ ixs := by simp [Spec.seen, m]
  have e (i) : (Z.heard i).reads keys D := by unfold heard; split; exacts [c .., h _ _ _ k.2]
  simp only [Rules.reads, Rules.all, decide_eq_true_eq, List.all_eq_true, List.forall_mem_flatMap, List.flatMap_eq_nil_iff, List.forall_mem_cons, List.forall_mem_map]
  refine ⟨⟨by simp [add, counting, Ex.reads, a, h _ _ _ k.1], fun i _ => ?_⟩, ⟨trivial, fun _ _ => rfl⟩, by simp [h _ _ _ k.1], fun i _ => ?_⟩ <;> unfold groupLayer <;> split <;>
    simp [add, due, counting, Ex.reads, a, b, c, e, h _ _ _ k.1, h _ _ _ k.2]
end KL.Bf16.Frame
