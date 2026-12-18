-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PinRules.lean: the one-time rules that hold a frame in bf16 to the public values of its text. -/
import KL.StrictRules
import KL.WidthRules
namespace KL.Bf16.Frame
open Spec Nemotron
open Whole (counted)
variable (Z : Frame)
/-- Pins stand beside some part of strict. -/
def pinned : List ℕ := if Z.strict = (false, false, false) then [] else Z.pins
/-- The least width, epsilon in units of 2 ^ -64, and the used tokens; 0 leaves them free. -/
def least : ℕ := Z.pinned.getD 0 0
def epsilon : ℕ := Z.pinned.getD 1 0
def used : ℕ := Z.pinned.getD 2 0
/-- The numbers of key heads that are allowed, or none for all. -/
def keyHeads : List ℕ := (Z.pinned.drop 4).take (Z.pinned.getD 3 0)
/-- By layer: dense (2 is free), rows as bits, least and most picks. -/
def pinAt (i k : ℕ) : ℕ := Z.pinned.getD (4 + Z.pinned.getD 3 0 + 4 * i + k) (if k = 0 then 2 else 0)
def masks : List ℕ := (((List.range Z.layers).map (Z.pinAt · 1)).filter (· ≠ 0)).eraseDups
def pinData (lines : ℕ) : Data := (if Z.used = 0 ∨ lines ≤ Z.used then [] else [(⟨.data, 0, "pin/unused"⟩, [lines - 1], fun l => if Z.used ≤ l.headD 0 then 1 else 0)]) ++
  ((if Z.keyHeads = [] then [] else [(⟨.data, 0, "pin/groups"⟩, tops [Z.group], fun l => if l.headD 0 + 1 ∈ Z.keyHeads ∧ l.headD 0 < min Z.heads Z.sources then 1 else 0)]) ++
  Z.masks.map fun m => (⟨.data, m, "pin/rows"⟩, tops [Z.menu], fun l => if m.testBit (l.headD 0) ∧ l.headD 0 < Z.rows.length then 1 else 0))
def unusedRule (word : Var) (lines : ℕ) : Ex := let u := counted 0 "head/unused" (each [word]) 0; if lines ≤ Z.used then u else u - .leaf ⟨.data, 0, "pin/unused"⟩ (each [word])
def groupsRule : Ex := .sum Z.group (.leaf ⟨.data, 0, "pin/groups"⟩ (each [Z.group]) * .leaf ⟨.cell, 0, "group/hot"⟩ [.num 0, .on [Z.group]]) - 1
def layerPins (i : ℕ) : List Ex := (if Z.pinAt i 0 < 2 ∧ Z.hidden i = 0 then [counted i "dense" [.num 0, .num 0] 0 - .num (Z.pinAt i 0)] else []) ++
  if Z.pinAt i 1 = 0 then [] else [Z.picked i ⟨.data, Z.pinAt i 1, "pin/rows"⟩ [Z.menu] - 1]
/-- **The rules.** They need no advice of their own. -/
def pinRules (word : Var) (lines : ℕ) : Rules := { zero := ((if Z.least = 0 then [] else [.leaf ⟨.cell, 0, "width/live"⟩ [.num 0, .num (Z.least - 1)] - 1]) ++
  (if Z.epsilon = 0 then [] else [.sum piece (counted 0 Z.firstNorm [.num 1, .on [piece]] 64) - .num Z.epsilon])) ++
  ((if Z.used = 0 then [] else [Z.unusedRule word lines]) ++ (if Z.keyHeads = [] then [] else [Z.groupsRule])) ++ (List.range Z.layers).flatMap Z.layerPins }
/-- Those on picks among several experts. -/
def kindPins (chosen i : ℕ) : List Ex := (if 1 < Z.pinAt i 2 then [counted i "live" [.num (Z.pinAt i 2 - 1)] 0 - 1] else []) ++ if 0 < Z.pinAt i 3 ∧ Z.pinAt i 3 < chosen then [counted i "live" [.num (Z.pinAt i 3)] 0] else []
def kindRules (chosen : ℕ) : Rules := { zero := (List.range Z.layers).flatMap (Z.kindPins chosen) }
variable {Z}
theorem unpinned (h : Z.pinned = []) (word lines chosen) : Z.pinData lines = [] ∧ Z.pinRules word lines = {} ∧ Z.kindRules chosen = {} := by
  simp [pinData, pinRules, kindRules, kindPins, layerPins, masks, least, epsilon, used, keyHeads, pinAt, h]
theorem pin_kind {lines} : ∀ q ∈ Z.pinData lines, q.1.kind = .data ∧ q.1.key ∈ ["pin/unused", "pin/groups", "pin/rows"] := by
  unfold pinData; split_ifs <;> simp
theorem mask_mem {lines i} (hi : i < Z.layers) (n : Z.pinAt i 1 ≠ 0) : (⟨.data, Z.pinAt i 1, "pin/rows"⟩, tops [Z.menu], fun l => if (Z.pinAt i 1).testBit (l.headD 0) ∧ l.headD 0 < Z.rows.length then 1 else 0) ∈ Z.pinData lines :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_eraseDups.2 (List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_range.2 hi), by simpa⟩))))
theorem pin_reads {keys D} {word : Var} {lines} (t : word.top = lines - 1) (k : "width/live" ∈ keys ∧ "group/hot" ∈ keys ∧ "turn/hot" ∈ keys) (s : Z.pinData lines ⊆ D) : (Z.pinRules word lines).reads keys D := by
  have up (n f) : (Ex.upTo n f).reads keys D = (List.range n).all fun k => (f k).reads keys D := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.reads]
  have add (a b : Ex) : (a * b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (a - b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (1 : Ex).reads keys D := ⟨rfl, rfl, rfl⟩
  have c (i key ixs u) : (counted i key ixs u).reads keys D := by simp [counted, up, add, Ex.reads, Spec.seen]
  have h (i key ixs) (m : key ∈ keys) : seen keys D ⟨.cell, i, key⟩ ixs := by simp [Spec.seen, m]
  have d {n v f} (m : (n, tops [v], f) ∈ Z.pinData lines) : seen keys D n (each [v]) := decide_eq_true (.inr (.inr ⟨_, s m, rfl, by simp [each, tops, Ix.top]⟩))
  simp only [Rules.reads, pinRules, layerPins, decide_eq_true_eq, List.all_eq_true, List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun i m => ⟨?_, ?_⟩⟩, trivial, nofun⟩ <;> split <;> simp [add, Ex.reads, c, h _ _ _ k.1]
  · unfold unusedRule; dsimp only; split; · exact c ..
    rw [(add ..).2.1, c, Bool.true_and]; exact d (List.mem_append_left _ (by rw [if_neg (by omega), ← t]; exact .head _))
  · rw [groupsRule, (add ..).2.1]; simp only [Ex.reads, add, h _ _ _ k.2.1, Bool.and_true]
    exact d (List.mem_append_right _ (List.mem_append_left _ (by rw [if_neg ‹_›]; exact .head _)))
  · simp only [picked, hot, Ex.reads, add, h _ _ _ k.2.2, Bool.and_true]; exact d (mask_mem (List.mem_range.1 m) ‹_›)
theorem kind_reads {keys D chosen} : (Z.kindRules chosen).reads keys D := by
  have up (n f) : (Ex.upTo n f).reads keys D = (List.range n).all fun k => (f k).reads keys D := by unfold Ex.upTo Ex.total; induction List.range n <;> simp_all [Ex.reads]
  have add (a b : Ex) : (a * b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (a - b).reads keys D = (a.reads keys D && b.reads keys D) ∧ (1 : Ex).reads keys D := ⟨rfl, rfl, rfl⟩
  have c (i key ixs u) : (counted i key ixs u).reads keys D := by simp [counted, up, add, Ex.reads, Spec.seen]
  simp only [Rules.reads, kindRules, kindPins, decide_eq_true_eq, List.all_eq_true, List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨fun i _ => ⟨?_, ?_⟩, trivial, nofun⟩ <;> split <;> simp [add, Ex.reads, c]
end KL.Bf16.Frame
