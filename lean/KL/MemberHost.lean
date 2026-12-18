-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberHost.lean: a member's tensors lie in the host's format, and are 0 where nothing is live. -/
import KL.MemberJoin
import KL.MenuUses
import KL.ReachFurther
import KL.MenuSame
namespace KL.Menu
open Finset Spec Allow.ClassFormat
attribute [local instance] Depth.reach
variable [Depth]
def Owner.stock : Owner → ℕ × (ℕ → Uses) × (ℕ → Words) | .super => (256, superUses, superWords) | .wide => (0, wideUses, wideWords) | _ => (0, intsUses, intsWords)
/-- **What the member's family owes of its keys**: an entry that isn't 0 is in a mask of the model, a switch, a word or a matrix. -/
def Thin (F : Family) (who : Owner) (w : Tensors) : Prop := ∀ n k l, owner n k = who → w n k l ≠ 0 →
  (n = 0 ∧ ∃ m ∈ F.masks 0, ∃ j, l = [j] ∧ (k = m.key ∧ j ≤ m.coarse.top ∨ k = m.key ++ "*" ∧ j ≤ m.axis.top)) ∨
  (n ≤ layers ∧ l = [0] ∧ (k ∈ (if n = 0 then ["family"] else F.whole :: F.parts.flatMap (·.2)).map F.key ∨ Depth.far ∧ who = .ints ∧ n ≠ 0 ∧ k ∈ ["mask/ints/near", "mask/ints/far"])) ∨
  (n ≤ layers ∧ ∃ x ∈ who.stock.2.2 n, ∃ t, (k, t) ∈ x.2 ∧ w n ("mask/" ++ x.1) [0] ≠ 0 ∧ List.Forall₂ (· < ·) l t) ∨
  ∃ i < layers, n = who.stock.1 + (i + 1) ∧ ∃ x ∈ who.stock.2.1 (i + 1), ∃ a, (k, a) ∈ x.2 ∧ w (i + 1) ("mask/" ++ x.1) [0] ≠ 0 ∧ List.Forall₂ (Extent.Open w) a l
variable {D : Llama.Dial} {who : Owner} {w own : Tensors} {O : Outer} (s : fulfilled D) (y : Depth.parted) (p : who.Present) (owed : Owed O (familyOf D who) who own)
  (thin : ∀ w, Has w .all O.tensors → Has w who own → Thin (familyOf D who) who w)
include p in
theorem stock_mem : who.stock ∈ stock := by cases who <;> simp_all [Owner.Present, Owner.stock, stock]
omit [Depth] in
theorem lone_ne {x l} (h : lone' x l ≠ 0) : l = [0] := by unfold lone' at h; split at h; exacts [rfl, absurd rfl h]
omit [Depth] in
theorem leading_ne {n l} (h : leading n l ≠ 0) : ∃ j < n, l = [j] := by unfold leading at h; split at h; exacts [⟨_, by simpa using h, rfl⟩, absurd rfl h]
theorem Outer.sparse {Λ} (f : O.Fits Λ) (lb : O.bytes ≤ 3) {n k l} : O.tensors n k l ≠ 0 → ∃ t, (n, k, t) ∈ ungated D ∧ List.Forall₂ (· ≤ ·) l t := by
  have c {P : Prop} {q} [Decidable q] {x y : List ℕ → ℤ} (a : q → x l ≠ 0 → P) (b : ¬q → y l ≠ 0 → P) : (if q then x else y) l ≠ 0 → P := by split; exacts [a ‹_›, b ‹_›]
  have wd := f.width
  refine c (fun z => c (fun ⟨e, _, u⟩ h => ⟨[0], ?_, by simp [lone_ne h]⟩) fun _ h => absurd rfl h) fun z => ?_
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨n, List.mem_range.2 (by omega), List.mem_map_of_mem (List.mem_append_left _ (by rw [switches, if_neg z, e]; exact .head _))⟩)))
  obtain rfl := not_not.1 z
  have mask {t n} (m : (0, k, [t]) ∈ [(0, "mask/d0", [15]), (0, "mask/d0*", [8191]), (0, "mask/head_byte", [2]), (0, "mask/head_byte*", [2])]) (le : n ≤ t + 1) (h : leading n l ≠ 0) : ∃ t, (0, k, t) ∈ ungated D ∧ List.Forall₂ (· ≤ ·) l t := by
    obtain ⟨j, a, rfl⟩ := leading_ne h; exact ⟨[t], List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (show _ ∈ _ ++ _ from List.mem_append_left _ m))), .cons (by omega) .nil⟩
  have out {t} (m : (k, t) ∈ outerWords) (h : List.Forall₂ (· < ·) l t) : ∃ t, (0, k, t) ∈ ungated D ∧ List.Forall₂ (· ≤ ·) l t := ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m)), below h⟩
  refine c (fun e => mask (t := 8191) (by simp [e]) wd.2.1) fun _ => c (fun e => mask (t := 15) (by simp [e]) (by omega)) fun _ => c (fun e => mask (t := 2) (by rcases e with e | e <;> simp [e]) lb) fun _ => ?_
  iterate 5 refine c (fun e h => out (t := [1]) (by simp [e, outerWords, numbers]) (by simp [lone_ne h])) fun _ => ?_
  refine c (fun e h => out (t := [tokens, 8192]) (by simp [e, outerWords]) ?_) fun _ => c (fun e h => out (t := [tokens, 3 * 8192]) (by simp [e, outerWords]) ?_) fun _ => c (fun e h => out (t := [tokens]) (by simp [e, outerWords]) ?_) fun _ h => absurd rfl h
  all_goals split at h <;> [split at h; exact absurd rfl h] <;> [simp only [List.forall₂_cons, List.Forall₂.nil, and_true]; exact absurd rfl h]; omega
include s y p owed thin
theorem Owed.sparse : Sparse D (join O who own) := fun n k l z => by
  obtain ⟨a, b, o⟩ := has_join (O := O) (own := own) p.ne; have A := owed.common (near_suited s).1 y p
  by_cases e : owner n k = .all; · exact .inl (Outer.sparse (owed.fits _ a) (owed.bytes ▸ A.bytes.1) (a n k e ▸ z))
  by_cases e' : owner n k = who; swap; · exact absurd (congrFun (o _ e e' n k rfl) l) z
  obtain ⟨rfl, m, u, j, rfl, v⟩ | ⟨le, rfl, v⟩ | ⟨le, x, u, t, v, g⟩ | ⟨i, hi, rfl, x, u, t, v, g⟩ := thin _ a b n k l e' z
  · have g {x} (h) : x ∈ ungated D := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨m, .tail _ (.tail _ (List.mem_flatMap.2 ⟨_, A.mem, u⟩)), h⟩)))
    obtain ⟨rfl, v⟩ | ⟨rfl, v⟩ := v; exacts [.inl ⟨_, g (.head _), .cons v .nil⟩, .inl ⟨_, g (.tail _ (.head _)), .cons v .nil⟩]
  · refine .inl ⟨[0], List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨n, List.mem_range.2 (by omega), List.mem_map_of_mem (List.mem_append.2 (v.imp (fun v => ?_) fun ⟨f, e, r, u⟩ => ?_))⟩))), by simp⟩
    · unfold switches; split_ifs at v ⊢; exacts [List.mem_singleton.1 v ▸ List.mem_map_of_mem A.mem, .tail _ (List.mem_flatMap.2 ⟨_, A.mem, v⟩)]
    · subst e; rwa [if_pos ⟨f, p, r⟩]
  · exact .inr (.inl ⟨_, _, List.mem_flatMap.2 ⟨_, stock_mem p, List.mem_flatMap.2 ⟨n, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨x, u, List.mem_map_of_mem v⟩⟩⟩, g⟩)
  exact .inr (.inr ⟨_, _, _, List.mem_flatMap.2 ⟨_, stock_mem p, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨x, u, List.mem_map_of_mem v⟩⟩⟩, g⟩)
omit s y owed in
theorem unwide_join (no : who ≠ .wide) (i k) (h : wideKey k) : join O who own i k = 0 := by
  obtain ⟨a, b, o⟩ := has_join (O := O) (own := own) p.ne; have := layers_le
  have e : ownerOf k = .wide := if_pos (by simpa [wideKey, begins] using h)
  by_cases low : i < 256; · exact o .wide nofun no.symm i k ((owner_low low k).trans e)
  have u : owner i k = .super := if_pos (not_lt.1 low)
  by_cases c : who = .super; swap; · exact o .super nofun (Ne.symm c) i k u
  subst c; refine funext fun l => by_contra fun z => ?_
  obtain ⟨_, -⟩ | ⟨_, -⟩ | ⟨_, -⟩ | ⟨j, -, -, x, m, t, v, -⟩ := thin _ a b i k l u z; iterate 3 omega
  exact (of_decide_eq_true (by computes) : ∀ x ∈ superUses (j + 1), ∀ q ∈ x.2, ownerOf q.1 ≠ .wide) x m _ v e
omit s y p owed thin in
theorem entire_iff {B B' : Batch} {q} (c : B.cards = 8) : ((entire D B).at B' q).Format w ↔ (model (families D) ⟨8, 1, 32, false⟩).Format w := by
  obtain ⟨_, _, _, _⟩ := B; subst c; unfold entire laced; generalize families D = fs; rfl
/-- **In the host's format**, at any batch. -/
theorem Owed.hosted (off : ∀ o : Owner, o.Present → Off (familyOf D o) o) (far : Depth.far → Further (join O who own)) {B B' : Batch} {q} (c : B.cards = 8) : ((entire D B).at B' q).Format (join O who own) := by
  have k := owed.joined (near_suited s).1 y p off; have flat := (plain_nearby (near_suited s).1 y).flat
  rw [entire_iff c]; cases f : Depth.far; · rwa [families_near f]
  rw [ends_iff flat] at k ⊢
  exact ⟨far_format s f k.1 (far f) (unwide_join p thin (by rintro rfl; exact absurd (p.symm.trans (far_parted f).2.1) nofun)), k.2⟩
omit p owed thin in
/-- **And back**: the format for one slot, with the family that the weights choose. -/
theorem near_of {B B' : Batch} {q} (c : B.cards = 8) (h : ((entire D B).at B' q).Format w) : (model (nearby D) ⟨8, 1, 32, false⟩).Format w ∧ ∃ o : Owner, o.Present ∧ Chosen (nearby D) w (familyOf D o) := by
  have P := plain_nearby (near_suited s).1 y; rw [entire_iff c, ends_iff P.flat] at h; have n := near_format s h.1
  obtain ⟨F, C⟩ := chosen P.ok n.1; obtain ⟨o, a, rfl⟩ := (mem_present y).1 C.mem
  exact ⟨(ends_iff P.flat).2 ⟨n, h.2⟩, o, a, C⟩
end KL.Menu
