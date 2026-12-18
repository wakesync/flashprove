-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberIntsLay.lean: all tensors of a member of the family ints. -/
import KL.MemberIntsFits
import KL.MemberIntsBounds
import KL.MemberLined
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Allow.DenseEq KL.Menu Allow.ClassFormat
open Ints (Layer word)
open Spec (Tensors Reach)
open Conditions (live)
attribute [local instance] Depth.reach
/-- A member with all its helpers. -/
structure Plan where
  (E : WeightedEnds) (S : Shared) (depth : ℕ) (part : ℕ → Part) (ε g L κ : ℤ)
def pair (name : String) (n : List ℕ) (b : ℕ) (f : ℕ → ℕ → ℤ × ℤ) : List Item := let y (u : List ℕ) := f (u.headD 0) (u.getLastD 0)
  [⟨("words/" ++ name ++ "cos", n ++ [64], true, b), n ++ [64], fun u => (y u).1⟩, ⟨("words/" ++ name ++ "sin", n ++ [64], true, b), n ++ [64], fun u => (y u).2⟩]
namespace Plan
variable (Z : Plan)
def turnItems (spans : ℕ) : List Item := let z := Z.S.turn; let a := Z.S.amplitude
  (pair "" [32 * spans] 14 (fun t p => angles (32 * spans) (z p) (a p) t) ++ pair "within_" [32] 48 fun u p => turnPower (z p) u) ++ (pair "step_" [] 48 (fun _ p => turnPower (z p) 32) ++ pair "span_" [spans] 47 fun s p => starts (a p) (z p) s)
def masks : List Item := let S := Z.S; [run "mask/query*" 16 S.ratio, run "mask/query" 16 S.ratio, run "mask/head0*" 32 S.kvHeads, run "mask/head0" 8 (S.kvHeads / 4), run "mask/routed0*" 64 S.expertGroups, run "mask/routed0" 64 S.expertGroups,
  run "mask/expert0*" 64 (S.experts / 8), run "mask/expert0" 16 (S.experts / 8 / 4), Part.switch "family" True, ⟨("live/experts", [512], false, 1), [512], fun u => if u.headD 0 % 64 < S.experts / 8 then 1 else 0⟩]
def heat : List Item := [⟨("words/warm", [32], false, 12), [32], fun u => if Z.S.late then Reach.Int.warmth.getD (u.headD 0) 0 else 2048⟩, lone "model/ints/heats" 1 1 (if Z.S.late then 1 else 0)]
def first (spans : ℕ) (far : Bool) : List Item := (closing Z.ε Z.g Z.L).flatMap single ++ (Z.turnItems spans ++ (Z.masks ++ if far then Z.heat else []))
def parts : ℕ → ℕ × ℕ | 0 => 0 | i + 1 => if i < Z.depth then ((Z.part i).P, (Z.part i).G) else 0
def outer : Outer := .of Z.depth Z.E.dModel 1 Z.S.ω Z.S.ρ Z.S.τ Z.κ Z.E.head.scale (Z.E.embeddingWeights · ·) (Z.E.headWeights · ·) Z.E.unused
def network : Network scheme := ⟨Z.E, listed Z.depth (Z.part · |>.blocks)⟩
variable [Depth]
def items : ℕ → List Item | 0 => Z.first Reach.spans Depth.far | i + 1 => if i < Z.depth then (Z.part i).core Z.S Z.E.toEnds Depth.far ++ (Z.part i).masks else []
/-- **The family's tensors.** -/
def own : Tensors := fun i k u => table (Z.items i) k (moved (Z.parts i).1 (Z.parts i).2 k u)
structure Ok : Prop where
  spanned : Spanned
  ends : Z.E.toEnds = ⟨false, tokens, usedOf tokens Z.E.unused, Z.E.dModel, Depth.context, ⟨.range (-4227200) 4226943, outerNorm 24 Z.ε Z.g⟩, ⟨.inr (.int 15), some 2078277632, Z.E.head.scale, 11, 31⟩⟩
  shared : Z.S.Held Z.E.toEnds
  outer : Z.outer.Fits (4096 * (Z.S.ω + 27649) ^ 2)
  start : Takes Z.ε Z.g Z.L 442368 29 17 (4227200 * Z.S.ω)
  part : ∀ i < Z.depth, (Z.part i).Ok Z.S Z.E.toEnds
  causal : Depth.far → ∀ g < Z.depth / 4, ∃ j < 4, (Z.part (4 * g + j)).A.mask = none
variable {Z}
theorem static (i) : ((Z.items i).map (·.slot.1)).Nodup ∧ ∀ q ∈ Z.items i, q.slot.roomy := by
  have k {l : List Item} {s : List Slot} (e : l.map (·.slot) = s) (h : (s.map (·.1)).Nodup ∧ ∀ q ∈ s, q.roomy) : (l.map (·.slot.1)).Nodup ∧ ∀ q ∈ l, q.slot.roomy := by subst e; simpa [Function.comp_def] using h
  rcases i with _ | i <;> rw [items] <;> generalize Depth.far = far
  · refine k (s := (first ⟨Z.E, default, 0, default, 0, 0, 0, 0⟩ Reach.spans far).map (·.slot)) (by cases far <;> rfl) ?_
    generalize Z.E = E; rcases Reach.is with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;> cases far <;> exact of_decide_eq_true (by computes)
  · split; swap; · simp
    exact k (s := Part.slots far ++ (Part.masks default).map (·.slot)) (by rw [List.map_append, Part.slots_eq]; rfl) (by cases far <;> decide +kernel)
variable (ok : Z.Ok)
include ok
theorem Ok.context : Z.E.context = Depth.context := by rw [ok.ends]
theorem Ok.turns (p) (l : p < 64) : let n := 32 * Reach.spans; RotationFits n (Z.S.turn p) (Z.S.amplitude p) ∧ ∀ t < n, let z := angles n (Z.S.turn p) (Z.S.amplitude p) t; z.1 ^ 2 + z.2 ^ 2 ≤ Z.S.τ ^ 2 := by
  have := ok.shared.2.2.2 p l; rwa [ok.context, ok.spanned.rows] at this
theorem Ok.few (i) : (Z.parts i).1 ≤ 4 ∧ (Z.parts i).2 ≤ 64 := by
  rcases i with _ | i <;> rw [parts]; · simp
  split; exacts [⟨(mem_Icc.1 (ok.part i ‹_›).parts.1).2, (mem_Icc.1 (ok.part i ‹_›).parts.2).2⟩, by simp]
theorem Ok.items (i) : ∀ q ∈ Z.items i, q.Ok ∧ q.slot.roomy := fun q m => by
  refine ⟨?_, (static i).2 q m⟩; revert q
  rcases i with _ | i <;> rw [Plan.items]; swap; · split; exacts [(ok.part i ‹_›).items ok.shared ok.outer.width.2.1 _, nofun]
  have s := ok.shared.1; simp only [mem_Icc] at s; have n : 0 < Reach.spans ∧ Reach.spans ≤ 256 := by rcases Reach.is with p | p <;> omega
  have z p l := (ok.turns p l).1.sizes (by omega)
  have y {b} {x : ℤ} (h : |x| ≤ 2 ^ b - 1) : IsSigned (b + 1) x := by have := abs_le.1 h; unfold IsSigned; rw [Nat.add_sub_cancel]; omega
  simp only [first, List.forall_mem_append]
  refine ⟨List.forall_mem_flatMap.2 fun s m => single_ok (ok.start.types (by decide) s m), ?_, ?_, ?_⟩
  · simp only [turnItems, pair, List.cons_append, List.nil_append, List.forall_mem_cons, Item.Ok, List.forall₂_refl, true_and, ev_cons, ev_nil, Slot.Has, if_true]
    exact ⟨fun t a p l => ((ok.turns p l).1.2.2 t a).1, fun t a p l => ((ok.turns p l).1.2.2 t a).2, fun u a p l => y ((z p l).1 u a.le).1, fun u a p l => y ((z p l).1 u a.le).2,
      fun p l => y ((z p l).1 32 le_rfl).1, fun p l => y ((z p l).1 32 le_rfl).2, fun u a p l => y ((z p l).2 u (by omega)).1, fun u a p l => y ((z p l).2 u (by omega)).2, nofun⟩
  · simp only [masks, List.forall_mem_cons]
    refine ⟨run_ok ?_, run_ok ?_, run_ok ?_, run_ok ?_, run_ok ?_, run_ok ?_, run_ok ?_, run_ok ?_, lone_ok bit_ok, ⟨by simp, fun _ _ => bit_ok⟩, nofun⟩ <;> omega
  · split; swap; · nofun
    refine List.forall_mem_cons.2 ⟨⟨by simp, ev_cons.2 fun j l => ev_nil.2 ?_⟩, List.forall_mem_singleton.2 (lone_ok bit_ok)⟩
    have := Reach.Int.few_warmth j l; show IsUnsigned 12 (if _ then Reach.Int.warmth.getD j 0 else _); unfold IsUnsigned; split <;> omega
theorem Ok.tiny : Tiny Z.own := fun i k u => by
  unfold own; obtain e | ⟨q, m, -, e⟩ := table_cases (Z.items i) k <;> rw [e]
  exacts [by simp [Spec.prime_val], ((ok.items i q m).1.has _).small (of_decide_eq_true (ok.items i q m).2).1]
variable {w : Tensors} (h : Has w .ints Z.own) {i : ℕ} (hi : i ≤ layers)
include h hi
omit ok in
theorem raw {k} (o : ownerOf k = .ints ∧ (spots.lookup k).all (·.2 ≠ 255)) : w i k = table (Z.items i) k := by
  have := layers_le; rw [h i k ((owner_low (by omega) k).trans o.1)]; funext u; unfold own moved; split; swap; · rfl
  simp_all
theorem Ok.dense : w i "mask/dense*" = leading (Z.parts i).1 ∧ w i "mask/dense" = leading (Z.parts i).1 ∧ w i "mask/dense_groups*" = leading (Z.parts i).2 ∧ w i "mask/dense_groups" = leading (Z.parts i).2 := by
  simp (disch := decide +kernel) only [raw h hi]
  have z : (0 : List ℕ → ℤ) = leading 0 := funext fun u => by unfold leading; split <;> simp
  rcases i with _ | i
  · rw [Plan.items]; cases Depth.far <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> refine .trans ?_ z <;> computes
  have H := holds_table (static (Z := Z) (i + 1)).1; rw [Plan.items] at H ⊢; rw [parts]; split; swap; · exact ⟨z, z, z, z⟩
  rw [if_pos ‹_›] at H; replace H := (holds_append.1 H).2; simp only [Holds, Part.masks, List.forall_mem_cons, run_val] at H
  exact ⟨H.2.1, H.1, H.2.2.2.1, H.2.2.1⟩
omit ok h hi [Depth] in
theorem live_leading {n m} (l : n ≤ m) : live (leading n) m = n := by
  rw [Conditions.live_eq_old]; exact card_run l fun j _ => by simp [leading]
theorem Ok.seen (D) {k} (o : ownerOf k = .ints) (n : k ≠ "mask/dense*") : (K D).seen w i k = table (Z.items i) k :=
  have d := ok.dense h hi; have := layers_le
  seen_table (ok.items i) (ok.few i) (fun k o => h i k ((owner_low (by omega) k).trans o)) ⟨d.1 ▸ live_leading (ok.few i).1, d.2.2.1 ▸ live_leading (ok.few i).2⟩ o n
theorem Ok.holds (D) {l} (s : l ⊆ Z.items i) (n : "mask/dense*" ∉ l.map (·.slot.1)) : Holds l ((K D).seen w i) := fun q m =>
  (ok.seen h hi D (of_decide_eq_true (ok.items i q (s m)).2).2.1 fun e => n (e ▸ List.mem_map_of_mem m)).trans (holds_table (static i).1 q (s m))
omit hi
theorem Ok.model (D) : Holds (Z.first Reach.spans Depth.far) ((K D).seen w 0) := ok.holds h (Nat.zero_le _) D (List.Subset.refl _) (by cases Depth.far <;> exact of_decide_eq_true (by computes))
theorem Ok.layer (D) (l : i < Z.depth) : Holds ((Z.part i).core Z.S Z.E.toEnds Depth.far) ((K D).seen w (i + 1)) :=
  ok.holds h (l.trans_le ok.outer.depth.2) D (by rw [Plan.items, if_pos l]; exact List.subset_append_left ..) (by cases Depth.far <;> exact of_decide_eq_true (by computes))
end Plan
end KL.Eval.Transformer
