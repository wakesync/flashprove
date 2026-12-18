-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberHybridSeated.lean: int_hybrid in a class, both ways. -/
import KL.MemberHybridLaid
import KL.MemberLined
import KL.ReadHybridHeld
namespace KL.Eval.Hybrid
open Finset Allow.HybridFormat Allow.ClassFormat
open Conditions (live)
open Conditions.Hybrid (Sizes)
open Spec (Tensors Cousins hosted)
open Menu (Depth layers tokens Has Mask fulfilled nearby families)
open Super.Hybrid (Shape family)
attribute [-instance] Menu.Depth.plain
variable [Depth] {D : Llama.Dial} {N : Network scheme} {Z : Sizes} {u w : Tensors} {context : ℕ}
/-- **What the host asks of a member.** -/
structure Within (N : Network scheme) : Prop where
  (present : Depth.super) (vocab : Ends.vocab N.ends = tokens) (context : Ends.context N.ends = Depth.context)
  (long : Depth.far = decide (8192 < Depth.context)) (depth : N.layers.length ≤ layers)
  experts : ∀ b ∈ N.layers.flatten, ∀ E, Block.kind b = .moe E → E.top_k ≤ Depth.picks.1 ∧ Depth.grain ∣ E.hidden
  steps : 512 ∣ Ends.d_model N.ends ∧ ∀ b ∈ N.layers.flatten, (∀ E, Block.kind b = .moe E → 8 ∣ E.experts ∧ 256 ∣ E.shared_hidden) ∧ ∀ M, Block.kind b = .mamba2 M → Depth.far → M.groups = 8
  cases : ∀ b ∈ N.layers.flatten, Block.Cased b Depth.far
theorem far_is (i k l) (s : k ≠ "*") : Reach.superParts.seen (Reach.pickParts.seen w) i k l = if (∀ q ∈ Reach.superParts.weights.lookup k, l.getD q.1 0 ≤ q.2) ∧ ∀ q ∈ Menu.pickParts.weights.lookup k, l.getD q.1 0 ≤ q.2 then w i k l else 0 := by
  rw [Menu.pick_seen_far, seen_at _ rfl rfl _ _ _ _ s fun q m => cuts_ne (List.mem_append_left _ (List.mem_of_mem_drop (mem_lookup m))), seen_at _ rfl rfl _ _ _ _ s fun q m => cuts_ne (List.mem_append_right _ (mem_lookup m)), ← ite_and]
attribute [local irreducible] Mask.live in
theorem opened_is (p : Depth.parted) : ∃ y S, Cuts y w ∧ @sizesOf S = sizes (seen w) ∧ opened context w = read Depth.far S y tokens context w := by
  unfold opened; cases f : Depth.far; · exact ⟨_, _, seen_cuts w, sizes_eq _, by simp only [Says.Menu.view, p, if_true]; rfl⟩
  refine ⟨_, _, fun i k l s => ?_, ?_, rfl⟩
  · rw [far_is _ _ _ s]; exact ⟨fun h => if_pos ⟨fun q m => h q (List.mem_append_left _ (List.mem_of_mem_drop (mem_lookup m))), fun q m => h q (List.mem_append_right _ (mem_lookup m))⟩, fun z => by rw [z, ite_self]⟩
  generalize e : Reach.superParts.seen _ = y
  have same : ∀ k ∈ ["mask/d0*", "mask/member0*", "mask/query0*", "mask/key_head*", "mask/pick*", "mask/expert*", "mask/m0*", "mask/s0*", "model/super/group_epsilon"], y 0 k = seen w 0 k := fun k m => funext fun l => by
    have : k ≠ "*" ∧ Reach.superParts.weights.lookup k = Menu.superParts.weights.lookup k := by revert k; simp [Reach.superParts, Menu.superParts, Menu.Family.placing, List.lookup]
    rw [← e, far_is _ _ _ this.1, seen_is _ _ _ _ this.1, this.2]; simp only [rooms, List.forall_mem_append, Option.mem_toList]; congr
  have g : live (y 0 "mask/group*") 8 = live (seen w 0 "mask/group*") 16 := by
    have n : Menu.pickParts.weights.lookup "mask/group*" = none := by simp [Menu.pickParts, Menu.Family.placing]
    simp only [live, Nat.count_eq_card_filter_range, ← e, far_is 0 "mask/group*" _ (by decide), seen_is w 0 "mask/group*" _ (by decide), rooms, n]
    refine congrArg card (Finset.ext fun j => ?_); by_cases c : j ≤ 7 <;> simp [Reach.superParts, Menu.superParts, Menu.Family.placing, List.lookup, c] <;> omega
  have t (n k top g) (h : (⟨0, k, ⟨top - 1, n⟩, g⟩ : Mask) ∈ Super.Hybrid.Far.masks 0 ∧ top - 1 + 1 = top) : Super.Hybrid.Far.topOf y 0 n + 1 = max 1 (live (y 0 (k ++ "*")) top) := by
    have := Super.Hybrid.Far.top_is (w := y) h.1; rw [live_eq] at this; dsimp only at this; rw [h.2] at this; unfold live Nat.count; beta_reduce; omega
  have s (a b c d e f g h i l p) : @sizesOf ⟨a, b, c, d, e, f, g, h, i, l, p⟩ = ⟨a + 1, b + 1, c + 1, d + 1, e + 1, g + 1, f + 1, h + 1, i + 1, l⟩ := rfl
  unfold Super.Hybrid.Far.shapeOf; rewrite [s, t 6 "mask/d0" 8192 512 (by decide +kernel), t 8 "mask/group" 8 1 (by decide +kernel), t 9 "mask/member0" 16 2 (by decide +kernel), t 17 "mask/query0" 16 4 (by decide +kernel), t 16 "mask/key_head" 32 1 (by decide +kernel),
    t 22 "mask/expert" 64 1 (by decide +kernel), t 23 "mask/pick" 32 1 (by decide +kernel), t 24 "mask/m0" 16128 128 (by decide +kernel), t 25 "mask/s0" 16384 256 (by decide +kernel)]
  simp only [List.forall_mem_cons] at same; simp only [sizes, String.reduceAppend, same, g]
/-- Sizes for the masks, with none for kinds that the network lacks. -/
theorem fits_some (W : Within N) (b : Held N) (g : 0 < Depth.grain) : ∃ Z, Fits Z N := by
  have one {α} (f : α → Kind) : (∃ x ∈ N.layers.flatten, ∃ a, Block.kind x = f a) ∨ ∀ x ∈ N.layers.flatten, ∀ a, Block.kind x ≠ f a := by by_contra! c; exact c.2.elim fun x ⟨m, a, e⟩ => c.1 x m a e
  have ok := b.2.2.2; have ag := b.2.1
  obtain ⟨z1, z2, ε, r1, s1⟩ : ∃ g h ε, (g ≤ 8 ∧ h ≤ 16 ∧ 2 ∣ h ∧ ε ∈ Set.Ico (2 ^ 20 : ℤ) (2 ^ 33)) ∧ ∀ x ∈ N.layers.flatten, ∀ M, Block.kind x = .mamba2 M → M.groups = g ∧ M.heads = g * h ∧ M.norm_eps = ε := by
    obtain ⟨⟨_, _, _⟩, m, M, rfl⟩ | no := one .mamba2; swap; · exact ⟨0, 0, 2 ^ 20, by simp, fun x m a e => (no x m a e).elim⟩
    obtain ⟨-, -, ⟨⟨x, k, v, z⟩, -, e, -⟩, -⟩ := ok _ m; rw [mem_Icc] at x v
    exact ⟨_, 2 * k, _, ⟨x.2, by omega, by omega, e⟩, fun x n a e => by have := ag x n _ m; rw [e] at this; exact ⟨this.2.1, this.1.trans z, this.2.2⟩⟩
  obtain ⟨z3, z4, r2, s2⟩ : ∃ q k, (q ≤ 16 ∧ 4 ∣ q ∧ k ≤ 32) ∧ ∀ x ∈ N.layers.flatten, ∀ A, Block.kind x = .attention A → A.kv_heads = k ∧ A.heads = k * q := by
    obtain ⟨⟨_, _, _⟩, m, M, rfl⟩ | no := one .attention; swap; · exact ⟨0, 0, by simp, fun x m a e => (no x m a e).elim⟩
    obtain ⟨-, -, ⟨⟨x, k, v, z⟩, -⟩, -⟩ := ok _ m; rw [mem_Icc] at x v
    exact ⟨4 * k, _, ⟨by omega, by omega, x.2⟩, fun x n a e => by have := ag x n _ m; rw [e] at this; exact ⟨this.2, this.1.trans z⟩⟩
  obtain ⟨z5, z6, z7, z8, r3, s3⟩ : ∃ e p n s, (e ≤ 64 ∧ p ≤ Depth.picks.1 ∧ n ≤ neurons + 1 ∧ Depth.grain ∣ n ∧ s ≤ 8192 ∧ 256 ∣ s) ∧ ∀ x ∈ N.layers.flatten, ∀ E, Block.kind x = .moe E → E.experts = 8 * e ∧ E.top_k = p ∧ E.hidden = n ∧ E.shared_hidden = s := by
    obtain ⟨⟨_, _, _⟩, m, M, rfl⟩ | no := one .moe; swap; · exact ⟨0, 0, 0, 0, by simp, fun x m a e => (no x m a e).elim⟩
    obtain ⟨-, -, ⟨v, -, -, x, y, -⟩, -⟩ := ok _ m; rw [mem_Icc] at x v y; obtain ⟨⟨k, z⟩, j, s⟩ := (W.steps.2 _ m).1 M rfl; obtain ⟨p, r, e⟩ := W.experts _ m M rfl
    have := Nat.mul_le_mul_right Depth.grain ((Nat.le_div_iff_mul_le g).2 ((mul_comm ..).trans_le (e ▸ x.2))); rw [mul_comm, ← e] at this
    exact ⟨k, _, _, _, ⟨by omega, p, by unfold neurons; omega, ⟨r, e⟩, by omega, j, s⟩, fun x n a e => by have := ag x n _ m; rw [e] at this; exact ⟨this.1.trans z, this.2⟩⟩
  have m := b.2.2.1.2.1; rw [mem_Icc] at m
  refine ⟨⟨Ends.d_model N.ends, z1, z2, z3, z4, z5, z6, z7, z8, ε⟩, ⟨by simp only [Under, cutRooms]; omega, r3.2.1, by simp [counts, *], r1.2.2.2⟩, W.vocab, W.depth, rfl, fun x m => ?_, W.steps.1, fun x m a c => ?_⟩
  · cases e : Block.kind x; exacts [s1 x m _ e, s2 x m _ e, s3 x m _ e]
  cases e : Block.kind x <;> rw [e] at a <;> try contradiction
  exact (s1 x m _ e).1.symm.trans ((W.steps.2 x m).2 _ e (W.long ▸ decide_eq_true (W.context ▸ c)))
theorem heated_off (h : Has w .ints 0) : Reach.Int.Heated w := by
  have := Menu.layers_le
  have z (i) (hi : i < 256) : ∀ k ∈ ["words/warm", "model/ints/heats", "mask/ints/family", "mask/ints/near", "mask/ints/far", "mask/ints/block"], w i k = 0 := fun k m => h i k ((Menu.owner_low hi k).trans (by revert k; decide +kernel))
  simp only [List.forall_mem_cons] at z
  exact ⟨by simp [z 0], by simp [z 0], fun i _ => by simp [z (i + 1) (by omega)], fun i _ => by simp [z (i + 1) (by omega)], fun i _ => by simp [z (4 * i + 4) (by omega)], fun i _ => by simp [z (i + 1) (by omega)]⟩
variable (s : fulfilled D) (y : Depth.parted)
include s y
theorem parts_ok : Menu.parted Menu.superParts family Menu.lone ∧ Menu.parted Menu.pickParts Menu.leaner Menu.lone := ((of_decide_eq_true (Menu.near_suited s).1).2.2.2.2.2.2.2.1 y).2
theorem super_off : Menu.Off (Menu.familyOf D .super) .super := off_super (parts_ok s y)
/-- At any sizes of the masks that fit. -/
theorem seated_at (W : Within N) (F : Fits Z N) (b : Held N) (parts) : Menu.Seated D .super (opened Depth.context) N parts := by
  obtain ⟨κ, o⟩ := owed F b (parts_ok s y)
  refine ⟨_, _, o, rfl, fun w a h => ⟨⟨thin F b a h, fun f z => ⟨fun _ => heated_off (z _ nofun nofun), fun _ i hi on j le => ?_⟩⟩, by simp, ?_⟩⟩
  · replace on := (switch_is F h cuts_self hi "state_space" (by decide)).symm.trans on
    have ok {B} (m : B ∈ layerAt N i) := (block_ok F b m).1.2; rw [W.context, ← W.long, f] at ok
    have : Z.groups = 8 := by
      have f := formed b i; generalize layerAt N i = l at f ok on; clear * - f ok on
      obtain rfl | ⟨b, u | ⟨_ | _, u⟩, rfl | ⟨a, _, x, rfl⟩⟩ := f.cases <;> simp [*, Tag.Sized, kinds, Tag.names] at ok on <;> omega
    rw [show w 0 _ = leading Z.groups from model_is F h cuts_self ("mask/group*", leading Z.groups) (by simp [modelWords, counts])]; exact if_pos (by omega)
  obtain ⟨v, S, c, z, e⟩ := opened_is (w := w) (context := Depth.context) y
  have r := same_read F b a h c z; rw [W.context, ← W.long, ← e] at r
  exact ⟨(r.written b).imp .symm .symm, r.alike b, trivial⟩
/-- **A member of int_hybrid is laid in the host, and is read back with its text and its run.** -/
theorem seated (W : Within N) (b : InBounds N) (parts) : Menu.Seated D .super (opened Depth.context) N parts := by
  replace b : Held N := ⟨b.1, b.2.1, b.2.2.1, fun x m => (b.2.2.2 x m).held (W.context ▸ W.long ▸ W.cases x m)⟩
  have := (Menu.plain_nearby (Menu.near_suited s).1 y).masks ⟨0, "mask/m0", ⟨neurons, 24⟩, Depth.grain⟩ (mem_masks.2 (.inr (.inr ⟨0, Nat.zero_le _, _, (Menu.mem_present y).2 ⟨.super, W.present, rfl⟩, by simp [Menu.familyOf, (super_masks 0).1]⟩)))
  obtain ⟨Z, F⟩ := fits_some W b (of_decide_eq_true this).1; exact seated_at s y W F b parts
/-- **What a class's tensors hold is in bounds.** -/
theorem opened_inBounds {B B' q} (eight : B.cards = 8) (F : ((Menu.entire D B).at B' q).Format w) (has : Depth.super) (up : w 0 "mask/super/family" [0] = 1) (long : Depth.far = decide (8192 < context)) : InBounds (opened context w) := by
  obtain ⟨f, o, -, C⟩ := Menu.near_of s y eight F; have m := (Menu.mem_present (D := D) y).2 ⟨.super, has, rfl⟩
  rw [← (C.others _ m).resolve_right fun z => by simpa using up.symm.trans z] at C
  obtain ⟨v, S, c, z, e⟩ := opened_is (w := w) (context := context) y
  exact Held.bounds <| e ▸ bounds_of_format (parts_ok s y) C (common_of (Menu.plain_nearby (Menu.near_suited s).1 y) f C).1 (f.1.2 _ m) c z long fun far => (Menu.further_of s far ((Menu.entire_iff eight).1 F).1).1.2 has
theorem lined_inBounds {B q} (F : ((Menu.lined D Ends.oneSlot).at B q).Format w) (has : Depth.super) (up : w 0 "mask/super/family" [0] = 1) (long : Depth.far = decide (8192 < context)) : InBounds (opened context w) :=
  opened_inBounds (B := Ends.oneSlot) (B' := B) (q := q) s y rfl ⟨F.1.1, F.2⟩ has up long
omit s y
theorem read_cousins {far S v v' n} (c : Cousins u w) (d : ∀ i k, hosted k ∧ k ≠ "*" → v i k = v' i k) : read far S v n context u = read far S v' n context w := by
  have l (i) (b : Bool) : ∀ k ∈ ["", "_keep", "_least"], v i (Super.Mamba.last b ++ k) = v' i (Super.Mamba.last b ++ k) := fun k m => d _ _ (by revert k b; decide +kernel)
  simp only [List.forall_mem_cons, String.append_empty] at l; unfold Cousins at c
  simp (disch := decide +kernel) only [read, ends, layer, first, last, closed, mamba, attention, moe, conv, lines, codedLines, words, lit, Super.Hybrid.firstLeast, Menu.depth, Mask.live, l, d, c]
theorem opened_cousins (y : Depth.parted) (c : Cousins u w) : opened context u = opened context w := by
  unfold opened; simp only [Says.Menu.view, y, if_true]; split
  · have d (i k) (h : hosted k ∧ k ≠ "*") : Reach.superParts.seen (Reach.pickParts.seen u) i k = Reach.superParts.seen (Reach.pickParts.seen w) i k := funext fun l => by rw [far_is _ _ _ h.2, far_is _ _ _ h.2, c i k h.1]
    rw [read_cousins c d]; generalize Reach.superParts.seen (Reach.pickParts.seen u) = a, Reach.superParts.seen (Reach.pickParts.seen w) = b at d ⊢; refine congrArg (read _ · _ _ _ _) ?_
    have t : Super.Hybrid.Far.topOf a 0 = Super.Hybrid.Far.topOf b 0 := funext fun n => by
      unfold Super.Hybrid.Far.topOf; cases e : List.find? _ _; · rfl
      simp only [Option.elim, Mask.live, d _ _ ((by decide +kernel : ∀ m ∈ Super.Hybrid.Far.masks 0, hosted m.name.key ∧ m.name.key ≠ "*") _ (List.mem_of_find?_eq_some e))]
    simp only [Super.Hybrid.Far.shapeOf, t, d 0 "model/super/group_epsilon" (by decide +kernel)]
  have d (i k) (h : hosted k ∧ k ≠ "*") : seen u i k = seen w i k := funext fun l => by rw [seen_is _ _ _ _ h.2, seen_is _ _ _ _ h.2, c i k h.1]
  unfold seen at d; rw [read_cousins c d]; generalize Menu.superParts.seen (Menu.pickParts.seen u) = a, Menu.superParts.seen (Menu.pickParts.seen w) = b at d ⊢; refine congrArg (read _ · _ _ _ _) ?_
  have t : Super.Hybrid.topOf a 0 = Super.Hybrid.topOf b 0 := funext fun n => by
    unfold Super.Hybrid.topOf; cases e : List.find? _ _; · rfl
    simp only [Option.elim, Mask.live, d _ _ ((by decide +kernel : ∀ m ∈ Super.Hybrid.masks 0, hosted m.name.key ∧ m.name.key ≠ "*") _ (List.mem_of_find?_eq_some e))]
  simp only [Super.Hybrid.shapeOf, t, d 0 "model/super/group_epsilon" (by decide +kernel)]
end KL.Eval.Hybrid
