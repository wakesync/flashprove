-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuIntsPass.lean: layers that pass the integer family's one-time proof are sound (after LlamaPass). -/
import KL.MenuIntsSizes
import KL.MenuIntsValid
import KL.LlamaPass
set_option linter.unusedSectionVars false
namespace KL.Spec
open Finset Function
def Room.to (s : Var → Var) (q : Room) : Room := ⟨q.key, q.axes.map s, q.limbs, q.a.to s⟩
/-- Axes and sizes of tensors. An axis with a room counts to its live end. -/
abbrev Marked := Nm → Option (List Var × ℕ)
namespace Masks
variable (K : Masks) (M : Marked)
def inside : Ix → Var → Bool
  | .on [u], v => u = v ∨ K.find v = none ∧ K.known u ∧ u.top ≤ v.top | .num k, v => K.find v = none ∧ k ≤ v.top | _, _ => false
/-- A bound on the size at any live sizes. -/
def size : Ex → Option ℕ
  | .num c => c.natAbs
  | .leaf x ixs => (M x).bind fun q => if List.Forall₂ (K.inside · ·) ixs q.1 then q.2 else none
  | .tie .. => some 1
  | .add a b => (size a).bind fun x => (size b).map (x + ·)
  | .mul a b => (size a).bind fun x => (size b).map (x * ·)
  | .sum v a => if K.known v then (size a).map ((v.top + 1) * ·) else none
def small (a : Ex) : Bool := ∃ x ∈ K.size M a, x < 2 ^ 126
def tame (q : Room) : Bool := (∀ v ∈ q.axes, v.name ≠ 26) ∧ q.limbs ≤ 17 ∧ K.small M q.a
def Marks (n : ℕ → ℕ) (W : World) : Prop := K.Lives n W ∧ ∀ x q, M x = some q → ∀ l, List.Forall₂ (· ≤ ·) l (tops (q.1.map (K.sized n))) → |W x l| ≤ q.2
variable {K M} {n : ℕ → ℕ} {W : World} (h : K.Marks M n W)
include h
theorem abs_size : ∀ (a : Ex) {x e}, K.size M a = some x → Ok e → |(a.to (K.sized n)).val W e| ≤ x
  | .num _, _, _, s, _ => by cases s; simp [Ex.to]
  | .leaf x ixs, _, e, s, he => by
    obtain ⟨⟨vs, y⟩, f, s⟩ := Option.bind_eq_some_iff.1 s
    split_ifs at s with t; cases s
    refine h.2 x _ f _ ?_
    clear * - h he t; dsimp only at t ⊢
    induction t with
    | nil => exact .nil
    | @cons x v _ _ a _ ih =>
      refine .cons ?_ ih
      obtain (_ | ⟨u, _ | _⟩) | k := x <;> simp only [inside, decide_eq_true_eq, reduceCtorEq] at a
      · exact (Ix.val_one _).trans_le ((he _).trans (a.elim (· ▸ le_rfl) fun a => (same a.1).1.symm ▸ (h.1.short a.2.1).trans a.2.2))
      · exact (same a.1).1.symm ▸ a.2
  | .tie .., _, _, s, _ => by cases s; simp only [Ex.to, Ex.val]; split <;> simp
  | .add a b, _, _, s, he | .mul a b, _, _, s, he => by
    obtain ⟨_, p, s⟩ := Option.bind_eq_some_iff.1 s; obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 s
    have p := abs_size a p he; have q := abs_size b q he
    push_cast; first | exact abs_add_le' p q | exact abs_mul_le p q
  | .sum v a, _, _, s, he => by
    obtain ⟨k, s⟩ := Option.ite_none_right_eq_some.1 s; obtain ⟨_, p, rfl⟩ := Option.map_eq_some_iff.1 s
    exact (abs_sum_le fun i m => abs_size a p (he.update (Nat.le_of_lt_succ m))).trans (by exact_mod_cast Nat.mul_le_mul_right _ (Nat.succ_le_succ (h.1.short k)))
theorem abs_small {a e} (t : K.small M a) (he : Ok e) : |(a.to (K.sized n)).val W e| ≤ 2 ^ 126 := by
  obtain ⟨x, s, c⟩ := of_decide_eq_true t; have := abs_size h a s he; omega
end Masks
end KL.Spec
namespace KL.Sized
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Llama (Dial pA cA member position)
open Menu (Mask wide layers)
variable [R : Reach] [d : Dial] [Menu.Depth] {B : Batch} {i : ℕ} {W : World} {w : Tensors} {D : Data} {e : Env}

/-! ## Nothing wraps -/
def known (i : ℕ) : Known := fun x => if x.kind = .data then (boundData.find? (·.1 = x)).map (·.2.1, 1) else if x.kind ≠ .weight then none
  else if x = groupMask.name then some ([127], 1) else if x ∈ ["wide", "half_root", "turn"].map (⟨.weight, 0, "model/" ++ ·⟩) then some ([0], if x.key = "model/turn" then 2 ^ 14 else 2 ^ 8) else if x.layer ≠ i then none
  else (((@ranges _ i rooms).find? (·.key = x.key)).map fun r => (tops r.axes, max r.least.natAbs r.most.natAbs)).or (((singles i).find? ("words/" ++ ·.1 = x.key)).map fun q => ([7], 2 ^ q.2))
def loose (i : ℕ) : Marked := fun x => (known i x).map fun q => (q.1.map (⟨·, 99⟩), q.2)
def tight [Shape] (i : ℕ) : List (Nm × List Var × ℕ) := (⟨.weight, i, "first_k"⟩, [hA, pA, cA], 2 ^ 22) :: heads.flatMap fun Q =>
  [(⟨.cell, i, Q.key ++ "/root"⟩, Axis.limb 6 :: (Q.hs ++ [pA, cA, pB, cB]), 127), (⟨.cell, i, Q.key ++ "/ints_gauge"⟩, Q.hs ++ [pA, cA] ++ [three, channel], 960 * 128)]
def marked (i : ℕ) : Marked := fun x => (((@tight rooms i).find? (·.1 = x)).map (·.2)).or (loose i x)
def tame : Bool := let _ := rooms; (List.range (layers + 1)).all fun i => (bounds i).all ((under (whole i) 0).tame (loose i)) ∧ (i ≠ 0 → (headRooms i).all ((under (whole i) 0).tame (marked i)) ∧
  (curveZeros i "" dense).all ((under (whole i) 0).small (loose i)) ∧ (curveZeros i "routed_" group).all ((under part 0).small (loose i)) ∧ (halfRooms i "routed_" group).all ((under part 0).tame (loose i)))
theorem natural_rooms (Z : Shape) (i) : let s ms x := (under ms 0).sized (Z.top x)
    (@bounds _ _ i rooms).map (.to (s (whole i) Z.n)) = bounds i ∧ ((@tight rooms (i + 1)).map (fun q => (q.1, q.2.1.map (s (whole (i + 1)) Z.n), q.2.2)) = tight (i + 1) ∧ (@headRooms (i + 1) rooms).map (.to (s (whole (i + 1)) Z.n)) = headRooms (i + 1)) ∧ (curveZeros (i + 1) "" (@dense rooms)).map (.to (s (whole (i + 1)) Z.n)) = curveZeros (i + 1) "" dense ∧
      (curveZeros i "routed_" (@group rooms)).map (.to (s part Z.r)) = curveZeros i "routed_" group ∧ (halfRooms i "routed_" (@group rooms)).map (.to (s part Z.r)) = halfRooms i "routed_" group := by
  obtain ⟨_ | _⟩ := R <;> obtain ⟨_ | _⟩ := d <;> cases i <;> refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> computes
theorem leaves {K : Masks} {M n} {qs : List Room} (h : K.Marks M n W) (t : qs.all (K.tame M)) (H : ∀ q ∈ qs.map (Room.to (K.sized n)), (q.rules i).Hold W) : Ints.Leaves W (qs.map (.to (K.sized n))) :=
  List.forall_mem_map.2 fun q m _ he => have ⟨a, b, t⟩ := of_decide_eq_true (List.all_eq_true.1 t q m)
    room_nonneg (H _ (List.mem_map_of_mem m)) (List.forall_mem_map.2 fun v k => by unfold Masks.sized; split <;> exact a v k) b he ((Masks.abs_small h t he).trans (by norm_num))
theorem unswitch {g qs} (H : (switched i g qs).Hold W) (up : ∀ e, g.val W e = 1) : ∀ q ∈ qs, (q.rules i).Hold W := fun _ m e he =>
  have H := H.of_all (List.mem_map_of_mem m) e he; ⟨List.forall_mem_singleton.2 (by simpa only [Ex.val_sub, Ex.val_mul, up, one_mul] using H.zero _ (.head _)), nofun, H.within⟩
theorem zeros {K : Masks} {M n} {l : List Ex} (h : K.Marks M n W) (t : l.all (K.small M)) (H : ∀ e, Ok e → Zero (l.map (.to (K.sized n))) W e) : ∀ a ∈ l.map (Ex.to (K.sized n)), ∀ e, Ok e → a.val W e = 0 :=
  List.forall_mem_map.2 fun a m e he => zero_of_small (H e he _ (List.mem_map_of_mem m)) (by have := Masks.abs_small h (List.all_eq_true.1 t a m) he; rw [prime_val]; omega)
theorem told_rest {q k} (hW : Based D W) (h : (told i q).Hold W) (hk : k ≤ 7) (h0 : k ≠ 0) : W.weights i ("words/" ++ q.1) [k] = 0 := by
  unfold told at h; dsimp only at h
  split_ifs at h <;> have z := (h _ (ok_zero.update (v := eight) hk)).zero _ (.head _) <;> values [h0, if_false, zero_mul] at z <;> exact eq_of_small z (hW.small ..) (by norm_num)
theorem known_holds (hW : Based boundData W) (T : family.Tidy W.weights) (h : once.Hold W) (hi : i ≤ layers) (S : Shown W i) : (known i).Holds W := by
  rintro ⟨k, j, key⟩ q f l hl
  unfold known at f; split_ifs at f with a b c m u v
  · obtain ⟨q, g, rfl⟩ := Option.map_eq_some_iff.1 f
    have m := List.mem_of_find?_eq_some g
    rw [← of_decide_eq_true (List.find?_some g :), hW.data q m l hl]; exact Llama.data_le m hl
  · cases f; obtain _ | ⟨p, _ | _⟩ := hl
    rw [c, show W groupMask.name _ = _ from (T.masks 0 (Nat.zero_le _) groupMask (by simp [family])).2 _ p]; split_ifs <;> simp
  iterate 2
    cases f; obtain _ | ⟨p, _ | _⟩ := hl; cases Nat.le_zero.1 p
    have := T.words; simp only [Menu.numbers, forall_eq_or_imp, World.weights, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, String.reduceAppend] at this m
    rcases m with m | m | m <;> cases m <;> simp [abs_le] at u ⊢ <;> omega
  obtain rfl : k = .weight := not_not.1 b; obtain rfl : j = i := not_not.1 v
  rcases Option.or_eq_some_iff.1 f with f | ⟨-, f⟩ <;> obtain ⟨r, g, rfl⟩ := Option.map_eq_some_iff.1 f <;> obtain rfl : _ = key := of_decide_eq_true (List.find?_some g :) <;> have m := List.mem_of_find?_eq_some g
  · exact (S.ranges r m).abs hl (by omega)
  obtain _ | @⟨k, _, _, _, p, _ | _⟩ := hl
  have z k := told_rest (k := k) hW ((h.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi))))).of_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))))
  have s := S.words r m
  rw [word, sum_eq_single 0 (fun k p => z k (Nat.le_of_lt_succ (mem_range.1 p))) (by simp)] at s
  change |W.weights _ _ _| ≤ _; push_cast
  obtain rfl | c := eq_or_ne k 0; exacts [abs_le.2 (by omega), by simp [z k p c]]
theorem loosely {ms n} (h : (known i).Holds W) (L : (under ms 0).Lives n W) (k : ∀ t, (under ms 0).find ⟨t, 99⟩ = none) : (under ms 0).Marks (loose i) n W := ⟨L, fun x _ f l hl => by
  obtain ⟨q, g, rfl⟩ := Option.map_eq_some_iff.1 f
  exact h x q g l (by simpa [tops, comp_def, (Masks.same (k _)).1] using hl)⟩

/-! ## Ranges and caps at a model's sizes -/
section
variable [Z : Shape]
theorem ranges_at (z : Z.ok) {w : Layer} (h : ∀ r ∈ @ranges _ i rooms, r.Holds w) : ∀ r ∈ ranges i, r.Holds w := by
  let s v := if v = @channel rooms then channel else if v = @gA rooms then gA else if v = @hA rooms then hA else if v = @dense rooms then dense else if v = @group rooms then group else v
  have k v : (s v).top ≤ v.top := by obtain ⟨_, _, _, _, _⟩ := z; simp only [s]; split_ifs <;> subst_vars <;> simp <;> omega
  rw [show ranges i = (@ranges _ i rooms).map fun r => { r with axes := r.axes.map s } by obtain ⟨_ | _⟩ := R <;> cases i <;> computes]
  refine List.forall_mem_map.2 fun r m l hl => h r m l ?_
  simp only [tops, List.map_map, List.forall₂_map_right_iff] at hl ⊢
  exact hl.imp fun _ v p => p.trans (k v)
theorem capped_holds {g cap G lines key} {f : Var} (ok : Cap.ok ⟨key, lines, G, channel, 0⟩) (hW : Based D W) (h : (capped i g cap G lines key).Hold W) (r : Range.Holds ⟨key, lines ++ [f, channel], -128, 127, 0⟩ (W.weights i))
    (hf : G.length = f.top + 1) (c : 0 ≤ word (W.weights i) cap ∧ word (W.weights i) cap < 2 ^ 44) {l} (hl : List.Forall₂ (· ≤ ·) l (tops lines)) (up : ∀ e, lines.map e = l → g.val W e = 1) : let y k := W.weights i key (l ++ k)
    (∀ a < G.length, ∀ c ≤ Z.c, W ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c]) = gauged G y a c ∧ |gauged G y a c| ≤ 960 * 128) ∧ Capped G (Z.c + 1) (word (W.weights i) cap) y := by
  have o := of_decide_eq_true ok
  obtain ⟨e, he, rfl⟩ := exists_env o.1 hl
  have hw : Cap.Bytes ⟨key, lines, G, channel, 0⟩ (W.weights i) := fun l hl j p c q => r.abs (by rw [tops, List.map_append]; exact List.rel_append hl (.cons (Nat.le_of_lt_succ (p.trans_eq hf)) (.cons q .nil))) (by simp)
  obtain ⟨-, b, s⟩ := Cap.parts ok hw he
  dsimp only [channel_top] at o b s ⊢
  have y (a) (m : a < G.length) (c) (m' : c < Z.c + 1) : W ⟨.cell, i, key ++ "/ints_gauge"⟩ (lines.map e ++ [a, c]) = gauged G (fun k => W.weights i key (lines.map e ++ k)) a c := by
    have he := (he.update (v := gaugeAxis G.length) (i := a) (by simp; omega)).update (v := channel) (Nat.le_of_lt_succ m')
    have u := (map_update (e := update e (gaugeAxis G.length) a) (v := channel) (k := c) fun v m => (o.2.1 v m).2.1).trans (map_update fun v m => (o.2.1 v m).2.2)
    have z := (h _ he).zero _ (.head _)
    rw [Ex.val_sub, Ex.val_mul, up _ u, one_mul, (Cap.parts ok hw he).1] at z
    values [update_other (u := gaugeAxis _) (v := channel) (by simp), u] at z
    exact eq_of_small z (hW.small ..) ((b a m c m').trans (by norm_num))
  refine ⟨fun a m c m' => ⟨y a m c (Nat.lt_succ_of_le m'), b a m c (Nat.lt_succ_of_le m')⟩, ?_⟩
  replace s := s y _ rfl
  replace b := abs_le.1 (abs_sum_le (A := 8192 * (960 * 128 * (960 * 128))) fun a m => (abs_sum_le fun c m' => abs_mul_le (b a m c m') (b a m c m')).trans (by omega))
  have k {a} (h : Rules.Hold { room ⟨.cell, i, key ++ "/limbs0"⟩ lines 7 a with zero := (room ⟨.cell, i, key ++ "/limbs0"⟩ lines 7 a).zero.map (g * ·) } W) : |a.val W e| ≤ 2 ^ 127 + 2 ^ 120 → 0 ≤ a.val W e := by
    have := room_nonneg (a := g * a + (1 - g) * .upTo 7 fun k => .num (128 ^ k) * .leaf ⟨.cell, i, key ++ "/limbs0"⟩ (.num k :: each lines)) (fun e he => ⟨List.forall_mem_singleton.2
      (((h e he).zero _ (.head _)).trans (dvd_of_eq (by simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_one]; ring))), nofun, (h e he).within⟩) (fun v m => (o.2.1 v m).1) (by omega) he
    simpa only [Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_one, up e rfl, one_mul, sub_self, zero_mul, add_zero] using this
  have := k fun e he => ⟨fun a m => (h e he).zero a (.tail _ m), nofun, (h e he).within⟩
  simp only [Ex.val_sub, s, val_wordOf, Capped, sq, abs_le] at this ⊢
  omega
end

/-! ## The layers -/
attribute [local irreducible] Mask.live
theorem roots (T : family.Tidy w) (i) : @Roots (shape i w) (w 0) := by
  have e : Menu.width w - 1 + 1 = Menu.width w := Nat.sub_add_cancel T.width.2
  have a := (T.words _ (.head _)).1; have b := (T.words _ (.tail _ (.head _))).1
  exact ⟨(shape_ok i w).1, ⟨a, e ▸ T.roots.1⟩, add_nonneg b (by decide), e ▸ T.roots.2.le.trans_eq (by ring)⟩
variable (c : fits B) (t : tame)
section
variable (hW : Based boundData W) (T : family.Tidy W.weights) (h : once.Hold W) (hi : i ≤ layers) (up : family.on i W.weights (family.lead i) = 1)
include c t hW T h hi up
theorem lines_of (h0 : i ≠ 0) : let _ := shape i W.weights; ∀ q ∈ [("q", [gA, hA]), ("k", [hA]), ("v", [hA])], ∀ l, List.Forall₂ (· ≤ ·) l (tops (q.2 ++ [pA, cA])) → let y k := W.weights i q.1 (l ++ k)
    (∀ a < 3, ∀ c ≤ Shape.c, W ⟨.cell, i, q.1 ++ "/ints_gauge"⟩ (l ++ [a, c]) = gauged gaugeFinest y a c ∧ |gauged gaugeFinest y a c| ≤ 960 * 128) ∧ Capped gaugeFinest (Shape.c + 1) (word (W.weights i) "words/cap") y := fun q m l hl => by
  have S := shown c hW T h hi; have z := shape_ok i W.weights; let _ := shape i W.weights
  refine capped_holds (f := three) (g := 1) (G := gaugeFinest) (decide_eq_true ?_) hW (((S.bounds up).2 h0).of_all ?_) (ranges_at z S.ranges _ ?_) rfl (S.words ("cap", 44) (by simp [singles, h0])) hl fun _ _ => rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m <;> rcases m with rfl | rfl | rfl <;> first | exact ⟨by simp [gA, hA, pA, cA], by simp, rfl, z.1, by dsimp only; decide⟩ | simp [ranges, h0]
theorem bounded : Ints.Leaves W (@bounds _ _ i (shape i W.weights)) :=
  have S := shown c hW T h hi; have n := (natural_rooms (shape i W.weights) i).1
  n ▸ leaves (loosely (known_holds hW T h hi S) (whole_lives T hi up 0) fun _ => by cases i <;> rfl) (of_decide_eq_true (List.all_eq_true.1 t i (List.mem_range.2 (Nat.lt_succ_of_le hi)))).1 (n.symm ▸ unswitch (S.bounds up).1 fun e => (val_awake e).trans up)
theorem headed (h0 : i ≠ 0) : Ints.Leaves W (@headRooms i (shape i W.weights)) := by
  have S := shown c hW T h hi; have L := whole_lives T hi up 0; have o := (S.bounds up).2 h0
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h0
  have n := (natural_rooms (shape (i + 1) W.weights) i).2.1
  refine n.2 ▸ leaves ⟨L, fun x q f l hl => ?_⟩ ((of_decide_eq_true (List.all_eq_true.1 t _ (List.mem_range.2 (Nat.lt_succ_of_le hi)))).2 h0).1 (n.2.symm ▸ fun _ m => o.of_all (List.mem_append_right _ (List.mem_map_of_mem m)) :)
  rcases Option.or_eq_some_iff.1 f with g | ⟨-, g⟩; swap
  · exact (loosely (known_holds hW T h hi S) L fun _ => rfl).2 x q g l hl
  obtain ⟨q, g', rfl⟩ := Option.map_eq_some_iff.1 g
  obtain rfl := of_decide_eq_true (List.find?_some g' :)
  let _ := shape (i + 1) W.weights
  suffices k : ∀ q ∈ tight (i + 1), ∀ l, List.Forall₂ (· ≤ ·) l (tops q.2.1) → |W q.1 l| ≤ q.2.2 from List.forall_mem_map.1 (n.1.symm ▸ k :) q (List.mem_of_find?_eq_some g') l hl
  refine List.forall_mem_cons.2 ⟨fun l hl => (Range.holds (r := ⟨_, _, -2 ^ 22, 2 ^ 22 - 1, 4⟩) (by simp [Range.ok, hA, pA, cA]) hW (o.of_all (.tail _ (.head _)))).abs hl (by simp),
    List.forall_mem_flatMap.2 fun Q m => List.forall_mem_cons.2 ⟨fun l hl => ?_, List.forall_mem_singleton.2 fun l hl => ?_⟩⟩
  · obtain ⟨e, he, rfl⟩ := exists_env (by rcases List.mem_pair.1 m with rfl | rfl <;> simp [Axis.limb, gA, hA, pA, cA, pB, cB]) hl
    have := (o.of_all (.head _) e he).within _ (List.mem_map_of_mem m)
    rcases List.mem_pair.1 m with rfl | rfl <;> simp only [Heads.limbs, vals_each] at this ⊢ <;> rw [abs_le] <;> omega
  · rw [tops, List.map_append] at hl
    obtain ⟨u, v, rfl, hu, hv⟩ : ∃ u v, l = u ++ v ∧ List.Forall₂ (· ≤ ·) u (tops (Q.hs ++ [pA, cA])) ∧ List.Forall₂ (· ≤ ·) v [2, Shape.c] :=
      ⟨_, _, (List.take_append_drop _ l).symm, List.forall₂_take_append _ _ _ hl, List.forall₂_drop_append _ _ _ hl⟩
    obtain _ | ⟨a, _ | ⟨b, _ | _⟩⟩ := hv
    have := (lines_of c t hW T h hi up h0 (Q.key, Q.hs) (by rcases List.mem_pair.1 m with rfl | rfl <;> simp) u hu).1 _ (Nat.lt_succ_of_le a) _ b
    exact this.1 ▸ this.2
theorem closes {L x} (k : let _ := shape i W.weights; (outer i).rooms i x ⊆ bounds i) (v : ∀ e, x.val W e = L) (l : 0 ≤ L) : @Closes (shape i W.weights) (W.weights i) i L := by
  have S := (shown c hW T h hi).words; have a := (S _ (.head _)).1; have g := (S _ (.tail _ (.head _))).1; have b := (S _ (.tail _ (.tail _ (.head _)))).1; let _ := shape i W.weights
  exact ⟨⟨a, g⟩, (Norm.of_rooms (fun q m => bounded c t hW T h hi up q (k m)) (roomy i).1 (by cases i <;> exact b) v ⟨l, le_rfl⟩ (by cases i <;> exact a) ⟨b, g⟩ (by cases i <;> exact Nat.succ_pos _)).imp_right (· (by cases i <;> rfl))⟩
theorem parts_of (h0 : i ≠ 0) {name l top} (P : @Part (shape i W.weights) (W.weights 0) (W.weights i) name l top) : let _ := shape i W.weights; let g : Var := ⟨top, 16⟩
    Ints.Leaves W (halfRooms i name g) ∧ (∀ a ∈ curveZeros i name g, ∀ e, Ok e → a.val W e = 0) ∧ (∃ us, halfRanges name us g ⊆ ranges i) ∧
    ∀ k ≤ top, ∀ j < 128, ∀ key ∈ ["gate", "up"], Capped gaugeFine (Shape.c + 1) (word (W.weights i) "words/inner_cap") fun x => W.weights i (name ++ key) (l ++ [k, j] ++ x) := by
  have S := shown c hW T h hi; have z := shape_ok i W.weights; have K := known_holds hW T h hi S
  have u := (of_decide_eq_true (List.all_eq_true.1 t i (List.mem_range.2 (Nat.lt_succ_of_le hi)))).2 h0 |>.2; have n := natural_rooms (shape i W.weights)
  intro Z
  have r := ranges_at z S.ranges; have v := S.words ("inner_cap", 44) (by simp [singles, h0])
  rcases P with ⟨rfl, rfl, rfl⟩ | ⟨x, rfl, rfl, E, hE, a, rfl⟩
  · have o := (S.bounds up).2 h0
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨fun q m => bounded c t hW T h hi up q (List.mem_append_right _ m), (n i).2.2.1 ▸ zeros (loosely K (whole_lives T hi up 0) fun _ => rfl) u.1 fun e he => (n i).2.2.1.symm ▸ (o.of_all (.head _) e he).zero,
      ⟨[], fun _ m => List.mem_append_left _ (List.mem_append_right _ m)⟩, fun k hk j hj key m => (capped_holds (f := two) (g := 1) (G := gaugeFine) (lines := [dense, member]) (decide_eq_true ⟨by simp [dense, member], by simp, rfl, z.1, by dsimp only; decide⟩) hW (o.of_all ?_) (r _ ?_) rfl v (by simp; omega) fun _ _ => rfl).2⟩ <;>
      rcases List.mem_pair.1 m with rfl | rfl <;> simp [ranges, halfRanges]
  have x' := (on_is "experts").trans x; have o := S.routed h0 x'; have M := loosely K (part_lives T hi h0 x' 0) fun _ => rfl
  refine ⟨(n i).2.2.2.2 ▸ leaves M u.2.2 ((n i).2.2.2.2.symm ▸ unswitch (o.2.of_all (.tail _ (.head _))) fun _ => x), (n i).2.2.2.1 ▸ zeros M u.2.1 fun e he => (n i).2.2.2.1.symm ▸ (o.1.of_all (.head _) e he).zero,
    ⟨[expert], fun _ m => by simp [ranges, h0, show _ ∈ halfRanges _ _ group from m]⟩, fun k hk j hj key m => (capped_holds (f := two) (g := live) (G := gaugeFine) (lines := [expert, group, member])
      (decide_eq_true ⟨by simp [expert, group, member], by simp, rfl, z.1, by dsimp only; decide⟩) hW (o.1.of_all ?_) (r _ ?_) rfl v (by simp; omega) fun e q => by values [live, (List.cons.inj q).1]; exact a).2⟩ <;>
    rcases List.mem_pair.1 m with rfl | rfl <;> simp [ranges, halfRanges, h0]
omit hW T h up
/-- **A live layer that passes the one-time proof is sound.** -/
theorem sound (T : family.Tidy w) (f : family.Format w) (up : family.on i w (family.lead i) = 1) (h0 : i ≠ 0) : @Sound (shape i w) _ _ (w 0) (w i) := by
  have F := (facts c T f hi up).2 h0
  obtain ⟨W, hW, rfl, h⟩ := f
  have S := shown c hW T h hi; have z := shape_ok i W.weights; have o := roots T i; have C := lines_of c t hW T h hi up h0; have P name l top := parts_of c t hW T h hi up h0 (name := name) (l := l) (top := top)
  have l0 := bounded c t hW T h (Nat.zero_le _) ((T.lead i hi).resolve_left (by omega)).2 _ (.head _); have L := bounded c t hW T h hi up; have H := headed c t hW T h hi up h0
  have tn := (T.words _ (.tail _ (.tail _ (.head _)))).1; have last := closes c t hW T h hi up (x := wordOf i "words/end") (fun _ m => by rw [bounds, if_neg h0]; exact List.mem_append_left _ (List.mem_append_right _ m)) (fun _ => val_wordOf ..) (S.words ("end", 56) (by simp [singles, h0])).1
  have v := S.words; have R₀ := S.ranges; have gm := (T.masks 0 (Nat.zero_le _) groupMask (by simp [family])).2
  have al (x : W.weights i "mask/ints/experts" [0] = 1) : W.weights 0 "live/experts" [0] = 1 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact (live_is hW T h (by decide)).trans (if_pos (T.needs i hi ("experts", expertMask) (by simp [family]) ((on_is "experts").trans x)))
  clear S; generalize shape i W.weights = Z at *
  have at0 (key us most) {l} (hl) (m : (⟨"words/" ++ key, us, 0, most, 0⟩ : Range) ∈ ranges i := by simp [ranges, h0]) : 0 ≤ W.weights i ("words/" ++ key) l := (ranges_at z R₀ _ m l hl).1
  simp only [Ints.Leaves, bounds, headRooms, singles, heads, h0, if_false, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, List.forall_mem_cons, List.forall_mem_append, String.reduceAppend] at L H v tn
  obtain ⟨-, c1, c2, oft, -, rt, -, l2, l3, l4, l5, l6, l7, l8, l9, l10, li, -⟩ := L; obtain ⟨q1, q2, k1, k2, -⟩ := H
  replace c1 := c1 _ ok_zero; replace c2 := c2 _ ok_zero; replace oft := oft _ ok_zero; replace rt := rt _ ok_zero; replace l8 := l8 _ ok_zero; replace l9 := l9 _ ok_zero; replace l10 := l10 _ ok_zero
  have md (key e) : (model key).val W e = W.weights 0 ("model/" ++ key) [0] := rfl
  values [atMost, md, overBoth, overGroups, onGroup, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, String.reduceAppend, sum_const, card_range, nsmul_eq_mul, channel_top, gA_top, hA_top, dense_top, groups_top, mul_one] at c1 c2 oft rt l8 l9 l10
  obtain ⟨-, gn, lg, -, p4, p1, p3, ie, root, p2, mi, -, cp, -, of, -⟩ := v
  have E (g) (hg : g < Z.g + 1) (k) (hk : k < Z.h + 1) := (ok_zero.update (v := gA) (Nat.le_of_lt_succ hg)).update (v := hA) (Nat.le_of_lt_succ hk)
  have parts {name l top} (p : Part (W.weights 0) (W.weights i) name l top) (g) (hg : g ≤ top) := have ⟨a, b, ⟨us, r⟩, _⟩ := P _ _ _ p; And.intro
    (curve_of_rooms rfl hW (fun q m => a q (.tail _ m)) b (fun q m => ranges_at z R₀ { q with limbs := 0 } (r (List.mem_append_right _ (List.mem_map_of_mem m)))) hg) (ranges_at z R₀ _ (r (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) _ (.cons hg .nil)).1
  have ad {name l top} (p : Part (W.weights 0) (W.weights i) name l top) : adds (W.weights i) name top * 2 ^ 22 ≤ 2 ^ 16 * ∑ g ∈ range (top + 1), W.weights i ("words/" ++ name ++ "counts") [g] * (W.weights i ("words/" ++ name ++ "curve") [g] * 7900000 + 2 ^ 22) := by
    rw [adds, sum_mul, mul_sum]
    exact sum_le_sum fun g m => by linarith [mul_le_mul_of_nonneg_left (show (W.weights i ("words/" ++ name ++ "curve") [g] * 7900000 / 2 ^ 22 + 1) * 2 ^ 22 ≤ W.weights i ("words/" ++ name ++ "curve") [g] * 7900000 + 2 ^ 22 by omega) (parts p g (Nat.le_of_lt_succ (mem_range.1 m))).2]
  refine ⟨F, o, ⟨root.1, fun t ht c hc => ?_⟩, fun n hn g hg k hk p hp c hc => ?_, fun g hg k hk => ?_, ⟨p4.1, fun g hg k hk => ?_⟩, ⟨by omega, fun g hg k hk => ⟨at0 "o" [gA, hA] (2 ^ 44 - 1) (by simp; omega), ?_⟩⟩, ⟨p1.1, by have := o.2.1.1; push_cast at l9; linarith⟩,
    (Norm.of_rooms li (roomy 0).2 (by rw [show inner.root = 44 from rfl]; exact (by decide : (0 : ℤ) ≤ 2 ^ 44 - 1).trans_eq (if_neg (by decide : "inner" ≠ "outer")).symm) (fun _ => val_wordOf ..) ⟨mi.1, le_rfl⟩ ie.1 ⟨lg.1, gn.1⟩ (Nat.succ_pos _)).1, al, fun p g hg => ⟨(parts p g hg).1, ?_, (parts p g hg).2, fun n hn j hj key m => ?_⟩, ⟨p3.1, ?_⟩,
    by obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0; exact last⟩
  · have := l0 _ ((ok_zero.update (v := position) (Nat.le_sub_one_of_lt ht)).update (v := cA) (Nat.le_of_lt_succ hc))
    simp [atMost, md] at this
    have r := pow_le_pow_left₀ (by rcases F.turns with u | u <;> simp [u, tn]) (sub_nonneg.1 rt) 2
    rcases F.turns with u | u <;> simp only [u] at r ⊢ <;> linarith only [r, this]
  · have a q m l hl := finest_gauges.line (A := 7900000) hn (C q m l hl).2 (by norm_num) (by linarith)
    simp only [List.forall_mem_cons]
    exact ⟨a (_, _) (.head _) _ (by simp; omega), a (_, _) (.tail _ (.head _)) _ (by simp; omega), a (_, _) (.tail _ (.tail _ (.head _))) _ (by simp; omega), nofun⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le of.1
    have n0 : 0 < n ∧ 0 < word (W.weights i) "words/cap" := by rw [hn] at oft; constructor <;> by_contra x <;> nlinarith only [x, oft, cp.1, Nat.cast_nonneg (α := ℤ) n, show n = 0 → (n : ℤ) = 0 from Int.natCast_eq_zero.2]
    have hL : long (W.weights 0) 13826 ^ 2 + (Z.c + 1 : ℕ) * 9770 ≤ n * 2 ^ 20 := le_of_mul_le_mul_left (by rw [hn] at oft; linarith) n0.2
    have r (key hs b e) : (rest i ⟨key, hs, pA, cA, channel, b, 1, 1⟩).val W e = (Heads.rest i ⟨key, hs, pA, cA, channel, b, n, 1⟩).val W e := by
      simp only [rest, Heads.rest, Heads.reach, Heads.root, Ex.val_sub, Ex.val_add, Ex.val_mul, val_wordOf, hn, Ex.val_num, Ex.val_one]; push_cast; ring
    simp only [atMost, Ex.val_sub, r] at q1 q2 k1 k2
    have a := Heads.of_rooms (Q := ⟨"q", [gA, hA], pA, cA, channel, false, n, 1⟩) hW (List.forall_mem_cons.2 ⟨by simpa only [atMost, Ex.val_sub, Heads.reach] using q1, List.forall_mem_singleton.2 (by simpa only [atMost, Ex.val_sub, Heads.reach] using q2)⟩) (E g hg k hk) rfl rfl rfl (by simp) (fun _ _ _ _ => rfl) hL n0.1 fun a _ b _ j m c m' => by
      simpa using ((C _ (.head _) [g, k, a, b] (by simp; omega)).1 j m c m').1
    have b := Heads.of_rooms (Q := ⟨"k", [hA], pA, cA, channel, true, n, 1⟩) hW (List.forall_mem_cons.2 ⟨by simpa only [atMost, Ex.val_sub, Heads.reach] using k1, List.forall_mem_singleton.2 (by simpa only [atMost, Ex.val_sub, Heads.reach] using k2)⟩) (E g hg k hk) rfl rfl rfl (by simp) (fun _ _ _ _ => rfl) hL n0.1 fun a _ b _ j m c m' => by
      simpa using ((C _ (.tail _ (.head _)) [k, a, b] (by simp; omega)).1 j m c m').1
    simp only [List.map_cons, List.map_nil, update_self, update_other (u := gA) (v := hA) (by simp), String.reduceAppend, forall_const] at a b
    have s (c) (hc : c < 64) := And.intro (l2 _ ((E g hg k hk).update (v := cA) (Nat.le_of_lt_succ hc))) (l4 _ ((E g hg k hk).update (v := cA) (Nat.le_of_lt_succ hc)))
    replace l3 := l3 _ (E g hg k hk); replace l5 := l5 _ (E g hg k hk)
    simp [atMost, Heads.reach] at s l3 l5
    exact ⟨b.1, List.forall_mem_cons.2 ⟨⟨fun c hc => ⟨at0 "q" [gA, hA, cA] 65535 (by simp; omega), (s c hc).1⟩, at0 "q_reach" [gA, hA] (2 ^ 40 - 1) (by simp; omega), by simp; linarith, a.2⟩,
      List.forall_mem_singleton.2 ⟨fun c hc => ⟨at0 "k" [hA, cA] 65535 (by simp; omega), (s c hc).2⟩, at0 "k_reach" [hA] (2 ^ 40 - 1) (by simp; omega), by simp; linarith, b.2⟩⟩⟩
  · have := l6 _ (E g hg k hk); simp [atMost] at this; linarith
  · have a := l7 _ (E g hg k hk); simp [atMost] at a; rcases Reach.is with ⟨-, -, p⟩ | ⟨-, -, p⟩ <;> rw [p] at a ⊢ <;> omega
  · obtain ⟨a, b, ⟨_, r⟩, -⟩ := P _ _ _ p
    have e := ok_zero.update (v := ⟨_, 16⟩) hg
    have a := a _ (.head _) _ e; have b := b _ (.tail _ (.tail _ (.head _))) _ e; have := (ranges_at z R₀ _ (r (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) _ (.cons hg .nil)).1
    values [atMost, onGroup] at a b this ⊢
    by_contra x; nlinarith only [a, b, this, x]
  · simpa only [line, List.append_assoc, List.cons_append, List.nil_append] using fine_gauges.line (A := 7900000) hn ((P _ _ _ p).2.2.2 g hg j hj key m) (by norm_num) (by linarith)
  · have a := mul_le_mul_of_nonneg_left (ad (.inl ⟨rfl, rfl, rfl⟩)) o.2.1.1
    simp only [String.reduceAppend] at a
    rcases F.kind with ⟨-, k⟩ | ⟨-, k⟩
    · have := mul_nonneg o.2.1.1 (sum_nonneg (s := range (127 + 1)) fun g m => have m := Nat.le_of_lt_succ (mem_range.1 m); mul_nonneg (show 0 ≤ W.weights 0 "mask/routed0*" [g] from (gm g m).symm ▸ by split_ifs <;> decide)
        (mul_nonneg (R₀ ⟨"words/routed_counts", [@group rooms], 0, 2 ^ 22 - 1, 0⟩ (by simp [ranges, halfRanges, h0]) _ (.cons m .nil)).1
        (add_nonneg (mul_nonneg (R₀ ⟨"words/routed_curve", [@group rooms], 0, 2 ^ 24 - 1, 0⟩ (by simp [ranges, halfRanges, curveRanges, h0]) _ (.cons m .nil)).1 (show (0 : ℤ) ≤ 7900000 by decide)) (two_pow_pos 22).le)))
      rw [k]; linarith
    have b := mul_le_mul_of_nonneg_left (ad (.inr ⟨k, rfl, rfl, 0, by decide, al k, rfl⟩)) o.2.1.1
    rw [sum_congr (s₁ := range (127 + 1)) rfl fun g m => by rw [F.runs k g (mem_range.1 m), ite_mul, one_mul, zero_mul], ← sum_filter, show filter (· < Z.r + 1) (range (127 + 1)) = range (Z.r + 1) by have := z.2.2.2.2; ext; simp; omega] at l10
    simp only [String.reduceAppend] at b
    rw [k]; linarith
theorem floored (T : family.Tidy w) (f : family.Format w) (up : family.on i w (family.lead i) = 1) (h0 : i ≠ 0) (long : Reach.long) : ∀ g < (shape i w).g + 1, ∀ k < (shape i w).h + 1, 18 * 8192 * crest ≤ w i "words/o" [g, k] := fun g hg k hk => by
  obtain ⟨W, hW, rfl, h⟩ := f
  have L := bounded c t hW T h hi up; generalize shape i W.weights = Z at *
  have := L (atMost "floor" [gA, hA] (.num (18 * 8192 * crest)) (weight i "words/o" (each [gA, hA])) 49) (by simp [bounds, h0, floors, long]) _ ((ok_zero.update (v := gA) (Nat.le_of_lt_succ hg)).update (v := hA) (Nat.le_of_lt_succ hk))
  simp [atMost] at this; linarith
end
/-- The input of the norm that ends layer i. -/
def last (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, t => u t
  | i + 1, t => let _ := shape (i + 1) w; ending (w 0) (w (i + 1)) (middle (w 0) (w (i + 1)) (rows w u i) t)
theorem rows_eq (w u i t) : rows w u i t = (@outer (shape i w) i).row (w i) (last w u i t) := by cases i <;> rfl
variable [Dial.Sound] (T : family.Tidy w) (f : family.Format w) {n} (deep : family.Deep w n)
include c t T f deep
theorem good (hi : i ≤ n) : let _ := shape i w; ∃ L, Closes (w i) i L ∧ ∀ u, (∀ t c, |u t c| ≤ (Menu.most : ℤ)) → ∀ t < 32 * Reach.spans, ∑ c ∈ range (Shape.c + 1), last w u i t c ^ 2 ≤ L ^ 2 ∧ Good (w 0) (rows w u i t) := by
  intro Z
  suffices k : ∃ L, _ ∧ ∀ u, (∀ t c, |u t c| ≤ (Menu.most : ℤ)) → ∀ t < 32 * Reach.spans, ∑ c ∈ range (Shape.c + 1), last w u i t c ^ 2 ≤ L ^ 2 from k.imp fun L k => ⟨k.1, fun u hu t ht => ⟨k.2 u hu t ht, rows_eq .. ▸ (Closes.fits k.1 (roots T i) (k.2 u hu t ht)).2.2⟩⟩
  have up := (deep.2 i (hi.trans deep.1)).trans (if_pos hi)
  induction i with
  | zero =>
    obtain ⟨W, hW, rfl, h⟩ := f; have o := (roots T 0).2.1
    exact ⟨_, closes c t hW T h (Nat.zero_le _) up (List.subset_cons_self ..) (fun _ => mul_comm ..) (mul_nonneg o.1 (by decide)), fun u hu t _ => entries_short (fun c _ => hu t c) o.2⟩
  | succ i ih =>
    have S := sound c t (hi.trans deep.1) T f up i.succ_ne_zero
    obtain ⟨L, k⟩ := ih (by omega) ((deep.2 i (by have := deep.1; omega)).trans (if_pos (by omega)))
    exact ⟨_, S.outer, fun u hu t ht => S.ending (S.middle (rows_eq .. ▸ (@Closes.fits (shape i w) _ _ _ _ _ _ _ k.1 (roots T i) (k.2 u hu t ht)).2.2) ht)⟩
/-- Codes have their bits, and the head's input is short. -/
theorem ranged {u : ℕ → ℕ → ℤ} (hu : ∀ t c, |u t c| ≤ (Menu.most : ℤ)) {r} (hr : r < 32 * Reach.spans) : (∀ i ≤ n, ∀ c < Menu.width w, 0 ≤ family.code w u i r c ∧ family.code w u i r c < 2 ^ 14) ∧
    4096 * (family.head.map fun f => ∑ c ∈ range (Menu.width w), f.of (family.code w u n r c) ^ 2).sum ≤ family.squares.val (ofWeights w) fun _ => 0 := by
  have a i c : 0 ≤ (rows w u i r).code c ∧ (rows w u i r).code c < 2 ^ 14 := rows_eq .. ▸ Norm.code_range (@roomy (shape i w) _ _ i).1 c
  have b := ((good c t T f deep le_rfl).choose_spec.2 u hu r hr).2.2.2.1; have o := (roots T 0).2.1.1
  have p {x : ℤ} (h : 0 ≤ x ∧ x < 2 ^ 14) : Menu.Form.of (-2049, 0 :: 1 :: (List.range 12).map (2 ^ ·)) x = (sixteenths x + 3) / 8 := by
    simp only [Menu.Form.of, weigh, weigh_range, zero_add, Nat.reduceAdd, ← bit_div x 2]
    have := spell_bit (x / 2 ^ 2) 12; simp only [spell, zero_add] at this
    rw [this, bit, bit, sixteenths]; omega
  refine ⟨fun i _ c _ => a i c, ?_⟩
  rw [show (shape n w).c + 1 = Menu.width w from Nat.sub_add_cancel T.width.2] at b
  simp only [family, List.map_cons, List.map_nil, List.sum_singleton, p (a ..)]
  change _ ≤ 4096 * (across (w 0) + 27649) * (across (w 0) + 27649)
  linarith
end KL.Sized
