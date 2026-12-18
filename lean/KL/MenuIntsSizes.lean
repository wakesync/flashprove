-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuIntsSizes.lean: the integer family's rules on the rooms are those at a model's sizes, and what its format gives. -/
import KL.MenuIntsBody
import KL.MenuIntsForced
set_option linter.unusedSectionVars false
namespace KL.Spec
variable {s : Var → Var}
theorem Ex.to_add (a b : Ex) : (a + b).to s = a.to s + b.to s := rfl
theorem Ex.to_sub (a b : Ex) : (a - b).to s = a.to s - b.to s := rfl
theorem Ex.to_mul (a b : Ex) : (a * b).to s = a.to s * b.to s := rfl
theorem Ex.to_upTo (n f) : (Ex.upTo n f).to s = .upTo n fun k => (f k).to s := by unfold upTo total; induction List.range n <;> simp_all [Ex.to]
theorem Cell.to_form (t : Cell) : ∀ l f, (t.form f l).to s = (t.to s).form f l | [], _ => rfl | _ :: l, _ => congrArg (_ + ·) (to_form t l _)
theorem Rules.to_all (l) : (Rules.all l).to s = .all (l.map (.to s)) := by simp [Rules.all, Rules.to, List.map_flatMap, List.flatMap_map]
theorem cells_to (c : Ints.Cells) (G t) : (c.argument G t).to s = c.argument G (t.to s) ∧ (c.stepOf G t).to s = c.stepOf G (t.to s) ∧ (c.factorOf G t).to s = c.factorOf G (t.to s) ∧ (c.rules G t).map (.to s) = c.rules G (t.to s) := by
  simp only [Ints.Cells.argument, Ints.Cells.stepOf, Ints.Cells.factorOf, Ints.Cells.rules, Cell.number, List.map_cons, List.map_map, Function.comp_def, Ex.to_add, Ex.to_sub, Ex.to_mul, Ex.to_upTo, Cell.to_form, apply_ite (Ex.to s)]
  exact ⟨rfl, trivial, rfl, rfl⟩
end KL.Spec
namespace KL.Sized
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Llama (Dial pA cA member position)
open Menu (Mask wide layers)
variable [Reach] [Dial] {B : Batch} {i : ℕ} {W : World} {w : Tensors} {D : Data}

def Shape.top (Z : Shape) (x name : ℕ) : ℕ := if name = 6 then Z.c else if name = 11 then Z.g else if name = 12 then Z.h else x
/-- Cutting the axes gives the rules at these sizes. -/
def Natural (B : Batch) : Prop := ∀ (Z : Shape) i, let s ms x := (under ms 0).sized (Z.top x)
  ((@tables rooms _ _ B i).map (·.to (s (whole i) Z.n)) = tables B i ∧ (@layer rooms _ _ B i).to (s (whole i) Z.n) = layer B i) ∧ ((@inner rooms).inner B i none).to (s [wide] 0) = inner.inner B i none ∧
    (@routedInner rooms B i).to (s part Z.r) = routedInner B i ∧ (@routedTable rooms B i).to (s part Z.r) = routedTable B i ∧ (@routing rooms B i).to (s part Z.r) = routing B i
theorem natural {R d} (h : @Menu.seats B R) : @Natural R d B := fun Z i => by
  replace h : B.spans = 32 ∨ B.spans = 128 ∨ B.spans = 256 := h.imp_right (·.2)
  obtain ⟨_ | c⟩ := d
  · obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> obtain _ | _ | i := i <;> refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> computes
  let _ : Dial := ⟨c⟩
  have k (i) : let s := (under (whole (i + 1)) 0).sized (Z.top Z.n); (@scores rooms _ _ B (i + 1)).to s = scores B (i + 1) ∧ (@attends rooms _ _ B (i + 1)).to s = attends B (i + 1) := by
    simp only [scores, attends, show Dial.cells = some c from rfl, Option.elim, Ten.Soft.attention, Ten.Soft.scores, Ten.Soft.argument, Ten.Soft.entry, Ten.Soft.stepOf, Ten.Soft.factorOf, Ten.Soft.marked, show ∀ n, (Llama.soft c n).cells = some c from fun _ => rfl,
      tab, Tab.to, Rules.to_all, List.map_cons]
    simp only [Rules.to, List.map_cons, Ex.to_sub, cells_to]
    generalize Ten.Soft.direct _ = b
    obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> cases i <;> cases b <;> constructor <;> computes
  obtain _ | i := i
  · obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> computes
  simp only [tables, layer, i.succ_ne_zero, if_false, Rules.to_all, List.map_cons, k i]
  generalize scores B _ = x, attends B _ = y
  obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> cases i <;> refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> computes
theorem natural_once (Z : Shape) (i) : let s ms x := (under ms 0).sized (Z.top x)
    (switched i (awake i) (@bounds _ _ i rooms)).to (s (whole i) Z.n) = switched i (awake i) (bounds i) ∧ (@blockOnce (i + 1) rooms).to (s (whole (i + 1)) Z.n) = blockOnce (i + 1) ∧
      (@routedOnce i rooms).to (s part Z.r) = routedOnce i ∧ (@routedBounds i rooms).to (s part Z.r) = routedBounds i := by
  rename_i R d; obtain ⟨_ | _⟩ := R <;> obtain ⟨_ | _⟩ := d <;> cases i <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> computes
theorem lives {ms g n} (h : ∀ m ∈ ms, (m.Runs W.weights ∧ 0 < m.live W.weights) ∧ n m.axis.name = m.live W.weights - 1) : (under ms g).Lives n W := List.forall_mem_map.2 fun m k => by
  obtain ⟨⟨r, p⟩, e⟩ := h m k
  have : m.live W.weights ≤ m.axis.top + 1 := (card_filter_le ..).trans_eq (card_range _)
  exact ⟨by simp only [e]; omega, fun j hj => (r.2 j hj).trans (if_congr (by simp only [e]; omega) rfl rfl)⟩
theorem shape_ok (i w) : (shape i w).ok := by
  have (m : Mask) : m.live w - 1 < m.axis.top + 1 := by have : m.live w ≤ m.axis.top + 1 := (card_filter_le ..).trans_eq (card_range _); omega
  exact ⟨this wide, this queryMask, this headMask, this (denseMask i), this groupMask⟩
attribute [local irreducible] Mask.live
variable [Menu.Depth]
theorem on_is (key) : family.on i w key = w i ("mask/ints/" ++ key) [0] := by simp only [Menu.Family.on, Menu.Family.key, family, String.reduceAppend]
theorem val_switch (key e) : (switch i key).val W e = family.on i W.weights key := by rw [on_is]; rfl
theorem val_awake (e) : (awake i).val W e = family.on i W.weights (family.lead i) := val_switch ..
section
variable (T : family.Tidy W.weights) (hi : i ≤ layers)
include T hi
theorem whole_lives (up : family.on i W.weights (family.lead i) = 1) (g) : (under (whole i) g).Lives ((shape i W.weights).top (shape i W.weights).n) W := lives fun m k => by
  obtain _ | i := i
  · obtain rfl := List.mem_singleton.1 k; exact ⟨T.width, rfl⟩
  have p := T.needs i hi ("block", m) (List.mem_append_left _ (List.mem_map_of_mem k)) up
  have a := T.masks 0 (Nat.zero_le _); have b := T.masks _ hi
  simp only [whole, family, Nat.succ_ne_zero, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at k a b
  rcases k with rfl | rfl | rfl | rfl; exacts [⟨T.width, rfl⟩, ⟨⟨a.1, p⟩, rfl⟩, ⟨⟨a.2.1, p⟩, rfl⟩, ⟨⟨b, p⟩, rfl⟩]
theorem part_lives (h0 : i ≠ 0) (up : family.on i W.weights "experts" = 1) (g) : (under part g).Lives ((shape i W.weights).top (shape i W.weights).r) W := lives <| by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact List.forall_mem_cons.2 ⟨⟨T.width, rfl⟩, List.forall_mem_singleton.2 ⟨⟨T.masks 0 (Nat.zero_le _) _ (by simp [family]), T.needs i hi ("experts", groupMask) (by simp [family]) up⟩, rfl⟩⟩
theorem kind (h0 : i ≠ 0) : let on' := family.on i W.weights; on' "block" = on' "plain" + on' "experts" ∧ (on' "plain" = 0 ∨ on' "plain" = 1) ∧ (on' "experts" = 0 ∨ on' "experts" = 1) ∧ (on' "block" = 0 ∨ on' "block" = 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have := T.parts i hi _ (.head _)
  exact ⟨by simpa using this.1, this.2 _ (.head _), this.2 _ (.tail _ (.head _)), (T.lead _ hi).imp_right And.left⟩
end
theorem told_word {q} (hW : Based D W) (h : (told i q).Hold W) (n : q.2 ≤ 96) : 0 ≤ word (W.weights i) ("words/" ++ q.1) ∧ word (W.weights i) ("words/" ++ q.1) < 2 ^ q.2 := by
  have key {x : ℤ} {a} (z : ∀ e, Ok e → prime ∣ (weight i ("words/" ++ q.1) (each [eight]) - is eight 0 * a).val W e) (v : ∀ e, a.val W e = x) (b : 0 ≤ x ∧ x < 2 ^ q.2) : word (W.weights i) ("words/" ++ q.1) = x := by
    have := two_pow_le (m := 96) n
    rw [word, sum_congr rfl (g := fun k => if k = 0 then x else 0) fun k m => ?_]; · simp
    have z := z _ (ok_zero.update (v := eight) (Nat.le_of_lt_succ (mem_range.1 m)))
    values [v, ite_mul, one_mul, zero_mul] at z
    exact eq_of_small z (hW.small ..) (by split_ifs <;> rw [abs_le] <;> omega)
  unfold told at h; dsimp only at h; split_ifs at h with c
  · have r := (h _ ok_zero).within _ (.head _)
    have b := And.intro r.1 (Int.lt_of_le_sub_one r.2)
    rwa [key (fun e he => (h e he).zero _ (.head _)) (fun _ => rfl) b]
  have r := (h _ ok_zero).within _ (.head _); have r' := (h _ ok_zero).within _ (.tail _ (.head _))
  have p : (2 : ℤ) ^ q.2 = 2 ^ 48 * 2 ^ (q.2 - 48) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have b := And.intro (add_nonneg r.1 (mul_nonneg (by norm_num : (0 : ℤ) ≤ 2 ^ 48) r'.1)) ((add_le_add r.2 (mul_le_mul_of_nonneg_left r'.2 (by norm_num : (0 : ℤ) ≤ 2 ^ 48))).trans_lt (show _ < 2 ^ q.2 by dsimp only; omega))
  rwa [key (fun e he => (h e he).zero _ (.head _)) (fun _ => rfl) b]
theorem ranges_ok : ∀ r ∈ @ranges _ i rooms, r.ok := by
  rename_i R _ _; obtain ⟨_ | _⟩ := R <;> cases i <;> exact List.all_eq_true.1 (by computes)
theorem short_of {name} {g : Var} {x} (hg : g.name = 16) (h : (Room.rules i { siluRoom i name g with a := x * (siluRoom i name g).a }).Hold W) (up : ∀ e, x.val W e = 1)
    (h1 : ∀ k ≤ g.top, ∀ f < 3, ∀ p < 43, |W.weights i ("words/" ++ name ++ "silu") [k, f, p]| ≤ 2 ^ 24) : Llama.Short (W.weights i) name g.top := fun k hk f hf => by
  have b := abs_le.1 (abs_sum_le fun p m => abs_mul_le (h1 k hk f hf p m) (h1 k hk f hf p m))
  have z := room_nonneg h (by simp [siluRoom, hg]) (by simp [siluRoom]) ((ok_zero.update hk).update (v := three) (i := f) (by simp; omega))
  simp [siluRoom, hg, up, abs_le] at z b
  simp only [sq]
  interval_cases f <;> simp at z ⊢ <;> omega
theorem half_of [Z : Shape] (z : Z.ok) {w : Layer} {name under l top} {g : Var} (h : ∀ r ∈ @halfRanges rooms name under g, r.Holds w) (t : top ≤ g.top) (s : Llama.Short w name top) (hl : List.Forall₂ (· ≤ ·) l (tops under)) : Half w name top l := by
  simp only [halfRanges, List.cons_append, List.forall_mem_cons] at h
  have app {k : List ℕ} {vs} (m : List.Forall₂ (· ≤ ·) k (tops vs)) : List.Forall₂ (· ≤ ·) (l ++ k) (tops (under ++ vs)) := by rw [tops, List.map_append]; exact List.rel_append hl m
  have := z.1
  exact ⟨fun g _ j _ f _ c _ => h.1.abs (app (by simp; omega)) (by simp), fun g _ j _ f _ c _ => h.2.1.abs (app (by simp; omega)) (by simp),
    fun c _ g _ j _ => h.2.2.1.abs (app (by simp; omega)) (by simp), fun g m => h.2.2.2.2.1 [g] (.cons (m.trans t) .nil), fun g m => h.2.2.2.2.2.1.abs (.cons (m.trans t) .nil) (by simp), s⟩
/-- The one-time rules of a layer, apart. -/
structure Shown (W : World) (i : ℕ) : Prop where
  words : ∀ q ∈ singles i, 0 ≤ word (W.weights i) ("words/" ++ q.1) ∧ word (W.weights i) ("words/" ++ q.1) < 2 ^ q.2
  ranges : ∀ r ∈ @ranges _ i rooms, r.Holds (W.weights i)
  bounds : family.on i W.weights (family.lead i) = 1 → (switched i (awake i) (@bounds _ _ i (shape i W.weights))).Hold W ∧ (i ≠ 0 → (@blockOnce i (shape i W.weights)).Hold W)
  routed : i ≠ 0 → family.on i W.weights "experts" = 1 → (@routedOnce i (shape i W.weights)).Hold W ∧ (@routedBounds i (shape i W.weights)).Hold W
theorem shown (c : fits B) (hW : Based D W) (T : family.Tidy W.weights) (h : once.Hold W) (hi : i ≤ layers) : Shown W i := by
  have m := List.mem_range.2 (Nat.lt_succ_of_le hi)
  replace h := h.of_all (.tail _ (List.mem_map_of_mem m))
  have c q k := And.intro (List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 c i m)).2 q k) (h.of_all (List.mem_append_right _ (List.mem_map_of_mem k)))
  have n := natural_once (shape i W.weights)
  refine ⟨fun q k => told_word hW (h.of_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem k)))) (by revert q; unfold singles; split_ifs <;> decide),
    fun r k => Range.holds (ranges_ok r k) hW (h.of_all (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem k)))), fun up => ⟨?_, fun h0 => ?_⟩, fun h0 up => ?_⟩
  · exact (n i).1 ▸ Masks.hold (whole_lives T hi up 1) (fun _ _ => rfl) (c _ (.head _)).1 (c _ (.head _)).2
  all_goals obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  · have := c _ (.tail _ (.head _)); exact (n i).2.1 ▸ Masks.hold (whole_lives T hi up _) (fun _ _ => (val_awake _).trans up) this.1 this.2
  have a := c _ (.tail _ (.tail _ (.head _))); have b := c _ (.tail _ (.tail _ (.tail _ (.head _))))
  exact ⟨(n _).2.2.1 ▸ Masks.hold (part_lives T hi h0 up _) (fun _ _ => (val_switch ..).trans up) a.1 a.2, (n _).2.2.2 ▸ Masks.hold (part_lives T hi h0 up 1) (fun _ _ => rfl) b.1 b.2⟩
theorem live_is (hW : Based D W) (T : family.Tidy W.weights) (h : once.Hold W) {k} (hk : k < 512) : W.weights 0 "live/experts" [k] = if k % 64 < expertMask.live W.weights then 1 else 0 := by
  have z := (h.of_all (.head _) _ ((ok_zero.update (v := anyCard) (i := k / 64) (by simp; omega)).update (v := ofCard) (i := k % 64) (by simp; omega))).zero _ (.head _)
  have r : W _ _ = _ := (T.masks 0 (Nat.zero_le _) expertMask (by simp [family])).2 (k % 64) (by simp [expertMask]; omega)
  simp only [Ex.val_sub, val_weight, Mask.on, Ex.val_leaf, vals_cons, vals_nil, val_two, Ix.val_one, show expertMask.axis = ofCard from rfl, update_self, update_other (show anyCard.name ≠ ofCard.name by simp), ofCard_top, Nat.div_add_mod] at z
  exact eq_of_small (r ▸ z) (hW.small ..) (by split_ifs <;> norm_num)
theorem facts (c : fits B) (T : family.Tidy w) (f : family.Format w) (hi : i ≤ layers) (up : family.on i w (family.lead i) = 1) : let _ := shape i w
    ((outer i).Words (w i) ∧ |word (w i) "words/gain"| ≤ 2 ^ 47) ∧ (i ≠ 0 → Facts (w 0) (w i)) := by
  obtain ⟨W, hW, rfl, h⟩ := f
  have S := shown c hW T h hi; have S₀ := (shown c hW T h (Nat.zero_le _)).ranges; have ok := shape_ok i W.weights
  intro Z
  have e := S.words _ (.head _); have g := S.words _ (.tail _ (.head _))
  refine ⟨⟨⟨by cases i <;> exact ⟨e.1, e.2.le.trans (by norm_num)⟩, by cases i <;> exact nofun⟩, abs_le.2 ⟨le_trans (by norm_num) g.1, g.2.le.trans (by norm_num)⟩⟩, fun h0 => ?_⟩
  obtain ⟨v, r, b, x⟩ := S
  obtain ⟨b, o⟩ := b up; replace o := o h0; replace x := x h0
  have k := kind T hi h0; have aw e := (val_awake e).trans up
  rw [Menu.Family.lead, if_neg h0] at up
  have fst (r) (m : r ∈ firsts) := Range.holds (r := r) (by revert r; simp [firsts, Range.ok, hA, pA, cA]) hW (o.of_all (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))))))
  simp only [ranges, singles, firsts, h0, if_false, if_true, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append, String.reduceAppend] at v r S₀ fst
  obtain ⟨q, k₁, v₁, o₁, sq, sk, so, rt, -, -, -, -, plain, routed⟩ := r
  obtain ⟨z1, z2, z3, z4, z5⟩ := id ok
  have sh {name us} {g g' : Var} (h : ∀ r ∈ @halfRanges rooms name us g', r.Holds (W.weights i)) (t : g.top ≤ g'.top) (k) (hk : k ≤ g.top) (f) (_ : f < 3) (p) (_ : p < 43) :=
    (h _ (.tail _ (.tail _ (.tail _ (.head _))))).abs (l := [k, f, p]) (by simp; omega) (A := 2 ^ 24) (by simp)
  refine ⟨ok, fun _ _ _ _ _ _ _ _ _ _ _ _ => q.abs (by simp; omega) (by simp), ?_, fun _ _ _ _ _ _ _ _ _ _ => o₁.abs (by simp; omega) (by simp),
    fun _ _ _ _ => ⟨S₀.1.abs (by simp; omega) (by simp), S₀.2.1.abs (by simp; omega) (by simp)⟩, by omega, fun _ _ _ _ _ _ => sq.abs (by simp; omega) (by simp),
    fun _ _ _ _ => sk.abs (by simp; omega) (by simp), fun _ _ _ _ => so.abs (by simp; omega) (by simp), abs_le.2 (by omega), abs_le.2 (by omega), abs_le.2 (by omega),
    ⟨⟨v.2.2.2.2.2.2.2.1.1, v.2.2.2.2.2.2.2.1.2.le.trans (by norm_num)⟩, nofun⟩,
    half_of ok plain (Nat.le_of_lt_succ z4) (short_of (g := dense) rfl (b.of_all (List.mem_map_of_mem (by simp [bounds, h0]))) aw (sh plain (Nat.le_of_lt_succ z4))) .nil,
    by simp only [on_is, show family.whole = "block" from rfl, String.reduceAppend] at k up; omega,
    fun k hk => by simp only [live_is hW T h hk]; split_ifs <;> simp, fun u g hg => ?_, fun u e he => ⟨fun _ _ => rt.abs (by simp; omega) (by simp),
      half_of ok routed (Nat.le_of_lt_succ z5) (short_of (g := group) rfl (((x u).2.of_all (.head _)).of_all (.head _)) aw (sh routed (Nat.le_of_lt_succ z5))) (by simp; omega)⟩⟩
  · simp only [List.forall_mem_cons, String.reduceAppend]
    exact ⟨fun _ _ _ _ _ _ => ⟨fst.1.abs (by simp; omega) (by simp), fun _ _ _ _ => k₁.abs (by simp; omega) (by simp)⟩,
      fun _ _ _ _ _ _ => ⟨fst.2.1.abs (by simp; omega) (by simp), fun _ _ _ _ => v₁.abs (by simp; omega) (by simp)⟩, by simp⟩
  · exact ((part_lives T hi h0 u 0 _ (.tail _ (.head _))).2 g (Nat.le_of_lt_succ hg)).trans (if_congr Nat.lt_succ_iff.symm rfl rfl)

/-! ## Batches -/
theorem kinds_fit (c : fits B) (hi : i ≤ layers) : ∀ q ∈ kinds B i, q.1.takes q.2.2 ∧ ∀ t ∈ q.2.1, q.1.under t ∧ ∀ m ∈ t.cell.table :: t.inner, m.kind = .cell := fun q k =>
  (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 c i (List.mem_range.2 (Nat.lt_succ_of_le hi)))).1 q k)).imp_right fun a t m => of_decide_eq_true (List.all_eq_true.1 a t m)
theorem wide_lives (T : family.Tidy W.weights) (g) : (under [wide] g).Lives ((shape i W.weights).top 0) W := lives (List.forall_mem_singleton.2 ⟨T.width, rfl⟩)
theorem opened_rules (c : fits B) (n : Natural B) (T : family.Tidy W.weights) (hi : i ≤ layers) (up : family.on i W.weights (family.lead i) = 1) (h : (family.rules B i).Hold W) : let _ := shape i W.weights
    (layer B i).Hold W ∧ (i ≠ 0 → (W.weights i "mask/ints/plain" [0] = 1 → (inner.inner B i none).own.Hold W) ∧ (W.weights i "mask/ints/experts" [0] = 1 → (routing B i).Hold W)) := by
  have c q k := And.intro (kinds_fit c hi q k).1 ((h.of_all (List.mem_map_of_mem k)).of_all (.head _))
  replace n := n (shape i W.weights) i
  refine ⟨n.1.2 ▸ Masks.hold (whole_lives T hi up _) (fun _ _ => (val_awake _).trans up) (c _ (.head _)).1 (c _ (.head _)).2, fun h0 => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have a := c _ (.tail _ (.head _)); have b := c _ (.tail _ (.tail _ (.head _)))
  exact ⟨fun u => n.2.1 ▸ Masks.hold (wide_lives T (switch _ "plain")) (fun _ _ => u) a.1 a.2, fun u => n.2.2.2.2 ▸ Masks.hold (part_lives T hi h0 ((on_is _).trans u) (switch _ "experts")) (fun _ _ => u) b.1 b.2⟩
theorem streamed (T : family.Tidy W.weights) (S : family.Streamed B W) (hi : i ≤ layers) (j) {e} (he : Ok e) : let _ := shape j W.weights; let t := (outer i).stream B i
    Bits (t.bits W e) 14 ∧ ((outer i).x B i).val W e = sixteenths (spell (t.bits W e) 0 14) ∧ (held i "stream/features" (tok B [three, channel])).val W e = codeFinest.feature (spell (t.bits W e) 0 14 / 8) (e three) := by
  intro Z t
  have c : e channel ≤ wide.live W.weights - 1 := he channel
  have := T.width.2; have := (shape_ok j W.weights).1
  have k := S i hi _ (he.update (v := Menu.channel) (i := e channel) (Nat.le_of_lt_succ (c.trans_lt this)))
  have b : (Menu.stream B i).bits W (update e Menu.channel (e channel)) = t.bits W e := by ext; simp [Cell.bits, Menu.stream, t, Norm.stream, cell]; rfl
  simp only [b, update_self, if_pos (show e channel < Menu.width W.weights by unfold Menu.width at *; omega), update_other (show three.name ≠ Menu.channel.name by simp)] at k
  refine ⟨k.1, Eq.trans (by simp [Menu.x, Norm.x]; rfl) (k.2.1.trans ?_), Eq.trans (by simp [Menu.features]) (k.2.2.trans ?_)⟩
  · rw [Menu.Form.of, family, weigh_range, sum_congr rfl fun j m => by rw [zero_add, ← k.1.bit_spell (mem_range.1 m), pow_succ', mul_assoc], ← mul_sum, sixteenths, spell]; ring
  · have : e three < 3 := Nat.lt_succ_of_le (he three)
    have p (x : ℤ) (cs) : weigh (bit x) 0 ([0, 0, 0] ++ cs) = weigh (bit (x / 8)) 0 cs := by
      simp only [List.cons_append, List.nil_append, weigh, zero_mul, zero_add]; exact weigh_congr _ fun k _ => by rw [zero_add, ← bit_div]; rfl
    generalize e three = f at *; interval_cases f <;> exact congrArg (_ + ·) (p ..)
theorem closed [Shape] (h : (closing B i).Hold W) (x : ∀ e, Ok e → Bits (((outer i).stream B i).bits W e) 14 ∧ ((outer i).x B i).val W e = sixteenths (spell (((outer i).stream B i).bits W e) 0 14)) :
    ((outer i).outer B i (source i)).Hold W := fun e he => by
  refine ⟨fun a m => ?_, fun q m => ?_, (h e he).within⟩
  · obtain ⟨j, k⟩ := List.getElem?_of_mem m
    by_cases c : j = 10; swap; · exact (h e he).zero a (List.mem_eraseIdx_iff_getElem?.2 ⟨j, c, k⟩)
    obtain rfl : (outer i).x B i - (2 * ((outer i).stream B i).number 0 14 - pow2 14 - 7) = a := by subst c; cases i <;> exact Option.some.inj k
    simp [(x e he).2, sixteenths]
  · rw [← List.take_append_drop 3 (Rules.bits _)] at m
    exact (List.mem_append.1 m).elim ((h e he).bits q) fun m => List.mem_singleton.1 m ▸ (x e he).1
variable [Dial.Sound] [Halved B]
theorem tables_one [Z : Shape] (z : Z.ok) (F : i ≠ 0 → Facts (w 0) (w i)) : ∀ x ∈ tables B i, x.One D (· = w) := by
  letI := folded B
  refine List.forall_mem_cons.2 ⟨Norm.rest_one (of_decide_eq_true (norms_ok z i).1).1 (by cases i <;> simp [source, outer, Llama.outer]), fun x m => ?_⟩
  split_ifs at m with h0; · cases m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact queries_one (by have := Llama.turn_is; omega) (Llama.apart (by simp [turned, queries, tab, cell, wordOf]))
  · exact keys_one (by have := Llama.turn_is; omega) (Llama.apart (by simp [turned, openedOf, sumsOf, keys, tab, cell, wordOf]))
  · rcases c : Dial.cells with _ | _ <;> simp only [scores, c, Option.elim]
    exacts [scores_one (by simp [scoreOf, wordOf, triangle]), Ten.Soft.scores_one (soft_ok c _).1 (by simp [scoreOf, wordOf, triangle])]
  · exact output_one
  · exact neurons_one (.inl rfl) (by simp [plainSum, neurons, tab, cell]) fun w e he h => Ix.val_one dense ▸ h ▸ (F h0).plain.times _ (he dense)
/-- **The integer family pays its debts for soundness.** -/
theorem forced (hB : B.tiled) (c : fits B) (n : Natural B) (same : Menu.tileData B = tiles B) (all : ∀ L, B.admits L) : family.Forced B := by
  refine ⟨fun W b _ h => ⟨W, b, rfl, h⟩, fun L i hi t m => ?_, fun L W u a s k d has based T f deep h S hu e he => ?_, fun W e _ i _ z => ⟨by simp [family, spilled, apply_ite (Ex.val W · e), (val_awake e).trans z], by simp [family, spilled, (val_awake e).trans z]⟩, fun _ h => (Option.not_mem_none _ h).elim, fun _ h => (Option.not_mem_none _ h).elim⟩
  · obtain ⟨q, k, m⟩ := List.mem_flatMap.1 m
    obtain ⟨t, m', rfl⟩ := List.mem_map.1 m; replace m := m'
    refine Masks.one ((kinds_fit c hi q k).2 t m).1 ((kinds_fit c hi q k).2 t m).2 fun w ⟨T, f⟩ => ?_
    replace n := n (shape i w) i; have F := facts c T f hi; have ok := shape_ok i w; let Z := shape i w
    rcases List.mem_cons.1 k with rfl | k
    · exact (T.lead i hi).imp (fun z W x e _ => (val_awake e).trans (x ▸ z)) fun z => ⟨Z.top Z.n, fun W x => by subst x; exact ⟨whole_lives T hi z.1 _, fun e _ => (val_awake e).trans z.1⟩,
        tables_one ok (F z.1).2 _ (n.1.1 ▸ List.mem_map_of_mem m)⟩
    split_ifs at k with h0; · cases k
    have kd := kind (W := ofWeights w) T hi h0
    rw [Menu.Family.lead, if_neg h0] at F
    rcases List.mem_pair.1 k with rfl | rfl
    · obtain rfl := List.mem_singleton.1 m
      exact kd.2.1.imp (fun z W x e _ => (val_switch ..).trans (x ▸ z)) fun z => ⟨Z.top 0, fun W x => by subst x; exact ⟨wide_lives T _, fun e _ => (val_switch ..).trans z⟩,
        n.2.1.symm ▸ Norm.inner_one (of_decide_eq_true (norms_ok ok 0).2).1 rfl nofun⟩
    refine kd.2.2.1.imp (fun z W x e _ => (val_switch ..).trans (x ▸ z)) fun z => ⟨Z.top Z.r, fun W x => by subst x; exact ⟨part_lives T hi h0 z _, fun e _ => (val_switch ..).trans z⟩, ?_⟩
    rcases List.mem_pair.1 m with rfl | rfl
    · exact n.2.2.1.symm ▸ Tab.One.as (Norm.inner_one (of_decide_eq_true (norms_ok ok 0).2).1 rfl fun x m _ m' => by cases m; rw [names_form m']; simp [Llama.shares, cell]) (Equiv.injective _)
    · exact n.2.2.2.1.symm ▸ neurons_one (.inr rfl) (by simp [neurons, tab, cell]) fun _ e he h => by
        rw [Ix.val_one, h]; exact (((F (show family.on i (ofWeights w).weights "block" = 1 by omega)).2 h0).routed ((on_is _).symm.trans z) 0 (by omega)).2.times _ (he group)
  intro o v t
  have hL : Lays B L W := ⟨based.mono (List.subset_append_right ..), all L⟩
  have hW := based.mono (List.subset_append_left ..)
  obtain ⟨τ, hτ⟩ : ∃ τ, row B e = o + τ := Nat.exists_eq_add_of_le start_le
  have H : Here B a s (row B e) e := ⟨he.ok, he.card, he.slot, rfl⟩
  have := he.row; have := has.2.2
  have up (i) (hi : i ≤ d) := (deep.2 i (hi.trans deep.1)).trans (if_pos hi)
  have st (r) (hr : r ≤ τ) : B.start L a s (o + r) = o := start_between (t := row B e) (by omega) (by omega)
  have every (i) : i ≤ d → ∀ r ≤ τ, (@outer (shape i W.weights) i).Carried W i a s (o + r) (rows W.weights v i r) := by
    induction i with
    | zero =>
      refine fun hi r hr => (H.move (r := o + r) (by omega)).elim fun e H => ?_
      have F := (facts c T f (Nat.zero_le _) (up 0 hi)).1; let _ := shape 0 W.weights
      exact Norm.outer_forced (norms_ok (shape_ok ..) 0).1 hW F.1 F.2 H (closed ((opened_rules c n T (Nat.zero_le _) (up 0 hi) (h 0 (Nat.zero_le _))).1.of_all (.head _)) fun e he => (and_assoc.2 (streamed T S (Nat.zero_le _) 0 he)).1)
          fun c hc => (hu _ (by omega) c (Nat.le_of_lt_succ (hc.trans_le (shape_ok 0 _).1))).imp_right (·.trans (by decide))
    | succ i ih =>
      refine fun hi r hr => (H.move (r := o + r) (by omega)).elim fun e H => ?_
      have hi' := hi.trans deep.1; let _ := shape (i + 1) W.weights
      obtain ⟨G, F⟩ := facts c T f hi' (up _ hi); replace F := F i.succ_ne_zero
      obtain ⟨l, x⟩ := opened_rules c n T hi' (up _ hi) (h _ hi'); replace x := x i.succ_ne_zero
      have m := middle_forced hB (same ▸ hW.mono (List.subset_append_left ..)) hL F i.succ_ne_zero l H (st r hr) (fun e => (val_awake e).trans (up i (by omega)))
        (X := rows W.weights v i) (fun r m j hj c hc => (H.move (r := o + r) (by omega)).elim fun e H => by
          have H := (H.update three (i := j) (Nat.le_of_lt_succ hj)).update channel (Nat.le_of_lt_succ hc)
          have := (streamed T S (i := i) (by omega) (i + 1) H.ok).2.2
          values [Norm.stream, show (outer i).channel = channel from rfl, H.tok, update_other (show three.name ≠ channel.name by simp)] at this
          rw [(ih (by omega) r (by omega)).code c hc]; exact this) fun r m => ih (by omega) r (by omega)
      rw [layer, if_neg i.succ_ne_zero] at l
      exact Norm.outer_forced (norms_ok F.ok _).1 hW G.1 G.2 H (closed (l.of_all (.head _)) fun e he => (and_assoc.2 (streamed T S hi' _ he)).1)
        (block_forced (hW.mono (List.subset_append_right ..)) F (l.of_all (by simp)) (l.of_all (by simp)) (l.of_all (by simp)) x.1 x.2 H m)
  intro i hi
  have l := hτ ▸ every i hi τ le_rfl
  rw [show t = τ by omega]
  have late : (family.laterEx B i).val W e = family.later W.weights v i τ ∧ 0 ≤ family.later W.weights v i τ ∧ family.later W.weights v i τ < 64 := by
    refine ⟨?_, l.capped.2.1, l.capped.2.2.trans_lt (by norm_num)⟩; values [family, spilled, (val_awake e).trans (up i hi), one_mul, Norm.capped, Norm.scale, H.tok]; exact l.capped.1
  refine ⟨fun p => Eq.trans ?_ (l.code _ (p.trans_le (Nat.le_succ_of_pred_le le_rfl))).symm, ?_, late⟩
  · congr 1; ext; simp [Cell.bits, Menu.stream, planes, H.card, H.slot]
  · simp only [family] at late ⊢; split; exacts [late, ⟨rfl, le_rfl, by norm_num⟩]
end KL.Sized
namespace KL.Sized
open Spec
attribute [local instance] Menu.Depth.reach
variable [Menu.Depth] [Llama.Dial] [Llama.Dial.Sound] {B : Batch}
/-- **In the class's slots.** -/
theorem forced_at (hB : Menu.suits B) (c : fits B) : family.Forced B := have := hB.folds; forced hB.tiled c (natural hB.2) rfl hB.admits
end KL.Sized
