-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadSizes.lean: the family wide's rules on the rooms are those at a model's sizes, and what its format gives (after MenuIntsSizes). -/
import KL.BroadFacts
import KL.MenuIntsSizes
import KL.MenuTop
set_option linter.unusedSectionVars false
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Llama (pA cA member position)
open Sized (channel dense group switched told_word short_of)
open Menu (Mask wide layers)
variable [R : Reach] {B : Batch} {i : ℕ} {W : World} {w : Tensors} {D : Data}

def Shape.top (Z : Shape) (x name : ℕ) : ℕ := if name = 6 then Z.c else if name = 170 ∨ name = 171 then Z.p else if name = 173 then Z.e else if name = 174 then Z.k else x
/-- Cutting the axes gives the rules at these sizes. -/
def NaturalAt (B : Batch) (Z : Shape) : Prop := ∀ i, let s ms x := (under ms 0).sized (Z.top x)
  ((@tables Z.aim.rooms _ B i).map (·.to (s (whole i) Z.n)) = tables B i ∧ (@layer Z.aim.rooms _ B i).to (s (whole i) Z.n) = layer B i) ∧ ((@inner Z.aim.rooms).inner B i none).to (s [wide] 0) = inner.inner B i none ∧
    ([@routedInner Z.aim.rooms B i, @lines Z.aim.rooms B i, @routedTable Z.aim.rooms B i].map (·.to (s (part i) Z.r)) = [routedInner B i, lines B i, routedTable B i] ∧ (@routing Z.aim.rooms B i).to (s (part i) Z.r) = routing B i) ∧
    (i ≠ 0 → ∀ k ∈ normedKinds, (@further Z.aim.rooms B i k).to (s (whole i) Z.n) = further B i k)
def Natural (B : Batch) : Prop := ∀ Z, NaturalAt B Z
theorem natural_whole (h : Menu.seats B) (s p e k) : NaturalAt B (@Shape.mk s p e k .whole) := fun i => by
  simp only [List.forall_mem_cons]
  replace h : B.spans = 32 ∨ B.spans = 128 ∨ B.spans = 256 := h.imp_right (·.2)
  obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> obtain _ | _ | i := i <;> refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, fun z => ⟨?_, ?_, ?_, ?_, nofun⟩⟩ <;> first | exact absurd rfl z | computes
theorem natural_half (h : Menu.seats B) (s p e k) : NaturalAt B (@Shape.mk s p e k .half) := fun i => by
  simp only [List.forall_mem_cons]
  replace h : B.spans = 32 ∨ B.spans = 128 ∨ B.spans = 256 := h.imp_right (·.2)
  obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> obtain _ | _ | i := i <;> refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, fun z => ⟨?_, ?_, ?_, ?_, nofun⟩⟩ <;> first | exact absurd rfl z | computes
theorem natural_quarter (h : Menu.seats B) (s p e k) : NaturalAt B (@Shape.mk s p e k .quarter) := fun i => by
  simp only [List.forall_mem_cons]
  replace h : B.spans = 32 ∨ B.spans = 128 ∨ B.spans = 256 := h.imp_right (·.2)
  obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> obtain _ | _ | i := i <;> refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, fun z => ⟨?_, ?_, ?_, ?_, nofun⟩⟩ <;> first | exact absurd rfl z | computes
theorem natural_eighth (h : Menu.seats B) (s p e k) : NaturalAt B (@Shape.mk s p e k .eighth) := fun i => by
  simp only [List.forall_mem_cons]
  replace h : B.spans = 32 ∨ B.spans = 128 ∨ B.spans = 256 := h.imp_right (·.2)
  obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> obtain _ | _ | i := i <;> refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, fun z => ⟨?_, ?_, ?_, ?_, nofun⟩⟩ <;> first | exact absurd rfl z | computes
theorem natural (h : Menu.seats B) : Natural B := fun Z => by obtain ⟨_, _, _, _ | _ | _ | _⟩ := Z; exacts [natural_whole h _ _ _ _, natural_half h _ _ _ _, natural_quarter h _ _ _ _, natural_eighth h _ _ _ _]
theorem natural_once (Z : Shape) (i) : let s ms x := (under ms 0).sized (Z.top x)
    (switched i (awake i) (@bounds _ i Z.aim.rooms)).to (s (whole i) Z.n) = switched i (awake i) (bounds i) ∧ (@blockOnce (i + 1) Z.aim.rooms).to (s (whole (i + 1)) Z.n) = blockOnce (i + 1) ∧
      (@routedOnce i Z.aim.rooms).to (s (part i) Z.r) = routedOnce i ∧ (switched i (switch i "experts") (@shareRooms i Z.aim.rooms)).to (s (part i) Z.r) = switched i (switch i "experts") (shareRooms i) ∧
      (switched (i + 1) (awake (i + 1)) [@secondLine (i + 1) Z.aim.rooms]).to (s (whole (i + 1)) Z.n) = switched (i + 1) (awake (i + 1)) [secondLine (i + 1)] := by
  obtain ⟨_ | _⟩ := R <;> cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> computes
theorem lives {ms g n} (h : ∀ m ∈ ms, (m.Runs W.weights ∧ 0 < m.live W.weights) ∧ n m.axis.name = m.live W.weights - 1) (k : n 171 = n 170) : (under ms g).Lives n W := List.forall_mem_flatMap.2 fun m u => by
  have a := Sized.lives (g := 0) h _ (List.mem_map_of_mem u)
  refine List.forall_mem_cons.2 ⟨a, ?_⟩
  split_ifs with c; swap; · nofun
  subst c; exact List.forall_mem_singleton.2 (k ▸ a)
theorem shape_ok [Menu.Depth] (i w) : (shape i w).ok := by
  have (m : Mask) : m.live w - 1 < m.axis.top + 1 := by have : m.live w ≤ m.axis.top + 1 := (card_filter_le ..).trans_eq (card_range _); omega
  exact ⟨this wide, this (denseMask i), this groupMask, this headMask, this expertMask, this (chosenMask i)⟩
attribute [local irreducible] Mask.live
variable [Menu.Depth]
theorem on_is (key) : family.on i w key = lit (w i) key := by simp only [Menu.Family.on, Menu.Family.key, family, String.reduceAppend, lit]
theorem val_switch (key e) : (switch i key).val W e = family.on i W.weights key := by rw [on_is]; rfl
theorem val_awake (e) : (awake i).val W e = family.on i W.weights (family.lead i) := val_switch ..
theorem wide_lives (T : family.Tidy W.weights) (g) : (under [wide] g).Lives ((shape i W.weights).top 0) W := lives (List.forall_mem_singleton.2 ⟨T.width, rfl⟩) rfl
section
variable (T : family.Tidy W.weights) (hi : i ≤ layers)
include T hi
theorem whole_lives (up : family.on i W.weights (family.lead i) = 1) (g) : (under (whole i) g).Lives ((shape i W.weights).top (shape i W.weights).n) W := lives (k := rfl) fun m k => by
  obtain _ | i := i
  · obtain rfl := List.mem_singleton.1 k; exact ⟨T.width, rfl⟩
  have p := T.needs i hi ("block", m) (List.mem_append_left _ (List.mem_map_of_mem k)) up
  have a := T.masks 0 (Nat.zero_le _); have b := T.masks _ hi
  simp only [whole, family, Nat.succ_ne_zero, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at k a b
  rcases k with rfl | rfl | rfl; exacts [⟨T.width, rfl⟩, ⟨⟨a.1, p⟩, rfl⟩, ⟨⟨b.1, p⟩, rfl⟩]
theorem part_lives (h0 : i ≠ 0) (up : family.on i W.weights "experts" = 1) (g) : (under (part i) g).Lives ((shape i W.weights).top (shape i W.weights).r) W := lives (k := rfl) <| by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine List.forall_mem_cons.2 ⟨⟨T.width, rfl⟩, fun m k => ?_⟩
  have p := T.needs i hi ("experts", m) (List.mem_append_right _ (List.mem_map_of_mem k)) up
  have a := T.masks 0 (Nat.zero_le _); have b := T.masks _ hi
  simp only [family, Nat.succ_ne_zero, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at k a b
  rcases k with rfl | rfl | rfl; exacts [⟨⟨a.2.2, p⟩, rfl⟩, ⟨⟨a.2.1, p⟩, rfl⟩, ⟨⟨b.2, p⟩, rfl⟩]
theorem kind (h0 : i ≠ 0) : let on' := family.on i W.weights; on' "block" = on' "plain" + on' "experts" ∧ (on' "plain" = 0 ∨ on' "plain" = 1) ∧ (on' "experts" = 0 ∨ on' "experts" = 1) ∧ (on' "block" = 0 ∨ on' "block" = 1) ∧
    ∀ k ∈ normedKinds, on' k = 0 ∨ on' k = 1 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have := T.parts i hi _ (.head _)
  exact ⟨by simpa using this.1, this.2 _ (.head _), this.2 _ (.tail _ (.head _)), (T.lead _ hi).imp_right And.left, fun k m => (T.parts i hi _ (.tail _ (List.mem_map_of_mem m))).2 k (.head _)⟩
end
theorem ranges_ok : ∀ r ∈ @ranges _ i rooms, r.ok := by obtain ⟨_ | _⟩ := R <;> cases i <;> exact List.all_eq_true.1 (by computes)
omit [Menu.Depth] in
theorem ranges_at [Z : Shape] (z : Z.ok) {x : Layer} (h : ∀ r ∈ @ranges _ i rooms, r.Holds x) : ∀ r ∈ ranges i, r.Holds x := by
  let s v := if v = @channel rooms.1 then channel else if v = @hA rooms then hA else if v = @hB rooms then hB else if v = @expert rooms then expert else if v = @dense rooms.1 then dense else if v = @group rooms.1 then group else v
  have le v : (s v).top ≤ v.top := by obtain ⟨_, _, _, _, _, _⟩ := z; simp only [s]; split_ifs <;> subst_vars <;> first | rfl | exact Nat.le_of_lt_succ ‹_›
  rw [show ranges i = (@ranges _ i rooms).map fun r => { r with axes := r.axes.map s } by obtain ⟨_ | _⟩ := R <;> cases i <;> computes]
  refine List.forall_mem_map.2 fun r m l hl => h r m l ?_
  simp only [tops, List.map_map, List.forall₂_map_right_iff] at hl ⊢
  exact hl.imp fun _ v a => a.trans (le v)
/-- The one-time rules of a layer, apart. -/
structure Shown (W : World) (i : ℕ) : Prop where
  words : ∀ q ∈ singles i, 0 ≤ word (W.weights i) ("words/" ++ q.1) ∧ word (W.weights i) ("words/" ++ q.1) < 2 ^ q.2
  ranges : ∀ r ∈ @ranges _ i rooms, r.Holds (W.weights i)
  ties : (ties i).Hold W
  bounds : family.on i W.weights (family.lead i) = 1 → (switched i (awake i) (@bounds _ i (shape i W.weights))).Hold W ∧ (i ≠ 0 → (@blockOnce i (shape i W.weights)).Hold W ∧
    (family.on i W.weights "o" = 1 → (switched i (awake i) [@secondLine i (shape i W.weights)]).Hold W))
  routed : i ≠ 0 → family.on i W.weights "experts" = 1 → (@routedOnce i (shape i W.weights)).Hold W ∧ (switched i (switch i "experts") (@shareRooms i (shape i W.weights))).Hold W
theorem shown (c : fits B) (hW : Based D W) (T : family.Tidy W.weights) (h : once.Hold W) (hi : i ≤ layers) : Shown W i := by
  have m := List.mem_range.2 (Nat.lt_succ_of_le hi)
  replace h := h.of_all (List.mem_map_of_mem m)
  have c q k := And.intro (List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 c i m)).2 q k) (h.of_all (List.mem_append_right _ (List.mem_map_of_mem k)))
  have n := natural_once (shape i W.weights); let _ := Llama.Dial.plain
  refine ⟨fun q k => told_word hW (h.of_all (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem k))))) (by revert q; unfold singles; split_ifs <;> decide),
    fun r k => Range.holds (ranges_ok r k) hW (h.of_all (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem k)))), h.of_all (.head _), fun up => ⟨?_, fun h0 => ?_⟩, fun h0 up => ?_⟩
  · exact (n i).1 ▸ Masks.hold (whole_lives T hi up 1) (fun _ _ => rfl) (c _ (.head _)).1 (c _ (.head _)).2
  all_goals obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  · have a := c _ (.tail _ (.head _)); have b := c _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    exact ⟨(n i).2.1 ▸ Masks.hold (whole_lives T hi up _) (fun _ _ => (val_awake _).trans up) a.1 a.2, fun u => (n i).2.2.2.2 ▸ Masks.hold (whole_lives T hi up _) (fun _ _ => (val_switch ..).trans u) b.1 b.2⟩
  have a := c _ (.tail _ (.tail _ (.head _))); have b := c _ (.tail _ (.tail _ (.tail _ (.head _))))
  exact ⟨(n _).2.2.1 ▸ Masks.hold (part_lives T hi h0 up _) (fun _ _ => (val_switch ..).trans up) a.1 a.2, (n _).2.2.2.1 ▸ Masks.hold (part_lives T hi h0 up 1) (fun _ _ => rfl) b.1 b.2⟩
theorem last_is (hW : Based D W) (S : Shown W 0) {c} (hc : c < 8192) : W.weights 0 "live/last" [c] = (if c / 32 % 16 = 15 then W.weights 0 "words/last" [c / 512] else 0) ∧ Bits (W.weights 0 "words/last" [·]) 16 := by
  have b : Bits (W.weights 0 "words/last" [·]) 16 := fun k hk => by have := S.ranges (words "last" [run] 1) (by simp [ranges]) [k] (by simp [words]; omega); simp [words] at this ⊢; omega
  have z := (S.ties _ (((ok_zero.update (v := run) (i := c / 512) (by simp; omega)).update (v := piece) (i := c / 32 % 16) (by simp; omega)).update (v := Wide.lane) (i := c % 32) (by simp; omega))).zero _ (.head _)
  simp [wordAt, Ix.val, show 512 * (c / 512) + (32 * (c / 32 % 16) + c % 32) = c by omega] at z
  exact ⟨eq_of_small z (hW.small ..) (by have := b (c / 512) (by omega); dsimp only at this; split_ifs <;> rw [abs_le] <;> omega), b⟩
/-- The constant channels are marked by bits. -/
theorem last_bits (c : fits B) (T : family.Tidy w) (f : family.Format w) : Bits (w 0 "live/last" [·]) 8192 := fun k hk => by
  obtain ⟨W, hW, rfl, h⟩ := f
  have := last_is hW (shown c hW T h (Nat.zero_le _)) hk
  simp only [this.1]; split_ifs; exacts [this.2 _ (by omega), .inl rfl]
theorem last_few (c : fits B) (T : family.Tidy w) (f : family.Format w) (up : family.on 0 w "family" = 1) : #{c ∈ range (Menu.width w - 1 + 1) | w 0 "live/last" [c] = 1} ≤ 32 := by
  obtain ⟨W, hW, rfl, h⟩ := f
  have S := shown c hW T h (Nat.zero_le _); have b := (last_is hW S (c := 0) (by omega)).2; have := (shape_ok 0 W.weights).1; have := T.width.2
  have z := (S.ties _ ok_zero).zero _ (.tail _ (.head _))
  have r (k) (hk : k < 16) : W wide.name [512 * k] = if 512 * k < Menu.width W.weights then 1 else 0 := T.width.1.2 _ (by simp [wide]; omega)
  have q : Bits (fun k => W wide.name [512 * k] * W.weights 0 "words/last" [k]) 16 := fun k hk => by simp only [r k hk]; split_ifs; exacts [by simpa using b k hk, .inl (zero_mul _)]
  simp [(val_awake _).trans up, wordAt, Ix.val] at z
  have := q.sum; replace z := zero_of_le z (by omega) (by omega)
  obtain ⟨k, hk, u⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ k ∈ range 16, W wide.name [512 * k] * W.weights 0 "words/last" [k] ≠ 0 by omega)
  refine (card_le_card (t := Ico (512 * k + 480) (512 * k + 512)) fun x m => ?_).trans (by simp)
  obtain ⟨m, y⟩ := mem_filter.1 m
  have m : x < Menu.width W.weights := by have := mem_range.1 m; unfold Menu.width at *; omega
  have x' : x < 8192 := m.trans_le (Menu.width_le _)
  rw [(last_is hW S x').1] at y; split_ifs at y with v; swap; · omega
  suffices x / 512 = k by simp; omega
  by_contra ne
  have := add_le_sum (f := fun k => W wide.name [512 * k] * W.weights 0 "words/last" [k]) (fun j m => (q.le (mem_range.1 m)).1) (mem_range.2 (show x / 512 < 16 by omega)) hk ne
  have := q k (mem_range.1 hk); simp only [r _ (show x / 512 < 16 by omega), if_pos (show 512 * (x / 512) < Menu.width W.weights by omega), y] at *; omega
/-- A further norm is on only in a block, and then has no plain number. -/
theorem in_block (c : fits B) (T : family.Tidy w) (f : family.Format w) (hi : i ≤ layers) (h0 : i ≠ 0) : ∀ k ∈ normedKinds, family.on i w k = 0 ∨ family.on i w k = 1 ∧ family.on i w "block" = 1 ∧ word (w i) ("words/plain_" ++ k) = 0 := by
  obtain ⟨W, hW, rfl, h⟩ := f
  have S := shown c hW T h hi; have k := (kind T hi h0).2.2.2; have t := S.ties; rw [ties, if_neg h0] at t
  refine fun x m => (k.2 x m).imp_right fun u => ?_
  have z : Zero _ W _ := ((t.of_all (List.mem_map_of_mem m)).of_all (.head _) _ ok_zero).zero
  have v := S.words ("plain_" ++ x, 20) (by rw [singles, if_neg h0]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, .head _⟩)))
  values [inBlock, single, val_switch, u, one_mul, ← String.append_assoc, String.reduceAppend] at z v
  have := zero_of_le z.1 (by omega) (by omega)
  exact ⟨u, by omega, zero_of_le z.2 (by omega) (by omega)⟩
theorem facts (c : fits B) (T : family.Tidy w) (f : family.Format w) (hi : i ≤ layers) (up : family.on i w (family.lead i) = 1) : let _ := shape i w
    ((outer i).Words (w i) ∧ |word (w i) "words/gain"| ≤ 2 ^ 47) ∧ (i ≠ 0 → Facts (w 0) (w i)) := by
  have l1 := last_bits c T f; have l2 := last_few c T f ((T.lead i hi).resolve_left (by omega)).2; have ib := in_block c T f hi
  obtain ⟨W, hW, rfl, h⟩ := f
  have S := shown c hW T h hi; have S₀ := (shown c hW T h (Nat.zero_le _)).ranges; have ok := shape_ok i W.weights
  intro Z
  have e := S.words _ (.head _); have g := S.words _ (.tail _ (.head _)); have f := S.words _ (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨⟨by cases i <;> exact ⟨⟨e.1, e.2.le.trans (by norm_num)⟩, fun _ => ⟨f.1, f.2.le.trans (by norm_num)⟩⟩, abs_le.2 ⟨le_trans (by norm_num) g.1, g.2.le.trans (by norm_num)⟩⟩, fun h0 => ?_⟩
  have k := kind T hi h0; have aw e := (val_awake e).trans up; have pl := part_lives T hi h0
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨b, o⟩ := S.bounds up; replace o := (o h0).1
  have r : ∀ q ∈ ranges 1, _ := ranges_at ok S.ranges; let _ := Llama.Dial.plain
  have sh {name us} {g : Var} (h : halfRanges name us g ⊆ ranges 1) (k) (hk : k ≤ g.top) (f) (_ : f < 3) (p) (_ : p < 43) :=
    (r _ (h (.tail _ (.tail _ (.tail _ (.head _)))))).abs (l := [k, f, p]) (by simp [bytes]; omega) (A := 2 ^ 24) (by simp [bytes])
  simp only [on_is, show family.lead (i + 1) = "block" from rfl] at k up ib pl
  refine ⟨ok, S.words, List.forall_mem_append.2 ⟨r, fun q m => Range.holds (by revert q; simp [firsts, Range.ok, hA, Wide.yA, pA, cA]) hW (o.of_all (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))))))⟩,
    S₀, ⟨l1, l2⟩, by omega, fun x m => (ib h0 x m).imp_right (And.imp_right And.right), ?_,
    short_of (g := dense) rfl (b.of_all (List.mem_map_of_mem (.tail _ (List.mem_append_right _ (.head _))))) aw (sh fun _ m => List.mem_append_left _ (List.mem_append_right _ m)), fun u => ?_⟩
  · have z := (o.of_all (.head _) _ ok_zero).zero _ (.head _); have p (a) (m : a ≤ 1) := r (words "pick" [angles] 1) (by simp [ranges]) [a] (.cons m .nil)
    have := S.words ("still", 1) (by simp [singles]); have := p 0 (by omega); have := p 1 le_rfl
    simp [wordAt, single, words, sum_range_succ] at *
    have := zero_of_le z (by omega) (by omega); omega
  have x := (S.routed h0 ((on_is _).trans u)).2; have L := pl u 0
  have a (q m j) (hj : j < Var.top (Prod.fst q) + 1) := ((L q m).2 j (Nat.le_of_lt_succ hj)).trans (if_congr Nat.lt_succ_iff.symm rfl rfl)
  refine ⟨short_of (g := group) rfl (x.of_all (List.mem_map_of_mem (List.mem_append_right _ (.head _)))) (fun _ => u) (sh fun _ m => List.mem_append_right _ m), ?_,
    a _ (.tail _ (.tail _ (.tail _ (.head _)))), a _ (.tail _ (.head _)), a _ (.tail _ (.tail _ (.head _)))⟩
  have z := room_nonneg (x.of_all (List.mem_map_of_mem (a := atMost "ranks" [] 8 (.sum expert 1) 9) (by simp [shareRooms]))) (by simp [atMost]) (by simp [atMost]) ok_zero
  have := ok.2.2.2.2.1
  simp [atMost, val_switch, on_is, u, abs_le] at z; omega

/-! ## Batches -/
theorem kinds_fit (c : fits B) (hi : i ≤ layers) : ∀ q ∈ kinds B i, q.1.takes q.2.2 ∧ ∀ t ∈ q.2.1, q.1.under t ∧ ∀ m ∈ t.cell.table :: t.inner, m.kind = .cell := fun q k =>
  (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 c i (List.mem_range.2 (Nat.lt_succ_of_le hi)))).1 q k)).imp_right fun a t m => of_decide_eq_true (List.all_eq_true.1 a t m)
theorem opened_rules (c : fits B) (n : Natural B) (T : family.Tidy W.weights) (hi : i ≤ layers) (up : family.on i W.weights (family.lead i) = 1) (h : (family.rules B i).Hold W) : let _ := shape i W.weights
    (layer B i).Hold W ∧ (i ≠ 0 → (lit (W.weights i) "plain" = 1 → (inner.inner B i none).own.Hold W) ∧ (lit (W.weights i) "experts" = 1 → (routing B i).Hold W) ∧ ∀ k ∈ normedKinds, lit (W.weights i) k = 1 → (further B i k).Hold W) := by
  have c q k := And.intro (kinds_fit c hi q k).1 ((h.of_all (List.mem_map_of_mem k)).of_all (.head _))
  replace n := n (shape i W.weights) i
  refine ⟨n.1.2 ▸ Masks.hold (whole_lives T hi up _) (fun _ _ => (val_awake _).trans up) (c _ (.head _)).1 (c _ (.head _)).2, fun h0 => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have a := c _ (.tail _ (.head _)); have b := c _ (.tail _ (.tail _ (.head _)))
  exact ⟨fun u => n.2.1 ▸ Masks.hold (wide_lives T (switch _ "plain")) (fun _ _ => u) a.1 a.2, fun u => n.2.2.1.2 ▸ Masks.hold (part_lives T hi h0 ((on_is _).trans u) (switch _ "experts")) (fun _ _ => u) b.1 b.2,
    fun k m u => have d := c _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem m)))); n.2.2.2 h0 k m ▸ Masks.hold (whole_lives T hi up (switch _ k)) (fun _ _ => u) d.1 d.2⟩
end KL.Broad
