-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadTame.lean: nothing wraps in the family wide's one-time rules (after MenuIntsPass). -/
import KL.BroadSizes
import KL.BroadSound
import KL.MenuIntsPass
set_option linter.unusedSectionVars false
namespace KL.Ints
open Finset Function Spec
open Nemotron hiding Layer Row cell
variable {W : World} {i : ℕ} {e : Env}
/-- Heads.of_rooms, under a bound on the squares themselves. -/
theorem Heads.of_loose {Q : Heads} (hW : Based boundData W) (h : Leaves W (Q.rooms i)) (he : Ok e) (p : Q.p = ⟨1, 13⟩) (c : Q.c = ⟨63, 14⟩) (d : Q.channel.name = 6) (hs : ∀ v ∈ Q.hs, 14 < v.name ∧ (v.name < 34 ∨ 100 ≤ v.name))
    (ht : ∀ a b a' b', Q.times.val W (update (update (update (update e Q.p a) Q.c b) pB a') cB b') = 1) {L : ℤ} (hL : L + (Q.channel.top + 1 : ℕ) * 9770 ≤ Q.often * 2 ^ 20) (often : 0 < Q.often)
    (y : ∀ a < 2, ∀ b < 64, ∀ j < 3, ∀ k ≤ Q.channel.top, W ⟨.cell, i, Q.key ++ "/ints_gauge"⟩ (Q.hs.map e ++ [a, b, j, k]) = gauged gaugeFinest (fun l => W.weights i Q.key (Q.hs.map e ++ a :: b :: l)) j k) :
    let w := W.weights i; let s b := w ("words/" ++ Q.key) (Q.hs.map e ++ [b]); let r := w ("words/" ++ Q.key ++ "_reach") (Q.hs.map e)
    (Q.first → ∑ a ∈ range 2, ∑ b ∈ range 64, (s b * w ("first_" ++ Q.key) (Q.hs.map e ++ [a, b])) ^ 2 ≤ r ^ 2) ∧ ∀ n : ℕ → ℤ, (∀ c < Q.channel.top + 1, 0 ≤ n c ∧ n c < 2048) ∧ ∑ c ∈ range (Q.channel.top + 1), (n c - 1024) ^ 2 ≤ L →
      ∑ a ∈ range 2, ∑ b ∈ range 64, (s b * ∑ j ∈ range 3, ∑ k ∈ range (Q.channel.top + 1), codeFinest.feature (n k) j * w Q.key (Q.hs.map e ++ [a, b, j, k])) ^ 2 ≤ r ^ 2 := by
  intro w s r
  have up (e : Env) (v : Var) (k) (q : v.name ≤ 14 ∨ 34 ≤ v.name ∧ v.name < 100) : Q.hs.map (update e v k) = Q.hs.map e := map_update fun u m => by have := hs u m; omega
  have key := reach_root (width := Q.channel.top + 1) (n := Q.often) (r := r) (s := fun x => s (x % 64)) (f := fun x => if Q.first then w ("first_" ++ Q.key) (Q.hs.map e ++ [x / 64, x % 64]) else 0)
    (y := fun x j k => gauged gaugeFinest (fun l => w Q.key (Q.hs.map e ++ x / 64 :: x % 64 :: l)) j k)
    (root := fun x k => ∑ j ∈ range 6, 128 ^ j * W ⟨.cell, i, Q.key ++ "/root"⟩ (j :: (Q.hs.map e ++ [x / 64, x % 64, k / 64, k % 64])) - 2 ^ 40) fun a ha b hb => by
      have E := (((he.update (v := Q.p) (i := a / 64) (by simp [p]; omega)).update (v := Q.c) (i := a % 64) (by simp [c]; omega)).update (v := pB) (i := b / 64) (by simp; omega)).update (v := cB) (i := b % 64) (by simp; omega)
      have u := h _ (.head _) _ E; have v := h _ (.tail _ (.head _)) _ E
      have eye := hW.datum (vs := [Q.p, Q.c, pB, cB]) E (by rw [p, c]; exact .tail _ (.head _))
      simp only [atMost, rest, Ex.val_sub, Ex.val_mul, eye, ht, mul_one] at u v
      rw [sum_congr (s₁ := range 3) rfl fun j m => sum_congr rfl fun k m' => by
        rw [← y _ (by omega) _ (by omega) j (mem_range.1 m) k (Nat.le_of_lt_succ (mem_range.1 m')), ← y _ (by omega) _ (by omega) j (mem_range.1 m) k (Nat.le_of_lt_succ (mem_range.1 m'))]]
      rw [halves_sum fun x z => (∑ j ∈ range 6, 128 ^ j * W _ (j :: (Q.hs.map e ++ [a / 64, a % 64, x, z])) - 2 ^ 40) * (∑ j ∈ range 6, 128 ^ j * W _ (j :: (Q.hs.map e ++ [b / 64, b % 64, x, z])) - 2 ^ 40),
        if_congr (show a = b ↔ a / 64 = b / 64 ∧ a % 64 = b % 64 by omega) rfl rfl, abs_le]
      cases f : Q.first <;> simp [p, c, d, up, reach, root, f] at u v <;> simp only [r, s, w, if_true, Bool.false_eq_true, if_false, Int.reducePow] <;> split_ifs at u v ⊢ <;> constructor <;> linarith
  refine ⟨fun f => by simpa only [f, if_true, halves_sum fun a b => (s b * w ("first_" ++ Q.key) (Q.hs.map e ++ [a, b])) ^ 2] using key.1, fun n hn => ?_⟩
  obtain ⟨m, g⟩ : ∃ m, Gauges codeFinest gaugeFinest 9770 m := ⟨_, finest_gauges⟩
  have q (k) (hk : k ∈ range (Q.channel.top + 1)) := by
    have := hn.1 k (mem_range.1 hk); have q := g.2 (n k).toNat (by omega)
    rw [Int.toNat_of_nonneg this.1] at q; exact q
  have t := key.2 (fun j k => m (n k) j) often
  rw [halves_sum fun a b => (s b * ∑ j ∈ range 3, ∑ k ∈ range (Q.channel.top + 1), m (n k) j * gauged gaugeFinest (fun l => w Q.key (Q.hs.map e ++ a :: b :: l)) j k) ^ 2,
    sum_congr rfl fun a _ => sum_congr (g := fun b => 65536 ^ 2 * (s b * ∑ j ∈ range 3, ∑ k ∈ range (Q.channel.top + 1), codeFinest.feature (n k) j * w Q.key (Q.hs.map e ++ [a, b, j, k])) ^ 2) rfl fun b _ => by
      rw [← mul_pow, mul_left_comm, sum_comm, sum_comm (s := range 3), mul_sum _ _ 65536]
      refine congrArg (fun x => (s b * x) ^ 2) (sum_congr rfl fun k hk => ?_)
      have := (q k hk).1
      simp only [gauged, show codeFinest.length = 3 from rfl, show gaugeFinest.length = 3 from rfl, sum_range_succ, sum_range_zero] at this ⊢
      linear_combination -(w Q.key (Q.hs.map e ++ [a, b, 0, k]) * this 0 (by omega) + w Q.key (Q.hs.map e ++ [a, b, 1, k]) * this 1 (by omega) + w Q.key (Q.hs.map e ++ [a, b, 2, k]) * this 2 (by omega))] at t
  have M : ∑ j ∈ range 3, ∑ k ∈ range (Q.channel.top + 1), m (n k) j ^ 2 ≤ 4096 * (Q.often * 2 ^ 20) := by
    rw [sum_comm]; refine (sum_le_sum fun k hk => (q k hk).2).trans ?_
    have := hn.2
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; linarith
  simp only [← mul_sum] at t
  have := mul_le_mul_of_nonneg_left M (sq_nonneg r)
  exact le_of_mul_le_mul_left (a := (Q.often : ℤ) * 65536 ^ 2) (by nlinarith) (by positivity)
end KL.Ints
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Llama (pA cA member position)
open Sized (channel dense group switched leaves unswitch zeros told_rest capped_holds)
open Menu (Mask wide layers)
attribute [local instance] Llama.Dial.plain
variable [R : Reach] [Menu.Depth] {B : Batch} {i : ℕ} {W : World} {w : Tensors} {D : Data} {e : Env}
def known (i : ℕ) : Known := fun x => if x.kind = .data then (onceData.find? (·.1 = x)).map (·.2.1, 1) else if x.kind ≠ .weight then none
  else if x ∈ ["wide", "half_root"].map (⟨.weight, 0, "model/" ++ ·⟩) then some ([0], 2 ^ 8) else if x = ⟨.weight, 0, "words/roots"⟩ then some ([1], 2 ^ 14) else if x.layer ≠ i then none
  else if i ≠ 0 ∧ x.key ∈ ("experts" :: normedKinds).map ("mask/wide/" ++ ·) then some ([0], 1)
  else (((@ranges _ i rooms).find? (·.key = x.key)).map fun r => (tops r.axes, max r.least.natAbs r.most.natAbs)).or (((singles i).find? ("words/" ++ ·.1 = x.key)).map fun q => ([7], 2 ^ q.2 - 1))
def loose (i : ℕ) : Marked := fun x => (known i x).map fun q => (q.1.map (⟨·, 99⟩), q.2)
def tight [Shape] (i : ℕ) : List (Nm × List Var × ℕ) := (⟨.weight, i, "first_k"⟩, Q, 2 ^ 22) :: ["q", "k"].flatMap fun k =>
  [(⟨.cell, i, k ++ "/root"⟩, Axis.limb 6 :: (H ++ [pA, cA, pB, cB]), 127), (⟨.cell, i, k ++ "/ints_gauge"⟩, Q ++ [three, channel], 960 * 128)]
def tightly (i : ℕ) : Marked := fun x => (((@tight rooms i).find? (·.1 = x)).map (·.2)).or (loose i x)
def flatZeros [Shape] (i : ℕ) : List Ex := single i "flat" * (single i "by_sigmoid" + .sum expert (wordAt i "bonus" [expert])) :: curveZeros i "routed_" group
def tame : Bool := let _ := aimed; ∀ i ≤ layers, let a := under (whole i) 0; let b := under (part i) 0; (bounds i).all (a.tame (loose i)) ∧ (i ≠ 0 → ((blockRooms i).all (a.tame (tightly i)) ∧
  (curveZeros i "" dense).all (a.small (loose i)) ∧ [secondLine i].all (a.tame (loose i))) ∧ ((flatZeros i).all (b.small (loose i)) ∧ (routedLine i :: shareRooms i).all (b.tame (loose i))) ∧ ∀ k ∈ normedKinds, ∀ q ∈ normRooms i k, q.tame (known i))
theorem natural_rooms (Z : Shape) (i) : let s ms x := (under ms 0).sized (Z.top x); let a := s (whole (i + 1)) Z.n
    (@bounds _ i Z.aim.rooms).map (.to (s (whole i) Z.n)) = bounds i ∧ ((@tight rooms (i + 1)).map (fun q => (q.1, q.2.1.map a, q.2.2)) = tight (i + 1) ∧ (@blockRooms (i + 1) Z.aim.rooms).map (.to a) = blockRooms (i + 1)) ∧
      ((curveZeros (i + 1) "" (@dense rooms.1)).map (.to a) = curveZeros (i + 1) "" dense ∧ [@secondLine (i + 1) Z.aim.rooms].map (.to a) = [secondLine (i + 1)]) ∧
      (@flatZeros Z.aim.rooms i).map (.to (s (part i) Z.r)) = flatZeros i ∧ (@routedLine i Z.aim.rooms :: @shareRooms i Z.aim.rooms).map (.to (s (part i) Z.r)) = routedLine i :: shareRooms i := by
  obtain ⟨_ | _⟩ := R <;> cases i <;> refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> computes
omit [Menu.Depth] in
theorem data_le {q} (m : q ∈ onceData) {l} (hl : List.Forall₂ (· ≤ ·) l q.2.1) : |q.2.2 l| ≤ 1 :=
  Llama.data_le m hl
theorem loosely {ms n} (h : (known i).Holds W) (L : (under ms 0).Lives n W) (k : ∀ t, (under ms 0).find ⟨t, 99⟩ = none) : (under ms 0).Marks (loose i) n W := ⟨L, fun x _ f l hl => by
  obtain ⟨q, g, rfl⟩ := Option.map_eq_some_iff.1 f
  exact h x q g l (by simpa [tops, comp_def, (Masks.same (k _)).1] using hl)⟩
attribute [local irreducible] Mask.live
theorem roots (T : family.Tidy w) (i) : @Sized.Roots (shape i w).1 (w 0) := by
  have e : Menu.width w - 1 + 1 = Menu.width w := Nat.sub_add_cancel T.width.2
  have a := (T.words _ (.head _)).1; have b := (T.words _ (.tail _ (.head _))).1
  exact ⟨(shape_ok i w).1, ⟨a, e ▸ T.roots.1⟩, add_nonneg b (by decide), e ▸ T.roots.2.le.trans_eq (by ring)⟩
omit [Menu.Depth] in
theorem has_room [Z : Shape] (i) : (outer i).roomy ∧ inner.roomy :=
  roomy i
variable (c : fits B) (t : tame) (hW : Based onceData W) (T : family.Tidy W.weights) (h : once.Hold W) (hi : i ≤ layers)
include c hW T h hi
theorem known_holds : (known i).Holds W := by
  have S := shown c hW T h hi
  rintro ⟨k, j, key⟩ q f l hl
  unfold known at f; split_ifs at f with a b m u v y
  · obtain ⟨q, g, rfl⟩ := Option.map_eq_some_iff.1 f
    have m := List.mem_of_find?_eq_some g
    rw [← of_decide_eq_true (List.find?_some g :), hW.data q m l hl]; exact data_le m hl
  · cases f; obtain _ | ⟨p, _ | _⟩ := hl; cases Nat.le_zero.1 p
    have a := T.words _ (.head _); have b := T.words _ (.tail _ (.head _))
    simp only [World.weights, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, String.reduceAppend] at a b m
    rcases m with m | m <;> cases m <;> simp [abs_le] <;> omega
  · cases f; cases u; exact ((shown c hW T h (Nat.zero_le _)).ranges (words "roots" [angles] 14) (by simp [ranges])).abs hl (by simp [words])
  all_goals obtain rfl : k = .weight := not_not.1 b
  all_goals obtain rfl : j = i := not_not.1 v
  · cases f; obtain _ | ⟨p, _ | _⟩ := hl; cases Nat.le_zero.1 p
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 y.2
    have k := (kind T hi y.1).2.2
    have : lit (W.weights j) x = 0 ∨ lit (W.weights j) x = 1 := on_is x ▸ (List.mem_cons.1 m').elim (fun q => q.symm ▸ k.1) (k.2.2 x)
    change |lit (W.weights j) x| ≤ _; rcases this with u | u <;> simp [u]
  rcases Option.or_eq_some_iff.1 f with f | ⟨-, f⟩ <;> obtain ⟨r, g, rfl⟩ := Option.map_eq_some_iff.1 f <;> obtain rfl : _ = key := of_decide_eq_true (List.find?_some g :) <;> have m := List.mem_of_find?_eq_some g
  · exact (S.ranges r m).abs hl (by omega)
  obtain _ | @⟨k, _, _, _, p, _ | _⟩ := hl
  have z k := told_rest (k := k) hW ((h.of_all (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi)))).of_all (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m)))))
  have s := S.words r m
  rw [word, sum_eq_single 0 (fun k p => z k (Nat.le_of_lt_succ (mem_range.1 p))) (by simp)] at s
  change |W.weights _ _ _| ≤ _; rw [Nat.cast_pred (Nat.two_pow_pos _)]; push_cast
  obtain rfl | c := eq_or_ne k 0; exacts [abs_le.2 (by omega), by rw [z k p c, abs_zero]; omega]
variable (up : family.on i W.weights (family.lead i) = 1)
include up
theorem lines_of (h0 : i ≠ 0) : let _ := shape i W.weights; ∀ k ∈ ["q", "k", "v"], ∀ l, List.Forall₂ (· ≤ ·) l (tops Q) → let y x := W.weights i k (l ++ x)
    (∀ a < 3, ∀ c ≤ Sized.Shape.c, W ⟨.cell, i, k ++ "/ints_gauge"⟩ (l ++ [a, c]) = gauged gaugeFinest y a c ∧ |gauged gaugeFinest y a c| ≤ 960 * 128) ∧ Capped gaugeFinest (Sized.Shape.c + 1) (word (W.weights i) "words/cap") y := fun k m l hl => by
  have S := shown c hW T h hi; have z := shape_ok i W.weights; let _ := shape i W.weights
  refine capped_holds (f := three) (g := 1) (G := gaugeFinest) (decide_eq_true ⟨by simp [hA, Wide.yA, pA, cA], by simp, rfl, z.1, by dsimp only; decide⟩) hW (((S.bounds up).2 h0).1.of_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m)))))
    (ranges_at z S.ranges (bytes k _ 8) ?_) rfl (S.words ("cap", 44) (by simp [singles, h0])) hl fun _ _ => rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> simp [ranges, h0]
include t
theorem bounded : Ints.Leaves W (@bounds _ i (shape i W.weights)) :=
  have n := (natural_rooms (shape i W.weights) i).1
  n ▸ leaves (loosely (known_holds c hW T h hi) (whole_lives T hi up 0) fun _ => by cases i <;> rfl) (of_decide_eq_true t i hi).1 (n.symm ▸ unswitch ((shown c hW T h hi).bounds up).1 fun e => (val_awake e).trans up)
theorem blocked (h0 : i ≠ 0) : Ints.Leaves W (@blockRooms i (shape i W.weights)) := by
  have L := whole_lives T hi up 0; have o := (((shown c hW T h hi).bounds up).2 h0).1
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h0
  have n := (natural_rooms (shape (i + 1) W.weights) i).2.1
  refine n.2 ▸ leaves ⟨L, fun x q f l hl => ?_⟩ ((of_decide_eq_true t _ hi).2 h0).1.1 (n.2.symm ▸ fun _ m => o.of_all (List.mem_append_right _ (List.mem_map_of_mem m)) :)
  rcases Option.or_eq_some_iff.1 f with g | ⟨-, g⟩; swap
  · exact (loosely (known_holds c hW T h hi) L fun _ => rfl).2 x q g l hl
  obtain ⟨q, g', rfl⟩ := Option.map_eq_some_iff.1 g
  obtain rfl := of_decide_eq_true (List.find?_some g' :)
  let _ := shape (i + 1) W.weights
  suffices k : ∀ q ∈ tight (i + 1), ∀ l, List.Forall₂ (· ≤ ·) l (tops q.2.1) → |W q.1 l| ≤ q.2.2 from List.forall_mem_map.1 (n.1.symm ▸ k :) q (List.mem_of_find?_eq_some g') l hl
  refine List.forall_mem_cons.2 ⟨fun l hl => (Range.holds (r := ⟨_, _, -2 ^ 22, 2 ^ 22 - 1, 4⟩) (by simp [Range.ok, hA, Wide.yA, pA, cA]) hW (o.of_all (.tail _ (.head _)))).abs hl (by simp),
    List.forall_mem_flatMap.2 fun k m => List.forall_mem_cons.2 ⟨fun l hl => ?_, List.forall_mem_singleton.2 fun l hl => ?_⟩⟩
  · obtain ⟨e, he, rfl⟩ := exists_env (by simp [Axis.limb, hA, Wide.yA, pA, cA, pB, cB]) hl
    have := (o.of_all (.head _) e he).within _ (List.mem_map_of_mem (List.mem_map_of_mem m))
    simp only [Heads.limbs, vals_each] at this ⊢; rw [abs_le]; omega
  · rw [tops, List.map_append] at hl
    obtain ⟨u, v, rfl, hu, hv⟩ : ∃ u v, l = u ++ v ∧ List.Forall₂ (· ≤ ·) u (tops Q) ∧ List.Forall₂ (· ≤ ·) v [2, Sized.Shape.c] :=
      ⟨_, _, (List.take_append_drop _ l).symm, List.forall₂_take_append _ _ _ hl, List.forall₂_drop_append _ _ _ hl⟩
    obtain _ | ⟨a, _ | ⟨b, _ | _⟩⟩ := hv
    have := (lines_of c hW T h hi up h0 k (by simp at m ⊢; tauto) u hu).1 _ (Nat.lt_succ_of_le a) _ b
    exact this.1 ▸ this.2
theorem others (h0 : i ≠ 0) : let _ := shape i W.weights; (∀ a ∈ curveZeros i "" dense, ∀ e, Ok e → a.val W e = 0) ∧ (lit (W.weights i) "o" = 1 → Ints.Leaves W [secondLine i]) ∧
    (lit (W.weights i) "experts" = 1 → (∀ a ∈ flatZeros i, ∀ e, Ok e → a.val W e = 0) ∧ Ints.Leaves W (routedLine i :: shareRooms i)) ∧ ∀ k ∈ normedKinds, lit (W.weights i) k = 1 → Ints.Leaves W (normRooms i k) := by
  have S := shown c hW T h hi; have K := known_holds c hW T h hi; have o := (S.bounds up).2 h0; have u := (of_decide_eq_true t i hi).2 h0; have n := natural_rooms (shape i W.weights); have aw e := (val_awake e).trans up
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have M := loosely K (whole_lives T hi up 0) fun _ => rfl; have a := (n i).2.2.1; have b := (n (i + 1)).2.2.2
  refine ⟨a.1 ▸ zeros M u.1.2.1 fun e he => a.1.symm ▸ fun x m => (o.1.of_all (.head _) e he).zero x (.tail _ m), fun x => a.2 ▸ leaves M u.1.2.2 (a.2.symm ▸ unswitch (o.2 ((on_is _).trans x)) aw), fun x => ?_,
    fun k m x q y e => Room.nonneg K (u.2.2 k m q y) (unswitch ((S.ties.of_all (List.mem_map_of_mem m)).of_all (.tail _ (.head _))) (fun _ => x) q y)⟩
  have x' := (on_is "experts").trans x; have r := S.routed h0 x'; have M := loosely K (part_lives T hi h0 x' 0) fun _ => rfl
  exact ⟨b.1 ▸ zeros M u.2.1.1 fun e he => b.1.symm ▸ (r.1.of_all (.head _) e he).zero, b.2 ▸ leaves M u.2.1.2 (b.2.symm ▸ (List.forall_mem_cons (p := fun q : Room => (q.rules (i + 1)).Hold W)).2 ⟨unswitch (r.1.of_all (.tail _ (.head _))) aw _ (.head _), unswitch r.2 fun _ => x⟩)⟩
theorem closes {L x} (k : let _ := shape i W.weights; (outer i).rooms i x ⊆ bounds i) (v : ∀ e, x.val W e = L) (l : 0 ≤ L) : @Closes (shape i W.weights) (W.weights i) i L := by
  have S := (shown c hW T h hi).words; have a := (S _ (.head _)).1; have g := (S _ (.tail _ (.head _))).1; have b := (S _ (.tail _ (.tail _ (.head _)))).1; have f := S _ (.tail _ (.tail _ (.tail _ (.head _)))); let _ := shape i W.weights
  have y := bounded c t hW T h hi up; have z := y _ (.head _) _ ok_zero
  values [atMost, single, sub_nonneg] at z
  exact ⟨⟨a, g, f.1, f.2.le⟩, (Norm.of_rooms (fun q m => y q (k m)) (has_room i).1 (by cases i <;> exact z) v ⟨l, le_rfl⟩ (by cases i <;> exact a) ⟨b, g⟩ (by cases i <;> exact Nat.succ_pos _)).imp_right (· (by cases i <;> rfl))⟩
omit hW T h hi up
theorem opens (T : family.Tidy w) (f : family.Format w) (up : family.on 0 w "family" = 1) : @Closes (shape 0 w) (w 0) 0 (Sized.across (w 0) * Menu.most) := by
  obtain ⟨W, hW, rfl, h⟩ := f
  exact closes c t hW T h (Nat.zero_le _) up (fun _ m => .tail _ (.tail _ m)) (fun _ => mul_comm ..) (mul_nonneg (roots T 0).2.1.1 (by decide))
end KL.Broad
