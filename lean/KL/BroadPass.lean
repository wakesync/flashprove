-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadPass.lean: layers that pass the family wide's one-time proof are sound. -/
import KL.BroadTame
set_option linter.unusedSectionVars false
namespace KL.Broad
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Llama (pA cA member position)
open Sized (channel dense group model capped capped_holds long across)
open Wide (yA partner apart keysApart)
open Menu (Mask wide layers)
attribute [local instance] Llama.Dial.plain
variable [Reach] [Menu.Depth] {B : Batch} {i : ℕ} {W : World} {w : Tensors}
/-- An index of these axes, as an environment. -/
def envOf : List Var → List ℕ → Env | v :: vs, k :: l => update (envOf vs l) v k | _, _ => 0
theorem ok_envOf : ∀ {vs l}, List.Forall₂ (· ≤ ·) l (tops vs) → Ok (envOf vs l)
  | [], _, .nil => ok_zero
  | _ :: _, _, .cons a b => (ok_envOf b).update a
@[local simp] theorem val_model (key e) : (model key).val W e = W.weights 0 ("model/" ++ key) [0] := rfl
@[local simp] theorem lit_val (key e) : (switch i key).val W e = lit (W.weights i) key := rfl
section
variable [Z : Shape] (z : Z.ok) (hW : Based onceData W)
include z hW
theorem curved {name us l top a b} (v : 0 ≤ one (W.weights i) "inner_cap" ∧ one (W.weights i) "inner_cap" < 2 ^ 44) (L : Ints.Leaves W (peaks i name ⟨top, 16⟩ a b)) (y : ∀ a ∈ curveZeros i name ⟨top, 16⟩, ∀ e, Ok e → a.val W e = 0)
    (r : ∀ q ∈ halfRanges name us ⟨top, 16⟩, q.Holds (W.weights i)) (ok : us = [] ∨ us = [expert]) (hl : List.Forall₂ (· ≤ ·) l (tops us))
    (k : ∀ key ∈ ["gate", "up"], (capped i 1 "words/inner_cap" gaugeFine (us ++ [⟨top, 16⟩, member]) (name ++ key)).Hold W) : Curved (W.weights i) name l top := fun g hg => by
  have e := ok_zero.update (v := ⟨top, 16⟩) hg
  have a := L _ (.tail _ (.head _)) _ e; have p := L _ (List.mem_append_right _ (.head _)) _ e; have b := y _ (.tail _ (.tail _ (.head _))) _ e; have t := (r _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) _ (.cons hg .nil)).1
  values [atMost, onGroup, words, ← String.append_assoc] at a p b t
  refine ⟨curve_of_rooms rfl hW (fun q m => L q (.tail _ (.tail _ (List.mem_append_left _ m)))) y (fun q m => r { q with limbs := 0 } (List.mem_append_right _ (List.mem_map_of_mem m))) hg,
    by by_contra x; nlinarith only [a, b, t, x], by dsimp only; omega, fun j hj key m => ?_⟩
  have := (capped_holds (f := two) (l := l ++ [g, j]) (decide_eq_true ⟨by rcases ok with rfl | rfl <;> simp [expert, member], by rcases ok with rfl | rfl <;> simp, rfl, z.1, by dsimp only; decide⟩) hW (k key m)
    (by rcases List.mem_pair.1 m with rfl | rfl <;> rw [List.append_assoc]; exacts [r _ (.head _), r _ (.tail _ (.head _))]) rfl v (by rw [tops, List.map_append]; exact List.rel_append hl inside) fun _ _ => rfl).2
  simp only [List.append_assoc, List.cons_append, List.nil_append] at this; exact this
omit hW in
theorem val_same {e} (he : Ok e) : parities.val W e = 1 := by
  have a : e hA ≤ Z.p := he _
  have b : e yA ≤ 1 := he _
  have := z.2.2.2.1
  rw [parities, Ex.val_mul, Ex.val_sum, sum_eq_single (e hA / 2) (fun _ _ _ => by simp; omega) (by simp; omega)]
  obtain u | u : e yA = 0 ∨ e yA = 1 := by omega
  all_goals simp [u]; omega
omit z in
theorem reached {k a y} (m : k ∈ ["q", "k"]) (u : Head a y 0 0) (b : W.weights i ("words/" ++ (k ++ "_squared")) [a, y] = 0) (v : 0 ≤ one (W.weights i) "often") (oft : long (W.weights 0) (Z.aim.far + 2) ^ 2 + 9770 * (Z.c + 1 : ℕ) + 2 ^ 23 ≤ one (W.weights i) "often" * 2 ^ 20)
    (rr : Ints.Leaves W (reachRooms i)) (C : ∀ p < 2, ∀ d < 64, ∀ j < 3, ∀ x ≤ Z.c, W ⟨.cell, i, k ++ "/ints_gauge"⟩ ([a, y, p, d] ++ [j, x]) = gauged gaugeFinest (fun l => W.weights i k ([a, y, p, d] ++ l)) j x) :
    let w := W.weights i; let s c := w ("words/" ++ k) [a, y, c]; let R := w ("words/" ++ (k ++ "_reach")) [a, y]
    (k ≠ "q" → Llama.headSquares s (w ("first_" ++ k) [a, y, ·, ·]) ≤ R ^ 2) ∧ ∀ n, Loose (long (W.weights 0) (Z.aim.far + 2) ^ 2 + 2 ^ 23) n → Llama.headSquares s (fun p c => Sized.line codeFinest n fun l => w k ([a, y, p, c] ++ l)) ≤ R ^ 2 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le v
  have hL : long (W.weights 0) (Z.aim.far + 2) ^ 2 + 2 ^ 23 + (Z.c + 1 : ℕ) * 9770 ≤ n * 2 ^ 20 := by rw [← hn]; linarith only [oft]
  have r (b x e) : (rest i ⟨k, Broad.H, pA, cA, channel, b, 1, x⟩).val W e = (Heads.rest i ⟨k, Broad.H, pA, cA, channel, b, n, x⟩).val W e := by
    simp only [rest, single, wordAt, Heads.rest, Heads.reach, Heads.root, Ex.val_sub, Ex.val_add, Ex.val_mul, val_wordOf, hn, Ex.val_num, Ex.val_one]; push_cast; ring
  have q x g := rr x (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, g⟩)
  have a := Heads.of_loose (Q := ⟨k, Broad.H, pA, cA, channel, k = "k", n, 1 - wordAt i (k ++ "_squared") Broad.H⟩) hW (List.forall_mem_cons.2 ⟨by simpa only [atMost, Ex.val_sub, Heads.reach, r] using q _ (.head _),
    List.forall_mem_singleton.2 (by simpa only [atMost, Ex.val_sub, Heads.reach, r] using q _ (.tail _ (.head _)))⟩) (ok_envOf (vs := Broad.H) (l := [a, y]) inside) rfl rfl rfl (by simp) (fun _ _ _ _ => by simpa [wordAt, envOf] using b) hL
    (by have := sq_nonneg (long (W.weights 0) (Z.aim.far + 2)); dsimp only; omega) fun p _ d _ j m' x m'' => by simpa [envOf] using (C p ‹_› d ‹_› j m' x m'')
  simp only [envOf, List.map_cons, List.map_nil, update_self, update_other (u := yA) (v := hA) (by simp), String.append_assoc] at a
  exact ⟨fun e => a.1 (by simp at m ⊢; tauto), a.2⟩
omit z hW in
theorem shares_of (L : Ints.Leaves W (shareRooms i)) (y : ∀ a ∈ flatZeros i, ∀ e, Ok e → a.val W e = 0) : Shares (W.weights i) := by
  simp only [Ints.Leaves, shareRooms, List.cons_append, List.forall_mem_cons] at L
  obtain ⟨a1, a2, a3, s1, s2, s3, s4, s5, s6, s7, a4, -⟩ := L
  replace a2 := a2 _ ok_zero; replace a4 := a4 _ ok_zero; replace y := y _ (.head _) _ ok_zero
  values [atMost, single, wordAt, Ex.val_sum, expert_top, val_model] at a2 a4 y
  refine ⟨⟨fun e he => ?_, by unfold one; omega, y⟩, fun r hr => ?_⟩
  · have a := a1 _ (ok_envOf (vs := [expert]) (l := [e]) inside); have b := a3 _ (ok_envOf (vs := [expert]) (l := [e]) inside)
    simp [atMost, wordAt, single, envOf, one] at a b ⊢; omega
  have E := ok_envOf (vs := [rank]) (l := [r]) inside
  replace s1 := s1 _ E; replace s2 := s2 _ E; replace s3 := s3 _ E; replace s4 := s4 _ E; replace s5 := s5 _ E; replace s6 := s6 _ E; replace s7 := s7 _ E
  have two : ((if r = 0 then 1 else 0) + if r = 1 then 1 else 0 : ℤ) = if r < 2 then 1 else 0 := by split_ifs <;> omega
  simp only [atMost, corner, marked, rowOf, single, wordAt, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_sum] at s1 s2 s3 s4 s5 s6 s7
  simp [envOf, two, -mul_ite, -ite_mul] at s1 s2 s3 s4 s5 s6 s7
  refine ⟨by linarith, by push_cast; linarith, by simp only [one, String.reduceAppend]; linarith, fun s hs q hq => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hq
  simp only [show r < 2 ↔ r ≤ 1 from Nat.lt_succ_iff]
  clear * - s4 s5 s6 s7 hs hq
  rcases hs with rfl | rfl <;> rcases hq with rfl | rfl <;> linarith
end
attribute [local irreducible] Mask.live
theorem floored (c : fits B) (t : tame) (hi : i ≤ layers) (T : family.Tidy w) (f : family.Format w) (up : family.on i w (family.lead i) = 1) (h0 : i ≠ 0) (long : Reach.long) : ∀ k < (shape i w).p + 1, ∀ y < 2, 18 * 8192 * power 0 ≤ w i "words/o" [k, y] := fun k hk y hy => by
  obtain ⟨W, hW, rfl, h⟩ := f
  have L := bounded c t hW T h hi up; generalize shape i W.weights = Z at *
  have := L (atMost "floor" H (.num (18 * 8192 * power 0)) (weight i "words/o" (each H)) 49) (by simp [bounds, h0, Sized.floors, long]) _ ((ok_zero.update (v := hA) (Nat.le_of_lt_succ hk)).update (v := Wide.yA) (Nat.le_of_lt_succ hy))
  simp [atMost, Wide.yA] at this; linarith
/-- **A live layer that passes the one-time proof is sound.** -/
theorem sound (c : fits B) (t : tame) (hi : i ≤ layers) (T : family.Tidy w) (f : family.Format w) (up : family.on i w (family.lead i) = 1) (h0 : i ≠ 0) : @Sound (shape i w) _ (w 0) (w i) := by
  have F := (facts c T f hi up).2 h0
  obtain ⟨W, hW, rfl, h⟩ := f
  have S := shown c hW T h hi; have z := shape_ok i W.weights; have o := roots T i; have C := lines_of c hW T h hi up h0
  have l0 := bounded c t hW T h (Nat.zero_le _) ((T.lead i hi).resolve_left (by omega)).2 _ (.tail _ (.head _)); have L := bounded c t hW T h hi up; have H := blocked c t hW T h hi up h0
  obtain ⟨cz, so, ex, N⟩ := others c t hW T h hi up h0
  have v k n (m : (k, n) ∈ singles i := by simp [singles, h0]) := S.words _ m
  have last := closes c t hW T h hi up (x := single i "end") (fun _ m => by rw [bounds, if_neg h0]; exact .tail _ (List.mem_append_left _ (List.mem_append_right _ m))) (fun _ => val_wordOf ..) (v "end" 56).1
  have bo := ((S.bounds up).2 h0).1; have ro u := (S.routed h0 ((on_is _).trans u)).1
  clear S; generalize shape i W.weights = Z at *
  have R := F.ranges
  simp only [Ints.Leaves, bounds, blockRooms, h0, if_false, List.cons_append, List.nil_append, List.append_assoc, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map] at L H
  obtain ⟨-, c1, oft, c2, c3, rt, far, sc, out, pk, n1, n2, mid, en, -, -, fst, exc, -, ⟨f1, f2, f3, f4, -⟩, hq, hk, li, -, pl⟩ := L; obtain ⟨lo, ld, rr⟩ := H
  have A := And.intro (c1 _ ok_zero) <| And.intro (oft _ ok_zero) <| And.intro (c2 _ ok_zero) <| And.intro (c3 _ ok_zero) <| And.intro (rt _ ok_zero) <| And.intro (pk _ ok_zero) <| And.intro (n1 _ ok_zero) <| And.intro (n2 _ ok_zero) <|
    And.intro (mid _ ok_zero) <| And.intro (en _ ok_zero) <| And.intro (And.intro (fst _ ok_zero) (exc _ ok_zero)) <| And.intro (pl _ (List.mem_append_right _ (.tail _ (.head _))) _ ok_zero) <| And.intro (f1 _ ok_zero) <| And.intro (f2 _ ok_zero) <| And.intro (f3 _ ok_zero) (f4 _ ok_zero)
  values [atMost, single, wordAt, onGroup, val_model, lit_val, Ex.val_sum, sum_const, card_range, nsmul_eq_mul, Sized.channel_top, hA_top, Sized.dense_top, angles_top, rank_top, mul_one, sub_nonneg, ← sq] at A
  clear c1 oft c2 c3 rt pk n1 n2 mid en fst exc f1 f2 f3 f4
  obtain ⟨c1, oft, c2, c3, rt, pk, n1, n2, mid, en, fst, pl', fs⟩ := A
  have nr k m u := And.intro (N k m u _ (.head _) _ ok_zero) (N k m u _ (.tail _ (.head _)) _ ok_zero)
  have s1 u := N "o" (by simp) u _ (.tail _ (.tail _ (.tail _ (.head _)))) _ ok_zero; have s2 u := N "down" (by simp) u _ (.tail _ (.tail _ (.tail _ (.head _)))) _ ok_zero
  values [atMost, single, val_model, sub_nonneg, ← sq] at nr s1 s2
  refine ⟨F, o, fun k m a y p d u => (C k m [a, y, p, d] inside).2, ⟨c1, c2, c3⟩, fst, fun k m => ⟨by revert k; simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using fs, fun u => (nr k m u).imp_right Int.lt_of_add_one_le⟩,
    ⟨fun t ht a ha y hy d hd => ?_, rt⟩, fun k m a y p d u => ?_, fun k m a y u b => ?_, ⟨fun a ha b hb => ?_, fun a ha y hy => ?_⟩, ⟨Int.lt_add_one_of_le pk, fun a ha y hy => ?_⟩, ⟨n1, n2⟩, fun d hd => ?_,
    ⟨fun u => by have := s1 u; simp only [one, String.reduceAppend] at this ⊢; linarith, fun u => by have := s2 u; simp only [one, String.reduceAppend] at this ⊢; linarith⟩, mid,
    (Norm.of_rooms li (has_room 0).2 (by rw [show inner.root = 53 from rfl]; exact (v "inner_floor" 34).2.le.trans ((by decide : (2 : ℤ) ^ 34 ≤ 2 ^ 53 - 1).trans_eq (if_neg (by decide : "inner" ≠ "outer")).symm)) (fun _ => val_wordOf ..) ⟨(v "middle" 56).1, le_rfl⟩ (v "inner_eps" 90).1 ⟨(v "longest" 56).1, (v "gain" 44).1⟩ (Nat.succ_pos _)).1,
    ⟨curved z hW (v "inner_cap" 44) pl cz (fun q m => R q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)))) (.inl rfl) .nil fun k m => bo.of_all (List.mem_append_left _ (List.mem_append_right _ (String.empty_append ▸ List.mem_map_of_mem m))), pl'⟩,
    fun u => ?_, en, by obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0; exact last⟩
  · simpa [atMost, wordAt, envOf, sq] using l0 _ (ok_envOf (vs := [position, angles, yA, cA]) (l := [t, a, y, d]) inside)
  · have E := ok_envOf (vs := Q) (l := [a, y, p, d]) inside
    have H : ∀ q ∈ headRooms i k, 0 ≤ q.a.val W _ := fun q x => by rcases List.mem_pair.1 m with rfl | rfl; exacts [hq q x _ E, hk q x _ E]
    simp only [headRooms, List.forall_mem_cons, atMost, Ex.val_sub, Ex.val_mul, val_same z E, one_mul] at H
    simp [wordAt, single, envOf] at H
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := H
    simp only [one, String.reduceAppend]
    exact ⟨b0, by linarith only [b1], by linarith only [b2], by linarith only [b3], by linarith only [b4], by linarith only [b5], by linarith only [b6], by linarith only [b7]⟩
  · exact reached hW m u b (v "often" 16).1 oft rr fun p _ d _ j m' x m'' => ((C k (List.mem_append_left ["v"] m) [a, y, p, d] inside).1 j m' x m'').1
  · simpa [one, atMost, wordAt, single, envOf] using far _ (ok_envOf (vs := [apart Reach.spans, keysApart]) (l := [a, b]) inside)
  · simpa [one, atMost, wordAt, single, envOf, Ex.val_sum] using sc _ (ok_envOf (vs := Broad.H) (l := [a, y]) inside)
  · have := out _ (ok_envOf (vs := Broad.H) (l := [a, y]) inside); simp [atMost, wordAt, single, envOf, one] at this ⊢; omega
  · have E := ok_envOf (vs := [channel]) (l := [d]) inside
    exact ⟨by simpa [one, lineRoom, atMost, single, envOf, Ex.val_sum, overHeads, sq] using lo _ E, fun u => by simpa [one, secondLine, lineRoom, atMost, single, envOf, Ex.val_sum, overHeads, sq] using so u _ (.head _) _ E,
      by simpa [one, lineRoom, atMost, single, wordAt, envOf, Ex.val_sum, sq] using ld _ E⟩
  obtain ⟨y, L⟩ := ex u
  have P q m := L q (.tail _ (List.mem_append_right _ m))
  exact ⟨shares_of (fun q m => L q (.tail _ m)) y, by simpa [one, atMost, single, onGroup, Ex.val_sum, sq] using P _ (List.mem_append_right _ (.tail _ (.head _))) _ ok_zero, fun x hx =>
    ⟨curved z hW (v "inner_cap" 44) P (fun a m => y a (.tail _ m)) (fun q m => R q (List.mem_append_left _ (List.mem_append_right _ m))) (.inr rfl) inside fun k m => (ro u).of_all (.tail _ (.tail _ (List.mem_map_of_mem (by revert k; simp)))),
      fun d hd => by simpa [one, routedLine, lineRoom, atMost, single, envOf, Ex.val_sum, sq] using L _ (.head _) _ (ok_envOf (vs := [expert, channel]) (l := [x, d]) inside)⟩⟩
end KL.Broad
