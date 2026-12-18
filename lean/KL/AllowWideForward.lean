-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowWideForward.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowWideRanges
/-! Weights in the implementation's format meet the plain conditions (KL/CondWide). -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Allow.WideEq
open KL KL.Spec KL.Ints KL.Broad Finset Function Allow.WideRooms
open KL.Nemotron (each vals_each update_other)
open Llama (pA cA member position)
open Sized (channel dense group told capped model)
open KL.Wide (yA partner apart keysApart)
open Conditions (Everywhere HasBits Unsigned IsSingle innerOver productBound HasRadius ActivationFits SmallCoefficients NormTakes)
open Allow.WideShared (FitAt single_word told_iff holds_iff ev_nil ev_cons innerG Gauged)
attribute [local instance] Llama.Dial.plain
variable [Reach] [Menu.Depth] {U : World} {i : ℕ} {e : Env}
theorem singles_le : ∀ q ∈ Broad.singles i, q.2 ≤ 96 := by unfold Broad.singles; split_ifs <;> decide
theorem singles_of (b : Based boundData U) (h : Broad.once.Hold U) (hi : i ≤ Menu.layers) : Singles (U.weights i) i := fun q k =>
  (told_iff b (singles_le q k)).1 ((h.of_all (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi)))).of_all (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem k)))))
/-- An environment with these values at these axes. -/
scoped macro "env" vs:term "," l:term "as" e:ident he:ident : tactic => `(tactic| (
  obtain ⟨$e, $he, eq⟩ := exists_env (vs := $vs) (l := $l) (List.Nodup.of_map (·.name) (by simp)) (by simp [tops] <;> omega)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
  repeat (have q := And.left eq; replace eq := And.right eq; subst q)
  subst eq))
theorem at_append {a b} : At U e (a ++ b) ↔ At U e a ∧ At U e b := List.forall_mem_append
theorem capped_le [Z : Shape] {G cap} {f : List ℕ → ℤ} {l} (h : Capped G (Z.c + 1) cap fun k => f (l ++ k)) : innerG G f l l ≤ cap := by simpa only [Capped, innerG, sq] using h
attribute [local irreducible] Menu.Mask.live
variable [Served] (b : Based boundData U) (T : family.Tidy U.weights) (h : Broad.once.Hold U)
include b T h
theorem start_of : (@view _ (shape 0 U.weights) U.weights 0).AllowedStart := by
  have Sh := shown fits_ok b T h (Nat.zero_le _); have S := singles_of b h (Nat.zero_le _); let _ := shape 0 U.weights
  refine ⟨start_iff.1 Sh.ranges, fun c hc => (last_is b Sh hc).1.trans (if_congr (by omega) rfl rfl), fun (up : U.weights 0 "mask/wide/family" [0] = 1) => ?_⟩
  have L e (he : Ok e) : At U e (bounds 0) := fun q m => bounded fits_ok tame_ok b T h (Nat.zero_le _) up q m e he
  rw [start_eq rfl] at L; simp only [at_append, start_at S, outer_at S] at L
  refine ⟨?_, fun t (ht : t < Conditions.hiddenPositions Reach.long) a _ y _ k _ => ?_, (L _ ok_zero).2, (L _ ok_zero).1.1⟩
  · have z : ∀ x ∈ (tieZeros 0).map (·.val U fun _ => 0), prime ∣ x := List.forall_mem_map.2 (Sh.ties _ ok_zero).zero
    rw [val_ties T ok_zero] at z; have z := z _ (.tail _ (.head _)); rw [up, one_mul, prime_val] at z
    have le : Menu.width U.weights - 1 < 8192 := (shape_ok 0 U.weights).1
    have s := abs_le.1 (abs_sum_le (n := Menu.width U.weights / 512) (A := 1) (f := fun r => U.weights 0 "words/last" [r]) fun r k => by rcases (last_is b Sh (c := 0) (by omega)).2 r (by omega) with x | x <;> simp_all)
    change ∑ r ∈ range ((Menu.width U.weights - 1 + 1) / 512), U.weights 0 "words/last" [r] = 1
    rw [Nat.sub_add_cancel T.width.2]; omega
  · rw [Allow.ClassKind.positions_eq] at ht; env [position, angles, yA, cA], [t, a, y, k] as e he; exact (L e he).1.2
theorem layer_of (hi : i + 1 ≤ Menu.layers) : Four (U.weights (i + 1)) ∧ (@view _ (shape (i + 1) U.weights) U.weights (i + 1)).Allowed := by
  have h0 := Nat.succ_ne_zero i; have F : family.Format U.weights := ⟨U, b, rfl, h⟩
  have Sh := shown fits_ok b T h hi; have S := singles_of b h hi; have z := shape_ok (i + 1) U.weights
  obtain ⟨four, IR⟩ := range_iff.1 ⟨S, Sh.ranges⟩
  have IB := in_block fits_ok T F hi h0; obtain ⟨k1, k2, k3, k4, ns⟩ := kind T hi h0
  have L := bounded fits_ok tame_ok b T h hi; have H up := blocked fits_ok tame_ok b T h hi up h0; have O up := others fits_ok tame_ok b T h hi up h0
  have C up := lines_of fits_ok b T h hi up h0; have So up := Broad.sound fits_ok tame_ok hi T F up h0; have SB := Sh.bounds; have SR := Sh.routed h0; have R0 := Sh.ranges
  have aim : (shape (i + 1) U.weights).aim = .whole := rfl
  clear Sh; generalize shape (i + 1) U.weights = Z at *
  have R := ranges_at z R0; wordsOf S as wd
  refine ⟨four, IR, fun k m (u : family.on (i + 1) U.weights k = 1) => ((IB k m).resolve_left (by omega)).2.1, fun up => ?_, fun (ex : family.on (i + 1) U.weights "experts" = 1) => ?_⟩
  · replace L e (he : Ok e) : At U e (bounds (i + 1)) := fun q m => L up q m e he
    rw [bounds_eq aim] at L; simp only [at_append] at L
    have M e he := (misc_at S aim).1 (L e he).1.1.1.1.1.1; have m19 := (number_at S).1 (L _ ok_zero).1.1.1.1.2; have P e he := (peaks_at S).1.1 (L e he).2
    obtain ⟨m1, m2, m3, m4, m5, m6, -, -, -, m10, m11, m12, m13, m14, m15, m16, m17, m18⟩ := M _ ok_zero
    obtain ⟨cz, so, -, N⟩ := O up; replace So := So up; have bo := ((SB up).2 h0).1
    replace N k m u := (norm_at S m).1 fun q x => N k m u q x _ ok_zero
    have Ln e he := (lines_at S).1.1 fun q m => H up q (List.mem_of_mem_take m) e he
    have head k (m : k ∈ ["q", "k"]) a (ha : a < Z.p + 1) y (hy : y < 2) : (view U.weights (i + 1)).HeadFits k a y (firstOf (view U.weights (i + 1)) k) := by
      have A e he := (head_at S z he R m (ns k (List.mem_append_left ["o", "down"] m))).1 fun q x => (L e he).1.1.1.2 q (List.mem_flatMap.2 ⟨k, m, x⟩)
      refine (headFits_iff ..).2 ⟨fun ⟨p, c⟩ x => ?_, ⟨Allow.WideShared.rootOf U (i + 1) k [a, y], fun ⟨p, c⟩ x ⟨p', c'⟩ x' => ?_⟩, ?_⟩
      · simp only [mem_product, mem_range] at x; env [hA, yA, pA, cA], [a, y, p, c] as e he; exact (A e he).1
      · simp only [mem_product, mem_range] at x x'; env [hA, yA, pA, cA, pB, cB], [a, y, p, c, p', c'] as e he
        have hm : headOf (i + 1) k ∈ Broad.heads (i + 1) := List.mem_map_of_mem m
        constructor
        · have d j (l : j ≤ 5) : 0 ≤ U ⟨.cell, i + 1, k ++ "/root"⟩ [j, e hA, e yA, e pA, e cA, e pB, e cB] ∧ U ⟨.cell, i + 1, k ++ "/root"⟩ [j, e hA, e yA, e pA, e cA, e pB, e cB] ≤ 127 := by
            simpa [Heads.limbs] using (bo.of_all (.head _) _ (he.update (v := Nemotron.Axis.limb 6) l)).within _ (List.mem_map_of_mem hm)
          have d := And.intro (d 0 (by omega)) <| And.intro (d 1 (by omega)) <| And.intro (d 2 (by omega)) <| And.intro (d 3 (by omega)) <| And.intro (d 4 (by omega)) (d 5 le_rfl)
          simp only [Allow.WideShared.rootOf, sum_range_succ, sum_range_zero, List.cons_append, List.nil_append]; clear * - d; omega
        have v := val_rest S m b he fun p hp c hc j hj x hx => by rw [one_mul]; exact ((C up k (List.mem_append_left ["v"] m) [e hA, e yA, p, c] (by simp [tops]; omega)).1 j hj x hx).1
        have q x g := H up x (.tail _ (.tail _ (List.mem_flatMap.2 ⟨_, hm, g⟩))) e he
        have q1 := Allow.WideShared.le_of_atMost (q _ (.head _)); have q2 := Allow.WideShared.le_of_atMost (q _ (.tail _ (.head _)))
        have r : ((16 : Ex) * (headOf (i + 1) k).reach (i + 1)).val U e = 16 * (view U.weights (i + 1)).words (k ++ "_reach") [e hA, e yA] := by wv [Heads.reach, Conditions.Wide.Layer.words, String.append_assoc]
        rw [r] at q1 q2; rw [Ex.val_sub, Ex.val_zero] at q2; dsimp only at v; rw [← v]; exact abs_le.2 ⟨by linarith only [q2], q1⟩
      · env [hA, yA], [a, y] as e he; exact (A e he).2
    refine ⟨fun k m => ⟨m19 k m, fun (u : family.on (i + 1) U.weights k = 1) => ⟨?_, (N k m u).1, (N k m u).2.1⟩⟩, ⟨⟨m2, m3, m4, m17, m18, m10⟩, ⟨?_, m6, fun a (ha : a < Conditions.hiddenPositions Reach.long / 32) c _ => ?_⟩, fun a (ha : a < Z.p + 1) y hy => ?_⟩, ⟨m5, fun g hg => ?_, (P _ ok_zero).2.2⟩,
      ⟨m11, m12⟩, ⟨fun c (_ : c < Z.c + 1) => ?_, fun c (_ : c < Z.c + 1) => ?_⟩, fun u c (_ : c < Z.c + 1) => ?_, fun u => ((N "down" (by simp) u).2.2.2 rfl).2, ⟨m13, m14, m15, m16⟩,
      ((inner_at S).1 (L _ ok_zero).1.1.2).1, ?_, m1⟩
    · have := ((IB k m).resolve_left (by omega)).2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl <;> simp only [String.reduceAppend, wd] at this <;> exact this
    · have := So.facts.pick; simp only [wd] at this; simpa only [sum_range_succ, sum_range_zero, zero_add, Conditions.Wide.Layer.number, Conditions.Wide.Layer.words, String.reduceAppend] using this
    · rw [Allow.ClassKind.spans_eq] at ha; env [apart Reach.spans, keysApart], [a, c] as e he; exact (M e he).2.2.2.2.2.2.1
    · refine ⟨head "q" (by simp) a ha y hy, head "k" (by simp) a ha y hy, firsts_iff.1 (fun r m => So.facts.ranges r (List.mem_append_right _ m)) a ha y hy, fun k m p hp c hc => ?_, ?_⟩
      · have := capped_le (So.caps k m a y p c ⟨ha, hy, hp, hc⟩); simp only [Broad.one, String.reduceAppend, wd] at this; exact this
      · env [hA, yA], [a, y] as e he; exact ⟨(M e he).2.2.2.2.2.2.2.1, (M e he).2.2.2.2.2.2.2.2.1, floor_at.1 (L e he).1.1.1.1.1.2⟩
    · replace hg : g ≤ Z.n := Nat.le_of_lt_succ (mem_range.1 hg)
      refine ⟨fun j _ => ?_, Allow.WideShared.activation_of (g := dense) b rfl (fun q m e he => (P e he).1 q (.tail _ m)) (fun q m => Sized.unswitch (SB up).1 (fun _ => up) q
        (by rw [bounds_eq aim]; exact List.mem_append_right _ (.tail _ (List.mem_append_left _ m)))) IR.2.2.2.1 z.2.1 cz hg, ?_, fun k m j hj => ?_⟩
      · env [dense, three], [g, j] as e he; have := (P e he).1 _ (.head _); rw [Allow.WideShared.val_silu rfl he] at this; exact sub_nonneg.1 this
      · env [dense], [g] as e he; exact (P e he).2.1
      · have := capped_le (l := [g, j]) ((So.plain.1 g hg).2.2.2 j hj k m); simp only [Broad.one, String.reduceAppend, wd] at this; exact this
    · env [channel], [c] as e he; exact (Ln e he).1
    · env [channel], [c] as e he; exact (Ln e he).2
    · env [channel], [c] as e he; exact (lines_at S).2.1.1 fun q m => so u q m e he
    · have := (outer_at S).1 (L _ ok_zero).1.2; wv [wd] at this; exact this
  have up : family.on (i + 1) U.weights "block" = 1 := by omega
  obtain ⟨fz, L⟩ := (O up).2.2.1 ex; replace So := (So up).routed ex
  have A e (he : Ok e) : At U e (shareRooms (i + 1)) := fun q m => L q (.tail _ m) e he
  rw [share_eq] at A; simp only [at_append] at A
  have M e he := (share_at S aim).1 (A e he).1; have P e he := (peaks_at S).2.1 (A e he).2
  refine ⟨?_, (M _ ok_zero).2.1, fun r _ => ?_, mul_eq_zero.1 ((zeros_at S).2.symm.trans (fz _ (.head _) _ ok_zero)), (P _ ok_zero).2.2, fun x (hx : x < Z.e + 1) => ⟨?_, ?_, fun g hg => ?_, fun c (_ : c < Z.c + 1) => ?_⟩⟩
  · have := (M _ ok_zero).2.2.2.2.2.2.2.2.2.2.1; by_contra n; rw [not_le] at n; nlinarith only [this, n]
  · env [rank], [r] as e he; obtain ⟨-, -, -, a1, a2, a3, a4, a5, a6, a7, -⟩ := M e he
    exact ⟨a1, a2, a3, by simp only [List.forall_mem_cons]; exact ⟨⟨a4, a5, nofun⟩, ⟨a6, a7, nofun⟩, nofun⟩⟩
  · env [expert], [x] as e he; exact (M e he).1
  · env [expert], [x] as e he; exact (M e he).2.2.1
  · replace hg : g ≤ Z.r := Nat.le_of_lt_succ hg
    refine ⟨fun j _ => ?_, Allow.WideShared.activation_of (g := group) b rfl (fun q m e he => (P e he).1 q (.tail _ m)) (fun q m => Sized.unswitch (SR ex).2 (fun _ => ex) q
      (by rw [share_eq]; exact List.mem_append_right _ (.tail _ (List.mem_append_left _ m)))) IR.2.2.2.2 z.2.2.1 (fun a m => fz a (.tail _ m)) hg, ?_, fun k m j hj => ?_⟩
    · env [group, three], [g, j] as e he; have := (P e he).1 _ (.head _); rw [Allow.WideShared.val_silu rfl he] at this; exact sub_nonneg.1 this
    · env [group], [g] as e he; exact (P e he).2.1
    · have := capped_le (l := [x, g, j]) (((So.2.2 x hx).1 g hg).2.2.2 j hj k m); simp only [Broad.one, String.reduceAppend, wd] at this; exact this
  · env [expert, channel], [x, c] as e he; exact (lines_at S).2.2.1 (List.forall_mem_singleton.2 (L _ (.head _) e he))
omit b T h in
theorem own_of {w : Tensors} (T : family.Tidy w) (f : family.Format w) : Own w := fun i hi => by
  obtain ⟨U, b, rfl, h⟩ := f
  obtain _ | i := i
  exacts [⟨singles_of b h hi, start_of b T h⟩, layer_of b T h hi]
end Allow.WideEq
