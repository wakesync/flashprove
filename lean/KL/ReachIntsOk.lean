-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachIntsOk.lean: the integer family on dealt requests pays its debts for soundness (after MenuIntsForced and MenuIntsSizes). -/
import KL.ReachIntsSizes
import KL.ReachJoinOk
set_option linter.unusedSectionVars false
namespace KL.Reach.Int
open Finset Function Spec KL.Ints Nemotron Sized Deal
open Llama (Dial pA cA angle)
open Menu (Family layers wide Mask)
attribute [local instance] Reach.far
variable {c : Cells} {W W' : World} {e : Env} {i a s r t : ℕ} {X : ℕ → Ints.Row} {m w : Ints.Layer} {D : Data}
theorem wide_small {b q} (h : Bits b 35) (hq : -2 ^ 88 ≤ q ∧ q ≤ 2 ^ 88) : |2 ^ 35 * q - (2 ^ (35 - 1) - spell b 0 35)| ≤ 2 ^ 126 := by have := h.spell 0 35; rw [abs_le]; omega
section
variable [Z : Shape]
theorem query_one {F} : (queryTable i).One D F := fun W W' e _ _ _ _ same h h' k hk => by
  have z := h.zero _ (.head _); have z' := h'.zero _ (.head _); have b := (tab_at h).1; have b' := (tab_at h').1
  have y := Every.Device.apart same (turnedQ i) (by simp +contextual [turnedQ, turnedBy, wordOf, angle, byPosition, byChunk, byNext, datum, or_imp]) e
  values [Ints.rounded, y] at z z'
  have := abs_le.1 (wide_small b (h.within _ (.head _))); have := abs_le.1 (wide_small b' (h'.within _ (.head _)))
  values [honest] at *
  have := zero_of_le (z.sub z') (by omega) (by omega); have := b.spell 0 35; have := b'.spell 0 35
  exact (b.inj (k := k) b' (first := 0) (n := 35) (by omega) (by omega) (by rwa [zero_add]) :)
variable (F : Facts m w) (hot : ∀ j < 32, 0 ≤ m "words/warm" [j] ∧ m "words/warm" [j] ≤ 2764) (ht : t < 2 ^ 17)
include F hot ht
theorem warmed_le {y p d x} (hp : p < 2) (hd : d < 64) (hy : ∀ p < 2, |y p| ≤ 2 ^ 29) (hx : |x| ≤ 2 ^ 16) : |x * warmed m w t y p d| ≤ 2 ^ 35 * 2 ^ 36 := by
  have k := F.turn (t % 8192) (Nat.mod_lt _ (by omega)) d hd; have := hot ((t + 1) / 8192 % 32) (by omega); have := abs_le.1 k.1; have := abs_le.1 k.2
  refine (abs_mul_le hx (abs_add_le' (abs_mul_le (A := 2 ^ 24) ?_ (hy p hp)) (abs_mul_le (A := 2 ^ 24) ?_ (B := 2 ^ 29) (by split_ifs <;> (try rw [abs_neg]) <;> apply hy <;> omega)))).trans (by norm_num)
  all_goals rcases F.turns with u | u <;> rw [u, abs_le] <;> omega
theorem score_le {g h r} (hg : g < Z.g + 1) (hh : h < Z.h + 1) : |score m w X t g h r| ≤ 2 ^ 126 :=
  (abs_mul_le F.boost (abs_sum_le fun _ hp => abs_sum_le fun d hd => abs_mul_le (abs_round (warmed_le F hot ht hp hd (fun _ m => F.sums X t hg hh m hd) (F.scaleQ g hg h hh d hd)))
    (abs_round (A := 2 ^ 36) ((F.rotated (Nat.mod_lt r (by decide)) hp hd (fun _ m => F.opened X r (by simp) hh m hd) (F.scaleK h hh d hd)).trans (by decide))))).trans (by norm_num)
end
variable [Z : Shape] [Deal] (ok : Deal.ok) (hW : Based Deal.data W) (H : Here room a s r e)
include ok hW H
theorem val_opened (key) (h : (sumsOf room i key [hA, pA, cA]).val W e = Sized.sums (W.weights i) X key (time a s r) [e hA, e pA, e cA]) : (openedOf i key).val W e = opened (W.weights i) X key (time a s r) [e hA, e pA, e cA] := by
  values [openedOf, val_opening hW H.ok, H.card, H.slot, H.row, h, opened]
  split_ifs <;> simp
theorem val_turned {y z : ℕ → ℤ} (hy : ∀ p < 2, W ⟨.cell, i, "q/sum"⟩ [a, s, r, e gA, e hA, p, e cA] = y p) (hz : ∀ p < 2, W ⟨.cell, i, "k/sum"⟩ [a, s, r, e hA, p, e cA] = z p) :
    (turnedQ i).val W e = W.weights i "words/q" [e gA, e hA, e cA] * warmed (W.weights 0) (W.weights i) (time a s r) y (e pA) (e cA) ∧
    (turnedK i).val W e = W.weights i "words/k" [e hA, e cA] * rotated (W.weights 0) (W.weights i) (time a s r % 8192) z (e pA) (e cA) := by
  have p := (place H.ok).2.2; rw [H.row] at p
  have an (key) : (angle room 0 key [cA]).val W e = W.weights 0 key [r, e cA] := by rw [← H.row]; simp [angle, byPosition, row]
  have hp : e pA < 2 := Nat.lt_succ_of_le (H.ok pA)
  values [turnedQ, turnedK, turnedBy, String.reduceAppend, H.tok, an, val_byNext ok hW H.ok, H.card, H.slot, H.row, warmed, rotated, time_is p, hy _ hp, hz _ hp, hy 0 (by omega), hy 1 (by omega), hz 0 (by omega), hz 1 (by omega)]
  rcases (show e pA = 0 ∨ e pA = 1 by omega) with p | p <;> simp [p]
theorem project_forced (F : Facts (W.weights 0) (W.weights i)) (hot : ∀ j < 32, 0 ≤ W.weights 0 "words/warm" [j] ∧ W.weights 0 "words/warm" [j] ≤ 2764) (hq : (queryTable i).own.Hold W) (hk' : (keyTable i).own.Hold W) (h : (project i).Hold W)
    (hf : ∀ j < codeFinest.length, ∀ d < Z.c + 1, W ⟨.cell, i - 1, "stream/features"⟩ [a, s, r, j, d] = codeFinest.feature ((X (time a s r)).code d / 8) j) : let t := time a s r
    ∀ g < Z.g + 1, ∀ h < Z.h + 1, ∀ p < 2, ∀ d < 64, W ⟨.cell, i, "q"⟩ [a, s, r, g, h, p, d] = query (W.weights 0) (W.weights i) X t g h p d ∧ W ⟨.cell, i, "k"⟩ [a, s, r, h, p, d] = key (W.weights 0) (W.weights i) X t h p d ∧
      W ⟨.cell, i, "v"⟩ [a, s, r, h, p, d] = value (W.weights i) X t h p d := fun g hg k hk => by
  have tl : time a s r < 2 ^ 17 := by have := clock_lt ok H.ok; rw [clock, H.card, H.slot, H.row] at this; omega
  have at4 (p) (hp : p < 2) (d) (hd : d < 64) : ∃ e, Here room a s r e ∧ e gA = g ∧ e hA = k ∧ e pA = p ∧ e cA = d :=
    ⟨_, (((H.update gA (i := g) (by simp; omega)).update hA (i := k) (by simp; omega)).update pA (i := p) (by simp; omega)).update cA (i := d) (by simp; omega), by simp⟩
  have sm {e} (H : Here room a s r e) (key) {us} (ho) : (sumsOf room i key us).val W e = Sized.sums (W.weights i) X key (time a s r) (us.map e) := val_line H (by decide) ho hf
  have op {e} (H : Here room a s r e) (key) := val_opened (X := X) ok hW H key (sm H key (us := [hA, pA, cA]) (by simp))
  have st (p) (hp : p < 2) (d) (hd : d < 64) : W ⟨.cell, i, "q/sum"⟩ [a, s, r, g, k, p, d] = Sized.sums (W.weights i) X "q" (time a s r) [g, k, p, d] ∧ W ⟨.cell, i, "k/sum"⟩ [a, s, r, k, p, d] = opened (W.weights i) X "k" (time a s r) [k, p, d] := by
    obtain ⟨e, H, rfl, rfl, rfl, rfl⟩ := at4 p hp d hd
    have z : Zero _ W e := (h e H.ok).zero
    values [project, H.tok, op H, sm H "q" (us := [gA, hA, pA, cA]) (by simp)] at z
    exact ⟨eq_of_small z.1 (hW.small ..) ((F.sums X _ hg hk hp hd).trans (by norm_num)), eq_of_small z.2.1 (hW.small ..) ((F.opened X _ (by simp) hk hp hd).trans (by norm_num))⟩
  intro p hp d hd
  obtain ⟨e, H, rfl, rfl, rfl, rfl⟩ := at4 p hp d hd
  obtain ⟨tq, tk⟩ := val_turned ok hW H (fun p m => (st p m _ hd).1) fun p m => (st p m _ hd).2
  have kv := keys_forced (hk' e H.ok) (by omega) (tk ▸ (F.rotated (Nat.mod_lt _ (by decide)) hp hd (fun _ m => F.opened X _ (by simp) hk m hd) (F.scaleK _ hk _ hd)).trans (by decide)) (op H "v" ▸ (F.opened X _ (by simp) hk hp hd).trans (by norm_num))
  have z : Zero _ W e := (h e H.ok).zero
  have q := (hq e H.ok).zero _ (.head _); have b := (tab_at (hq e H.ok)).1; have b1 := abs_le.1 (wide_small b ((hq e H.ok).within _ (.head _)))
  have := abs_le.1 (warmed_le F hot tl hp hd (fun _ m => F.sums X (time a s r) hg hk m hd) (F.scaleQ _ hg _ hk _ hd))
  values [project, H.tok, op H, tq, tk, keyTable, Ints.keys, tab, Nat.reduceAdd, Ints.rounded, honest] at z q kv b b1 ⊢
  have := clamp_range (round (opened (W.weights i) X "v" (time a s r) [e hA, e pA, e cA]) 8 + 2 ^ 14) 9 6
  rw [kv.2] at z
  exact ⟨round_eq b (sub_eq_zero.1 (zero_of_le q (by omega) (by omega))), kv.1, eq_of_small z.2.2 (hW.small ..) (by rw [value, abs_le]; omega)⟩
omit hW
theorem middle_forced (f : fair c) (hW : Based (tiles room ++ Deal.data) W) (F : Facts (W.weights 0) (W.weights i)) (hot : ∀ j < 32, 0 ≤ W.weights 0 "words/warm" [j] ∧ W.weights 0 "words/warm" [j] ≤ 2764) (h0 : i ≠ 0) (h : (layer c i).Hold W)
    (sw : W.weights i "mask/ints/far" [0] = if isFar (W.weights i) then 1 else 0) (hf : isFar (W.weights i) → (farAll c i).Hold W) (up : ∀ e, (awake (i - 1)).val W e = 1)
    (ft : Each (request a) (time a s r + 1) fun b x k t => ∀ j < codeFinest.length, ∀ d < Z.c + 1, W ⟨.cell, i - 1, "stream/features"⟩ [b, x, k, j, d] = codeFinest.feature ((X t).code d / 8) j) (hX : (outer (i - 1)).Carried W (i - 1) a s r (X (time a s r))) :
    ∀ d < Z.c + 1, W ⟨.cell, i, "middle"⟩ [a, s, r, d] = middle c (W.weights 0) (W.weights i) X (time a s r) d ∧ |middle c (W.weights 0) (W.weights i) X (time a s r) d| ≤ 2 ^ 63 := by
  let _ := dial c
  rw [layer, if_neg h0] at h
  have p := place H.ok; rw [H.card, H.slot, H.row] at p
  have tl : time a s r < 2 ^ 17 := by have := clock_lt ok H.ok; rw [clock, H.card, H.slot, H.row] at this; omega
  have oi : (outer (i - 1)).width = Z.c + 1 := rfl
  have pr := Each.of (ρ := request a) (n := time a s r + 1) (P := fun b x k t => ∀ g < Z.g + 1, ∀ h < Z.h + 1, ∀ p < 2, ∀ d < 64, W ⟨.cell, i, "q"⟩ [b, x, k, g, h, p, d] = query (W.weights 0) (W.weights i) X t g h p d ∧
      W ⟨.cell, i, "k"⟩ [b, x, k, h, p, d] = key (W.weights 0) (W.weights i) X t h p d ∧ W ⟨.cell, i, "v"⟩ [b, x, k, h, p, d] = value (W.weights i) X t h p d) fun e b x k A H =>
    project_forced ok (hW.mono (List.subset_append_right ..)) H F hot (h.of_all (.tail _ (.head _))) (h.of_all (.tail _ (.tail _ (.head _)))) (h.of_all (.tail _ (.tail _ (.tail _ (.head _))))) (by have := ft.at A; rwa [clock, H.card, H.slot, H.row] at this)
  have vl {t h p d} : |value (W.weights i) X t h p d| ≤ 2 ^ 15 := value_le.trans (by norm_num)
  have att {e} (H : Here room a s r e) := have ⟨hg, hh, hp, hd⟩ : e gA < Z.g + 1 ∧ e hA < Z.h + 1 ∧ e pA < 2 ∧ e cA < 64 := ⟨Nat.lt_succ_of_le (H.ok gA), Nat.lt_succ_of_le (H.ok hA), Nat.lt_succ_of_le (H.ok pA), Nat.lt_succ_of_le (H.ok cA)⟩
    attends_forced f ok hW (h.of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (fun _ => sw) hf H (S := score (W.weights 0) (W.weights i) X (time a s r) (e gA) (e hA)) (V := (value (W.weights i) X · (e hA) (e pA) (e cA)))
      (fun b u x v k y z l => ⟨⟨congrArg _ (sum_congr rfl fun p' m => sum_congr rfl fun d m' => by
        rw [(pr a p.1 s p.2.1 r p.2.2 rfl (by omega) _ hg _ hh _ (mem_range.1 m) _ (mem_range.1 m')).1, (pr b u x v k y z l _ hg _ hh _ (mem_range.1 m) _ (mem_range.1 m')).2.1]), score_le F hot tl hg hh⟩, (pr b u x v k y z l _ hg _ hh _ hp _ hd).2.2, vl⟩)
      (fun _ => vl) (F.scaleO _ hg _ hh)
  have att (g) (hg : g < Z.g + 1) (k) (hk : k < Z.h + 1) (p) (hp : p < 2) (d) (hd : d < 64) := by
    have := att ((((H.update gA (i := g) (by simp; omega)).update hA (i := k) (by simp; omega)).update pA (i := p) (by simp; omega)).update cA (i := d) (by simp; omega))
    simp at this
    exact this
  intro d hd
  have b : |middle c (W.weights 0) (W.weights i) X (time a s r) d| ≤ 2 ^ 63 := (abs_add_le' (abs_mul_le hX.carry.2 (hX.code d (by omega) ▸ abs_sixteenths (hX.bits d (by omega)))) (abs_mul_le F.weight
    (sum_le F.ok.2.1 fun g hg => sum_le F.ok.2.2.1 fun k hk => abs_sum_le fun p hp => abs_sum_le fun j hj => abs_mul_le (att g hg k hk p hp j hj).2 (F.o d hd g hg k hk p hp j hj)))).trans (by norm_num)
  have H := H.update channel (i := d) (by simp; omega)
  have z := (h.of_all (R := block room i) (by simp) _ H.ok).zero _ (.head _)
  have sm : (((held i "o/value" (tok room [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]).val W _ = ∑ g ∈ range (Z.g + 1), ∑ h ∈ range (Z.h + 1), ∑ p ∈ range 2, ∑ k ∈ range 64,
      attended c (isFar (W.weights i)) (W.weights i "words/o" [g, h]) (score (W.weights 0) (W.weights i) X (time a s r) g h) (value (W.weights i) X · h p k) (time a s r) * W.weights i "o" [d, g, h, p, k] :=
    H.sum gA rfl fun g hg H => H.sum hA rfl fun k hk H => H.sum pA rfl fun p hp H => H.sum cA rfl fun j hj H => by
      values [List.foldr_nil, H.tok]
      simp [(att g hg k hk p hp j hj).1]
  values [Sized.output, up, one_mul, sm, H.tok, hX.carry.1, hX.x d (by omega)] at z
  exact ⟨eq_of_small z (hW.small ..) (b.trans (by norm_num)), b⟩
end KL.Reach.Int
namespace KL.Reach.Int
open Finset Function Spec KL.Ints Nemotron Sized Deal
open Llama (Dial pA cA)
open Menu (Family layers wide Mask)
attribute [local instance] Reach.far
variable {c : Cells} [Deal] [Menu.Depth] {W : World} {i : ℕ} {w : Tensors}
attribute [local irreducible] Mask.live
theorem kinds_fit (k : fits c) (hi : i ≤ layers) : ∀ q ∈ kinds c i, q.1.takes q.2.2 ∧ ∀ t ∈ q.2.1, q.1.under t ∧ ∀ m ∈ t.cell.table :: t.inner, m.kind = .cell := fun q m =>
  (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true k).2.2 i (List.mem_range.2 (Nat.lt_succ_of_le hi)))).1 q m)).imp_right fun a t m => of_decide_eq_true (List.all_eq_true.1 a t m)
theorem opened_rules (k : fits c) (T : (family c).Tidy W.weights) (hi : i ≤ layers) (up : (family c).on i W.weights ((family c).lead i) = 1) (h : ((family c).rules room i).Hold W) : let _ := shape i W.weights
    (layer c i).Hold W ∧ (i ≠ 0 → (isFar (W.weights i) → (farAll c i).Hold W) ∧ (W.weights i "mask/ints/plain" [0] = 1 → (inner.inner room i none).own.Hold W) ∧ (W.weights i "mask/ints/experts" [0] = 1 → (routing room i).Hold W)) := by
  let _ := dial c
  have x q m := And.intro (kinds_fit k hi q m).1 ((h.of_all (List.mem_map_of_mem m)).of_all (.head _))
  have n := natural (c := c) (shape i W.weights) i; have n' := Sized.natural (B := room) (d := dial c) (.inr ⟨rfl, .inr rfl⟩) (shape i W.weights) i; have T' := tidy_old T
  refine ⟨n.1.2 ▸ Masks.hold (K := beneath (Sized.whole i) (awake i)) (whole_lives T' hi up 0) (fun _ _ => (val_awake _).trans up) (x _ (.head _)).1 (x _ (.head _)).2, fun h0 => ?_⟩
  have z := far_is T hi h0
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have f := x _ (.tail _ (.head _)); have a := x _ (.tail _ (.tail _ (.head _))); have b := x _ (.tail _ (.tail _ (.tail _ (.head _))))
  exact ⟨fun u => n.2.2 ▸ Masks.hold (far_lives T hi h0 (z.2 u) (switch _ "far")) (fun _ _ => z.1.trans (if_pos u)) f.1 f.2, fun u => n'.2.1 ▸ Masks.hold (wide_lives T' (switch _ "plain")) (fun _ _ => u) a.1 a.2,
    fun u => n'.2.2.2.2 ▸ Masks.hold (part_lives T' hi h0 ((on_is _).trans u) (switch _ "experts")) (fun _ _ => u) b.1 b.2⟩
/-- **The integer family pays its debts for soundness.** -/
theorem dealt (f : fair c) (ok : Deal.ok) (k : fits c) (same : Menu.tileData room = tiles room) : Dealt (family c) := by
  let _ := dial c; have k0 := (of_decide_eq_true k).1; have _ : Dial.Sound := ⟨fun _ e => Option.some.inj e ▸ (of_decide_eq_true f).1⟩; have _ : Sized.Halved room := @Folds.mk _ (Sized.folded room) _ fun _ => ⟨rfl, le_rfl⟩
  refine ⟨fun W b _ h => ⟨W, b, rfl, h⟩, fun i hi t m => ?_, fun W u ρ n d based T fm deep h S hu e he => ?_, fun W e _ i _ z => ⟨rfl, by simp [family, Sized.family, spilled, (val_awake e).trans z]⟩, rfl, rfl⟩
  · obtain ⟨q, y, m⟩ := List.mem_flatMap.1 m
    obtain ⟨t, m', rfl⟩ := List.mem_map.1 m; replace m := m'
    refine Masks.one ((kinds_fit k hi q y).2 t m).1 ((kinds_fit k hi q y).2 t m).2 fun w ⟨T, fm⟩ => ?_
    have n := natural (c := c) (shape i w) i; have n' := Sized.natural (B := room) (d := dial c) (.inr ⟨rfl, .inr rfl⟩) (shape i w) i; have T' := tidy_old T; have F := facts k0 T' (format_old fm) hi; have z := shape_ok i w; let Z := shape i w
    rcases List.mem_cons.1 y with rfl | y
    · refine (T.lead i hi).imp (fun z W x e _ => (val_awake e).trans (x ▸ z)) fun u => ⟨Z.top Z.n, fun W x => by subst x; exact ⟨whole_lives T' hi u.1 0, fun e _ => (val_awake e).trans u.1⟩, ?_⟩
      have old := tables_one (B := room) (D := Menu.tileData room ++ (family c).data room) z (F u.1).2
      replace m := n.1.1 ▸ List.mem_map_of_mem (f := Tab.to ((beneath (Sized.whole i) 0).sized (Z.top Z.n))) m
      refine (List.mem_cons.1 m).elim (fun m => (congrArg (Tab.One · _ _) m).mpr (old _ (.head _))) fun m => ?_
      split_ifs at m with h0; · cases m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with m | m | m | m | m <;> refine (congrArg (Tab.One · _ _) m).mpr ?_
      exacts [query_one, keys_one (by omega) (Llama.apart (by simp [turnedK, turnedBy, openedOf, opening, sumsOf, Ints.keys, tab, Ints.cell, wordOf, Llama.angle, byPosition])), near_one f, output_one, old _ (by simp [Sized.tables, h0])]
    split_ifs at y with h0; · cases y
    have kd := kind (W := ofWeights w) T' hi h0; have fr := far_is T hi h0
    rw [Menu.Family.lead, if_neg h0] at F
    rcases List.mem_cons.1 y with rfl | y
    · by_cases u : isFar (w i); swap; · exact .inl fun W x e _ => (x ▸ fr.1).trans (if_neg (x ▸ u))
      refine .inr ⟨Z.top Z.n, fun W x => by subst x; exact ⟨far_lives T hi h0 (fr.2 u) _, fun e _ => fr.1.trans (if_pos u)⟩, ?_⟩
      obtain ⟨l, -, m⟩ := List.mem_map.1 (n.2.1 ▸ List.mem_map_of_mem (f := Tab.to ((beneath farMasks 0).sized (Z.top Z.n))) m)
      exact (congrArg (Tab.One · _ _) m).mp (far_one f)
    rw [Sized.kinds, if_neg h0] at y
    rcases List.mem_pair.1 y with rfl | rfl
    · obtain rfl := List.mem_singleton.1 m
      exact kd.2.1.imp (fun z W x e _ => (val_switch ..).trans (x ▸ z)) fun u => ⟨Z.top 0, fun W x => by subst x; exact ⟨wide_lives T' _, fun e _ => (val_switch ..).trans u⟩,
        n'.2.1.symm ▸ Norm.inner_one (of_decide_eq_true (norms_ok z 0).2).1 rfl nofun⟩
    refine kd.2.2.1.imp (fun z W x e _ => (val_switch ..).trans (x ▸ z)) fun u => ⟨Z.top Z.r, fun W x => by subst x; exact ⟨part_lives T' hi h0 u _, fun e _ => (val_switch ..).trans u⟩, ?_⟩
    rcases List.mem_pair.1 m with rfl | rfl
    · exact n'.2.2.1.symm ▸ Tab.One.as (Norm.inner_one (of_decide_eq_true (norms_ok z 0).2).1 rfl fun x m _ m' => by cases m; rw [names_form m']; simp [Llama.shares, Ints.cell]) (Equiv.injective _)
    · exact n'.2.2.2.1.symm ▸ neurons_one (.inr rfl) (by simp [neurons, tab, Ints.cell]) fun _ e he h => by
        rw [Ix.val_one, h]; exact (((F (show Sized.family.on i (ofWeights w).weights "block" = 1 by omega)).2 h0).routed ((on_is _).symm.trans u) 0 (by omega)).2.times _ (he group)
  have T' := tidy_old T; have fm' := format_old fm; have S' : Sized.family.Streamed room W := S
  have hW : Based (tiles room ++ Deal.data) W := (same ▸ based).mono (List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ (List.mem_append_right _ m)⟩)
  have up (i) (hi : i ≤ d) := (deep.2 i (hi.trans deep.1)).trans (if_pos hi)
  have every (i) : i ≤ d → Each ρ n fun a s r t => (@outer (shape i W.weights) i).Carried W i a s r (rows c W.weights u i t) := by
    induction i with
    | zero =>
      refine fun hi => .of fun e a s r A H => ?_
      have F := (facts k0 T' fm' (Nat.zero_le _) (up 0 hi)).1; let _ := shape 0 W.weights; have x := hu.at A; rw [clock, H.card, H.slot, H.row] at x
      exact Norm.outer_forced (norms_ok (shape_ok ..) 0).1 hW F.1 F.2 H (closed ((opened_rules k T (Nat.zero_le _) (up 0 hi) (h 0 (Nat.zero_le _))).1.of_all (.head _)) fun e he => (and_assoc.2 (streamed T' S' (Nat.zero_le _) 0 he)).1)
          fun c hc => (x c (Nat.le_of_lt_succ (hc.trans_le (shape_ok 0 _).1))).imp_right (·.trans (by decide))
    | succ i ih =>
      refine fun hi => .of fun e a s r A H => ?_
      have hi' := hi.trans deep.1; let _ := shape (i + 1) W.weights
      obtain ⟨G, F⟩ := facts k0 T' fm' hi' (up _ hi); replace F := F i.succ_ne_zero
      obtain ⟨l, x⟩ := opened_rules k T hi' (up _ hi) (h _ hi'); replace x := x i.succ_ne_zero
      have rq := A.request; have rw' := A.row; have own := (ih (by omega)).at A; rw [clock, H.card, H.slot, H.row] at own rw'; rw [H.card] at rq
      have m := middle_forced ok H f hW F (hot k T fm hi' (up _ hi) i.succ_ne_zero).warm i.succ_ne_zero l (far_is T hi' i.succ_ne_zero).1 x.1 (fun e => (val_awake e).trans (up i (by omega)))
        (X := rows c W.weights u i) (.of fun e b y z A' H j hj d hd => by
          have p := place H.ok; rw [H.card, H.slot, H.row] at p; have a1 := A'.request; have a2 := A'.row; rw [clock, H.card, H.slot, H.row] at a2; rw [H.card] at a1
          have H := (H.update three (i := j) (Nat.le_of_lt_succ hj)).update channel (Nat.le_of_lt_succ hd)
          have := (streamed T' S' (i := i) (by omega) (i + 1) H.ok).2.2
          values [Norm.stream, show (outer i).channel = channel from rfl, H.tok, update_other (show three.name ≠ channel.name by simp)] at this
          rw [(ih (by omega) b p.1 y p.2.1 z p.2.2 (a1.trans rq) (by omega)).code d hd]; exact this) own
      rw [layer, if_neg i.succ_ne_zero] at l
      exact Norm.outer_forced (norms_ok F.ok _).1 hW G.1 G.2 H (closed (l.of_all (.head _)) fun e he => (and_assoc.2 (streamed T' S' hi' _ he)).1)
        (block_forced (based.mono fun _ m => List.mem_append_right _ (List.mem_append_left _ m)) F (l.of_all (by simp)) (l.of_all (by simp)) (l.of_all (by simp)) x.2.1 x.2.2 H m)
  intro t i hi
  have l := (every i hi).at he; have H : Here room _ _ _ e := ⟨he.ok, rfl, rfl, rfl⟩
  refine ⟨fun p => Eq.trans ?_ (l.code _ (p.trans_le (Nat.le_succ_of_pred_le le_rfl))).symm, ⟨rfl, le_rfl, by simp [family, Sized.family]⟩, ?_, l.capped.2.1, l.capped.2.2.trans_lt (by norm_num)⟩
  · congr 1; ext; simp [Cell.bits, Menu.stream, planes]
  · values [family, Sized.family, spilled, (val_awake e).trans (up i hi), one_mul, Norm.capped, Norm.scale, H.tok]; exact l.capped.1
end KL.Reach.Int
