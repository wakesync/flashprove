-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridOnce.lean: what the one-time rules give: the model's words, and the bounds of each live kind. After SuperLayers. -/
import KL.HybridRooms
import KL.HybridLayers
namespace KL.Super.Hybrid
open Finset Function Spec Super.Axis
open Nemotron (cell abs_sumOver val_sums sumOver_ok)
open Nemotron.Axis (limb tap home latent)
variable {W : World} {B : Batch} {i : ℕ} {q : Weight} {w : Tensors} {e : Env}
def Weight.ok (q : Weight) : Bool := (26 :: (q.lines ++ q.line).map (·.name)).Nodup ∧ |q.least| ≤ 2 ^ 24 ∧ |q.most| ≤ 2 ^ 24 ∧ (match q.bound with
  | .none => true | .length most n inputs => inputs.length + q.line.length ≤ 5 ∧ 0 ≤ n ∧ most ^ 2 * n < 2 ^ 60 | .total most => q.line.length = 1 ∧ |most| ≤ 2 ^ 40 : Bool)
def Weight.axes (q : Weight) : List Var := q.line ++ match q.bound with | .length _ _ inputs => inputs | _ => []
theorem volume_le : ∀ {vs : List Var}, (∀ v ∈ vs, v.top ≤ 16383) → volume (tops vs) ≤ 2 ^ (14 * vs.length)
  | [], _ => le_rfl
  | v :: _, h => (Nat.mul_le_mul (Nat.succ_le_succ (h v (.head _))) (volume_le fun u m => h u (.tail _ m))).trans_eq (by rw [List.length_cons, mul_add, pow_add, mul_comm]; rfl)
theorem ones_val : ∀ (vs : List Var) (e), (Ex.sums vs 1).val W e = volume (tops vs)
  | [], _ => rfl
  | v :: vs, _ => by simp [ones_val vs]
theorem Weight.apart (ok : q.ok) : q.range.ok ∧ (q.lines ++ q.line).Nodup ∧ ∀ v ∈ q.lines ++ q.line, v.name ≠ 26 := by
  obtain ⟨a, b, c, -⟩ := of_decide_eq_true ok
  have n := (List.nodup_cons.1 a).2.of_map _; have m (v) (h : v ∈ q.lines ++ q.line) : v.name ≠ 26 := fun c => (List.nodup_cons.1 a).1 (c ▸ List.mem_map_of_mem h)
  exact ⟨decide_eq_true ⟨n, m, by simp only [Weight.range]; split <;> omega, b.trans (by norm_num), c.trans (by norm_num)⟩, n, m⟩
theorem short_le {inputs cap scale limbs} {σ : ℕ} (ok : q.ok) (R : q.range.Holds (W.weights i)) (h : (q.short i inputs cap scale limbs).Hold W) (he : Ok e) (few : ∀ v ∈ q.line ++ inputs, v.top ≤ 16383)
    (c : |cap.val W e| ≤ 2 ^ 60) (s : |scale.val W e| ≤ 2 ^ σ) (k : limbs ≤ 17 ∧ 14 * (inputs.length + q.line.length) + 2 * σ ≤ 70) :
    volume (tops inputs) * along q.line (W.weights i q.key · ^ 2) (q.lines.map e) * scale.val W e ^ 2 ≤ cap.val W e := by
  have o := of_decide_eq_true ok; have a := q.apart ok
  have p := room_nonneg h (fun v m => a.2.2 v (List.mem_append_left _ m)) k.1 he
  have x (e) (he : Ok e) : |W.weights i q.key ((q.lines ++ q.line).map e)| ≤ 2 ^ 24 := R.abs (Nemotron.map_le he _) ⟨(abs_le.1 o.2.1).1, (abs_le.1 o.2.2.1).2⟩
  have v (vs) (m : vs ⊆ q.line ++ inputs) : (volume (tops vs) : ℤ) ≤ 2 ^ (14 * vs.length) := by exact_mod_cast volume_le fun u c => few u (m c)
  have y := abs_mul_le (abs_mul_le (abs_mul_le ((Nat.abs_cast _).trans_le (v inputs (by simp))) ((abs_sumOver (fun e he => abs_mul_le (x e he) (x e he)) q.line he).trans (mul_le_mul_of_nonneg_right (v _ (by simp)) (by norm_num)))) s) s
  simp only [← pow_add] at y; replace y := y.trans (two_pow_le (show _ ≤ 118 by omega))
  simp only [Ex.val_sub, Ex.val_mul, ones_val] at p
  rw [val_sums, sumOver_ok (fun e _ => by rw [Ex.val_mul, val_matrix]) _ he] at p
  rw [along, ← sumOver_line _ _ e _ a.2.1]; simp only [sq, ← mul_assoc, abs_le] at *; omega
theorem Weight.holds (ok : q.ok) (few : ∀ v ∈ q.axes, v.top ≤ 16383) (b : Based [] W) (h : (q.once i).Hold W) : q.Holds (W.weights i) := by
  have a := q.apart ok; have R := Range.holds a.1 b (h.of_all (.head _)); have H := h.of_all (.tail _ (.head _)); have o := of_decide_eq_true ok
  refine ⟨R, fun l hl => ?_⟩
  obtain ⟨e, he, rfl⟩ := exists_env a.2.1.of_append_left hl
  unfold Weight.axes at few
  split <;> rename_i c <;> simp only [c, decide_eq_true_eq] at H o few; · trivial
  · rename_i most n _
    simpa using short_le (σ := 0) ok R H he few (by have := mul_nonneg (sq_nonneg most) o.2.2.2.2.1; rw [Ex.val_num, abs_le]; omega) (by simp)
      ⟨by have := (Nat.log2_lt (n := (most ^ 2 * n).toNat) (k := 60)); rcases eq_or_ne (most ^ 2 * n).toNat 0 with z | z; exacts [by simp [z], by have := (this z).2 (by omega); omega], by omega⟩
  rename_i most
  have := (Nemotron.bounded_of (L := [⟨q.key, q.lines, q.line, q.least, q.most, 0, .total most 3 3 none⟩]) (List.forall_mem_singleton.2 (decide_eq_true ⟨decide_eq_true ⟨a.2.1, a.2.2, Nat.zero_le _, (of_decide_eq_true a.1).2.2.2⟩, o.2.1, o.2.2.1,
    (volume_le (by simpa using few)).trans (by simp [o.2.2.2.1]), by simpa [Nemotron.Weight.fits] using o.2.2.2.2⟩)) (List.forall_mem_singleton.2 R) (List.forall_mem_singleton.2 H) _ (.head _)).2 e he
  exact (sumOver_line (|W.weights i q.key ·|) _ e _ a.2.1).symm.trans_le ((mul_one _).symm.trans_le this.2)
section
variable [Shape] [Bytes]
omit [Bytes] in
theorem extra_of_once (K : Kept MambaRules.weights (W.weights i)) (h : (MambaRules.once i).Hold W) : MambaRules.Extra (W.weights i) := fun g hg x hx => by
  have he := (ok_zero.update (v := group) hg).update (v := head) hx
  have b (j) (hj : j < 4) : W (cell i "floor/limbs0") [j, g, x] = 0 ∨ W (cell i "floor/limbs0") [j, g, x] = 1 := by
    have := (h.of_all (.head _) _ (he.update (v := limb 4) (i := j) (by simp; omega))).within _ (.head _)
    simp [MambaRules.heads] at this; omega
  have z := (h.of_all (.head _) _ he).zero _ (.head _)
  have p := room_nonneg (h.of_all (.tail _ (.head _))) (by simp [MambaRules.heads]) (by omega) he; have q := room_nonneg (h.of_all (.tail _ (.tail _ (.head _)))) (by simp [MambaRules.heads]) (by omega) he
  have k := abs_le.1 (MambaRules.sized K "skip" [group, head] 8421504 (l := [g, x]) (by shape) ⟨three "skip" MambaRules.heads, by listed, by simp [MambaRules.heads]⟩); have f := abs_le.1 (MambaRules.sized K "floor" [group, head] 9 (l := [g, x]) (by shape) ⟨upTo' "floor" MambaRules.heads 9, by listed, by simp [MambaRules.heads]⟩)
  simp [MambaRules.heads, MambaRules.floorBit, sum_range_succ, abs_le] at z p q ⊢
  rcases b 0 (by omega) with b0 | b0 <;> rcases b 1 (by omega) with b1 | b1 <;> rcases b 2 (by omega) with b2 | b2 <;> rcases b 3 (by omega) with b3 | b3 <;>
    rw [b0, b1, b2, b3] at z p q <;> rw [sub_eq_zero.1 (zero_of_le z (by omega) (by omega))] <;> simp <;> omega
theorem kept_of {L : List Weight} (b : Based [] W) (p : piece.top ≤ 2) (h : (Rules.all (L.map (·.once i))).Hold W) (ok : L.all (·.ok) = true := by same_terms)
    (few : ∀ v ∈ L.flatMap (·.axes), v ∈ [d, group, head, query, keyHead, neuron, shared, piece, latent, tap, byte 3, Nemotron.Axis.channel, Nemotron.Axis.c] := by
      simp [Weight.axes, MambaRules.weights, MambaRules.lastWeights, MambaRules.channels, attentionWeights, expertWeights, cutWords]) : Kept L (W.weights i) := fun q m =>
  q.holds (List.all_eq_true.1 ok q m) (fun v c => by have y := few v (List.mem_flatMap_of_mem m c); clear c; revert v; have := fits; simp; omega) b (h.of_all (List.mem_map_of_mem m))
theorem experts_of {f : Bool} (b : Based [] W) (p : piece.top ≤ 2) (h : ∀ q ∈ (onces i).drop 4, q.2.Hold W) (s : W.weights i (key "experts") [0] = 1 ∧ W.weights i (key "two_bytes") [0] = (if f then 0 else 1) ∧ W.weights i (key "three_bytes") [0] = if f then 1 else 0) :
    Kept (expertWeights f) (W.weights (256 + i)) ∧ ExpertRules.Extra (W.weights (256 + i)) := by
  have H := h _ (.head _); have K := kept_of b p (H.of_all (.head _)); have := fits
  have v (k e) : (switch i k).val W e = W.weights i (key k) [0] := rfl
  refine ⟨?_, fun c hc => ?_⟩; swap
  · simpa [along] using short_le (σ := 12) (by same_terms) (K _ (by simp [expertWeights])).1 (H.of_all (.tail _ (.tail _ (.tail _ (.head _))))) (ok_zero.update (v := d) hc) (by simp; omega) (by simp)
      (by have := sized K "shared_down_scale" [d] (2 ^ 12) (.cons hc .nil) (by simp [expertWeights]); rw [val_matrix]; simpa using this) (by simp)
  have up : (one "up" [home, expert, neuron] [piece, latent] (.length (if f then 845 else 979) 1 [])).Holds (W.weights (256 + i)) := ⟨(K _ (.head _)).1, fun l hl => by
    obtain ⟨e, he, rfl⟩ := exists_env (List.Nodup.of_map Var.name (by simp)) hl
    have := short_le (σ := 0) (by same_terms) (K _ (.head _)).1 (H.of_all (.tail _ (.tail _ (.head _)))) he (by simp; omega) (by cases f <;> simp [v, s]) (by simp) (by simp)
    cases f <;> simpa [v, s] using this⟩
  have la : (onRow "latent" [latent] 23000).Holds (W.weights (256 + i)) := ⟨(K _ (.tail _ (.head _))).1, fun l hl => by
    obtain ⟨e, he, rfl⟩ := exists_env (List.nodup_singleton _) hl
    simpa [v, s] using short_le (σ := 0) (by same_terms) (K _ (.tail _ (.head _))).1 (h _ (.tail _ (.head _))) he (by simp; omega) (by simp) (by simp [v, s]) (by simp)⟩
  simp [Kept, expertWeights, cutWords] at K ⊢; simp [K, up, la]
end
theorem entries_val {m : Menu.Mask} (r : m.Runs W.weights) : (Ex.sum m.axis m.on).val W e = m.live W.weights := by
  have := live_le (w := W.weights) m
  rw [Ex.val_sum, sum_congr rfl fun j hj => (show _ = W.weights m.layer m.name.key [j] by simp [Menu.Mask.on]; rfl).trans (r.2 j (Nat.le_of_lt_succ (mem_range.1 hj))), sum_boole,
    show filter _ _ = range (m.live W.weights) by ext; simp; omega, card_range]
variable [Menu.Depth] (T : family.Tidy w)
include T
theorem runs (hi : i < Menu.layers) : ∀ m ∈ masks (i + 1), m.Runs w := List.forall_mem_cons.2 ⟨T.width.1, (List.forall_mem_append (l₁ := (masks 0).extract 1 9)).2 ⟨fun m k => by
  have := T.masks 0 (Nat.zero_le _) _ (List.mem_map_of_mem k); unfold grained at this; split at this; exacts [⟨(‹m.grain = 128› ▸ Menu.Depth.few.2).trans this.1, this.2⟩, this], T.masks (i + 1) hi⟩⟩
theorem width_is : @width (shapeOf w) = Menu.width w := by
  have : topOf w 0 6 = Menu.width w - 1 := top_is (m := Menu.wide) (.head _)
  have := T.width.2; rw [show @width (shapeOf w) = topOf w 0 6 + 1 by same_terms]; omega
theorem switches (hi : i < Menu.layers) : let v k := w (i + 1) (key k) [0]; (∀ k ∈ ["state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"], v k = 0 ∨ v k = 1) ∧
    (v "layer" = 0 ∨ v "layer" = 1 ∧ w 0 (key "family") [0] = 1) ∧ v "layer" = v "state_space" + v "through" ∧ v "state_space" = v "narrow" + v "wide" ∧ v "layer" = v "attention" + v "experts" ∧ v "experts" = v "two_bytes" + v "three_bytes" := by
  have p : ∀ q ∈ family.parts, w (i + 1) (key q.1) [0] = (q.2.map fun k => w (i + 1) (key k) [0]).sum ∧ ∀ k ∈ q.2, w (i + 1) (key k) [0] = 0 ∨ w (i + 1) (key k) [0] = 1 := T.parts i hi
  have l : w (i + 1) (key "layer") [0] = 0 ∨ w (i + 1) (key "layer") [0] = 1 ∧ w 0 (key "family") [0] = 1 := T.lead (i + 1) hi
  simp only [family, List.forall_mem_cons, List.map, List.sum_cons, List.sum_nil, add_zero] at p ⊢
  obtain ⟨⟨a, a1, a2, -⟩, ⟨b, b1, b2, -⟩, ⟨c, c1, c2, -⟩, ⟨d, d1, d2, -⟩, -⟩ := p
  exact ⟨⟨a1, a2, b1, b2, c1, c2, d1, d2, nofun⟩, l, a, b, c, d⟩
variable (P : once.Passes [] w)
include P
theorem whole_of (up : w 0 (key "family") [0] = 1) : @Whole (shapeOf w) w ∧ topOf w 0 23 ≤ 23 ∧ topOf w 0 23 < Menu.Depth.picks.2 := by
  obtain ⟨V, b, rfl, H⟩ := P
  have H := H.of_all (.head _); have h := H.of_all (.head _) _ ok_zero; have r := h.within; have z := h.zero _ (.head _)
  have p := room_nonneg (H.of_all (.tail _ (.head _))) (by decide) (by decide) ok_zero; have q := room_nonneg (H.of_all (.tail _ (.tail _ (.head _)))) (by simp [Ints.atMost]) (by simp [Ints.atMost]) ok_zero
  have := Menu.Depth.few.1; have := Menu.Depth.picks_pos; have : Menu.Depth.picks.1 ≤ Menu.Depth.picks.2 := by unfold Menu.Depth.picks; split <;> simp
  have e0 : (entries 0).val V (fun _ => 0) = _ := entries_val T.width.1; have e5 : (entries 5).val V (fun _ => 0) = _ := entries_val (runs (i := 0) T Menu.layers_le.1 _ (by listed))
  have l0 : Menu.width V.weights ≤ 8192 := live_le Menu.wide; have l5 : _ ≤ 32 := live_le (w := V.weights) ((masks 0).getD 5 Menu.wide); have t : topOf V.weights 0 23 = _ := top_is (m := (masks 0).getD 5 Menu.wide) (by listed)
  have s : (switch 0 "family").val V (fun _ => 0) = 1 := up
  generalize Menu.Mask.live _ V.weights = x at t l5 e5
  simp only [Ints.atMost, Ex.val_sub, Ex.val_mul, s, e0] at z p
  simp [Ints.atMost, e5, number, Menu.word, abs_le] at r p q
  letI := shapeOf V.weights
  exact ⟨⟨up, by rw [width_is T]; exact eq_of_small (one_mul (_ : ℤ) ▸ z :) (b.small ..) ((Nat.abs_cast _).trans_le (by omega)), by change V _ _ = max _ (min (V _ _) _); omega, by simp only [firstLeast, World.weights]; omega⟩, by omega⟩
theorem counted (hi : i < Menu.layers) (up : w (i + 1) (key "experts") [0] = 1) : ((masks (i + 1)).getD 9 Menu.wide).live w = Experts.bytes (lit w (i + 1) "three_bytes") ∧ topOf w 0 23 < 8 * (topOf w 0 22 + 1) := by
  obtain ⟨V, b, rfl, H⟩ := P
  have H := (H.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi)))).of_all (.head _); have s := switches T hi; have R := runs T hi
  have z (j) (hj : j ≤ 2) := (H.of_all (.head _) _ (ok_zero.update (v := @piece ⟨2⟩) hj)).zero _ (.head _)
  have q := room_nonneg (H.of_all (.tail _ (.head _))) (by simp [Ints.atMost]) (by simp [Ints.atMost]) ok_zero
  have e5 : (entries 5).val V (fun _ => 0) = _ := entries_val (R _ (by listed)); have e6 : (entries 6).val V (fun _ => 0) = _ := entries_val (R _ (by listed))
  have l5 : _ ≤ 32 := live_le (w := V.weights) ((masks 0).getD 5 Menu.wide); have l6 : _ ≤ 64 := live_le (w := V.weights) ((masks 0).getD 6 Menu.wide); have l9 : _ ≤ 3 := live_le (w := V.weights) ((masks (i + 1)).getD 9 Menu.wide)
  have t5 : topOf V.weights 0 23 = _ := top_is (m := (masks 0).getD 5 Menu.wide) (by listed); have t6 : topOf V.weights 0 22 = _ := top_is (m := (masks 0).getD 6 Menu.wide) (by listed)
  have v (k e) : (switch (i + 1) k).val V e = V.weights (i + 1) (key k) [0] := rfl
  have m (j) (hj : j ≤ 2) : ((masks (i + 1)).getD 9 Menu.wide).on.val V (update (fun _ => 0) (@piece ⟨2⟩) j) = _ := Eq.trans (by simp [masks, Menu.Mask.on]; rfl) ((R ((masks (i + 1)).getD 9 Menu.wide) (by listed)).2 j hj)
  have z1 := z 1 one_le_two; have z2 := z 2 le_rfl
  simp only [Ints.atMost, Ex.val_sub, Ex.val_mul, v, up, e5, e6, m 1 one_le_two, m 2 le_rfl, List.forall_mem_cons] at q z1 z2 s
  simp [abs_le, -List.getD_eq_getElem?_getD] at q z1 z2
  have := zero_of_le z1 (by omega) (by omega); have := zero_of_le z2 (by omega) (by omega)
  simp only [Experts.bytes, lit, decide_eq_true_eq]; split_ifs <;> omega
theorem lives_of (hi : i < Menu.layers) {k} (hk : k ∈ ["", "layer", "state_space", "narrow", "wide", "attention", "experts"]) (up : k = "" ∨ w (i + 1) (key k) [0] = 1) (hw : W.weights = w) : (under (i + 1) k).Lives (topOf w (i + 1)) W := by
  subst hw
  have n : ∀ q ∈ family.needs (i + 1), W.weights (i + 1) (key q.1) [0] = 1 → 0 < q.2.live W.weights := T.needs i hi
  have s := switches T hi; have := T.width.2
  have c (u) := (counted T P hi u).1.symm ▸ (show ∀ f, 0 < Experts.bytes f by decide) _
  refine lives fun m x y => ⟨runs T hi m x, ?_⟩
  revert m k
  have g : Menu.Mask.live ⟨0, "mask/m0", @neuron rooms, Menu.Depth.grain⟩ W.weights = Menu.Mask.live ⟨0, "mask/m0", @neuron rooms, 128⟩ W.weights := rfl
  simp [family, masks, grained, axesOf, Menu.wide, Experts.bytes, Menu.width] at n s c this ⊢; omega
theorem fit_of (c : checked B) (hi : i < Menu.layers) (up : w (i + 1) (key "layer") [0] = 1) : @Fit (shapeOf w) (bytesOf w (i + 1)) w (i + 1) := by
  have s := switches T hi; have n := counted T P hi; have l {k W} := lives_of (k := k) (W := W) T P hi; have G := whole_of T P (s.2.1.resolve_left (up.trans_ne one_ne_zero)).2
  obtain ⟨V, b, rfl, H⟩ := P
  letI := shapeOf V.weights; letI := bytesOf V.weights (i + 1)
  have h : ∀ q ∈ onces (i + 1), q.1 = "" ∨ lit V.weights (i + 1) q.1 → q.2.Hold V := onces_to ▸ List.forall_mem_map.2 fun q m u => by
    have u := u.imp_right of_decide_eq_true
    dsimp only at u ⊢
    refine Masks.hold (l ?_ u rfl) (fun e _ => ?_) (((of_decide_eq_true c).1.1 _ hi).2 q m) ((H.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 hi)))).of_all (.tail _ (List.mem_map.2 ⟨q, m, rfl⟩)))
    · exact (show ∀ k ∈ (@onces rooms ⟨2⟩ (i + 1)).map (·.1), _ by simp [onces]) _ (List.mem_map_of_mem m)
    · simp only [under]; split; exacts [rfl, u.resolve_left ‹_›]
  have p : piece.top ≤ 2 := min_le_right ..
  have t : piece.top = _ := top_is (m := (masks (i + 1)).getD 9 Menu.wide) (by listed)
  refine ⟨fun k m => by have := s.1 k m; simp only [lit, decide_eq_true_eq] at *; omega, by
    simp only [lit, ← decide_not, ← Bool.decide_and, decide_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not, List.forall_mem_cons] at s ⊢; omega, fun x => ?_, fun x => kept_of b p ((h _ (.tail _ (.tail _ (.tail _ (.head _)))) (.inr x)).of_all (.head _)), fun x => ?_⟩ <;>
    simp only [lit, decide_eq_true_eq, List.forall_mem_cons] at x s
  · have y := h _ (.head _) (.inr (decide_eq_true (by dsimp only; omega))); have K := kept_of b p (y.of_all (.head _))
    refine ⟨⟨K, extra_of_once K (y.of_all (.tail _ (.head _)))⟩, ?_⟩
    cases u : lit V.weights (i + 1) "wide"
    exacts [kept_of b p ((h _ (.tail _ (.head _)) (.inr (decide_eq_true (by have := of_decide_eq_false u; dsimp only; omega)))).of_all (.head _)), kept_of b p ((h _ (.tail _ (.tail _ (.head _))) (.inr u)).of_all (.head _))]
  have n := n (by omega)
  have K := experts_of (f := lit V.weights (i + 1) "three_bytes") b p (List.forall_mem_cons.2 ⟨h _ (by listed) (.inr (decide_eq_true (by dsimp only; omega))), List.forall_mem_singleton.2 (h _ (by listed) (.inl rfl))⟩) (by simp only [lit, decide_eq_true_eq]; omega)
  exact ⟨K.1, K.2, ⟨G.2.1, n.2⟩, by rw [t, n.1]; cases lit V.weights (i + 1) "three_bytes" <;> rfl, by simp only [lit, ← decide_not, decide_eq_decide]; omega⟩
end KL.Super.Hybrid
