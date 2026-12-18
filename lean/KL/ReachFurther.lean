-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachFurther.lean: what the format past one slot asks beside that for one slot. -/
import KL.ReachNear
import KL.AllowDenseRooms
namespace KL.Reach.Int
open Finset Function Spec KL.Ints Sized
open Allow.DenseRooms (Good fill rulesOf hold_sub)
open Llama (cA)
open Menu (layers Mask)
attribute [local instance] Reach.far
/-- Factors on late queries, layers that see all keys, and room for queries under the factors. -/
structure Heated [Menu.Depth] (w : Tensors) : Prop where
  warm : ∀ j < 32, (0 ≤ w 0 "words/warm" [j] ∧ w 0 "words/warm" [j] ≤ 4095) ∧ (w 0 "mask/ints/family" [0] = 1 → w 0 "words/warm" [j] = if w 0 "model/ints/heats" [0] = 1 then warmth.getD j 0 else 2048)
  heats : w 0 "model/ints/heats" [0] = 0 ∨ w 0 "model/ints/heats" [0] = 1
  split : ∀ i < layers, let s k := w (i + 1) k [0]; (s "mask/ints/near" = 0 ∨ s "mask/ints/near" = 1) ∧ (s "mask/ints/far" = 0 ∨ s "mask/ints/far" = 1) ∧ s "mask/ints/block" = s "mask/ints/near" + s "mask/ints/far"
  apart : ∀ i < layers, w (i + 1) "mask/ints/far" [0] = 1 → word (w (i + 1)) "words/turns" = 0
  floored : ∀ g < layers / 4, w (4 * g + 4) "mask/ints/block" [0] = 1 → ∃ j < 4, w (4 * g + 4 - j) "mask/ints/far" [0] = 1
  hot : ∀ i < layers, let x := w (i + 1); x "mask/ints/block" [0] = 1 → word x "words/turns" = 0 → ∀ g < queryMask.live w, ∀ h < headMask.live w,
    (∀ d < 64, x "words/q" [g, h, d] * 2764 * 7900001 < 32638 * 2 ^ 35) ∧ x "words/q_reach" [g, h] * 2764 < (x "words/q_length" [g, h] - 10) * 2 ^ 35
abbrev hotKeys : List String := ["warm/heats", "warm/least", "warm/most", "q/hot", "q/hotter"]
def hotRooms (i : ℕ) : List (Masks × Room) := (@heatRooms rooms i).map fun q => (Sized.under (Sized.whole i) 1, { q with a := awake i * q.a })
def floorAt (i : ℕ) : List Room := if i ≠ 0 ∧ i % 4 = 0 then [floorRoom i] else []
set_option synthInstance.maxSize 4000 in
theorem hot_ok : ∀ i < 65, Allow.DenseRooms.ok hotKeys i (hotRooms i) ∧ Allow.DenseRooms.sub ((Sized.under (Sized.whole i) 1).rules (switched i (awake i) (@heatRooms rooms i))) (.all ((hotRooms i).map (rulesOf i))) ∧
    ((((floorAt i).map (·.key)).Nodup ∧ (floorAt i).map (·.key) ⊆ ["far/floor"] ∧ ∀ q ∈ floorAt i, q.a.free ⊆ q.axes ∧ ∀ x ∈ q.a.names, ¬(x.kind = .cell ∧ x.key ∈ ["far/floor"])) ∧
      ∀ n ∈ ((floorRoom i).rules i).names, n.key ∉ hotKeys) := of_decide_eq_true (by computes)
variable [Menu.Depth] {c : Cells} {v w : Tensors}
theorem Heated.congr (h : Heated w) (e : ∀ k ∈ ["words/warm", "model/ints/heats", "mask/ints/family", "mask/ints/near", "mask/ints/far", "mask/ints/block", "words/turns", "mask/query*", "mask/head0*", "words/q", "words/q_reach", "words/q_length"], ∀ i, v i k = w i k) : Heated v := by
  simp only [List.forall_mem_cons] at e
  have a : queryMask.live v = queryMask.live w ∧ headMask.live v = headMask.live w := by simp only [Mask.live, show queryMask.name.key = "mask/query*" from rfl, show headMask.name.key = "mask/head0*" from rfl, e, and_self]
  constructor <;> simp only [word, a, e]
  exacts [h.1, h.2, h.3, h.4, h.5, h.6]
attribute [local irreducible] Mask.live
omit [Menu.Depth] in
theorem once_apart (i) : let R := @onceAt _ (dial c) i; R.bits = [] ∧ (R.names.all fun n => n.key ∉ "far/floor" :: hotKeys) = true := by
  cases i <;> constructor <;> computes
omit [Menu.Depth] in
theorem few_warmth : ∀ j < 32, 2048 ≤ warmth.getD j 0 ∧ warmth.getD j 0 ≤ 2764 := by decide
theorem heads_live (T : (@Sized.family _ (dial c) _).Tidy w) {i} (hi : i < layers) (up : w (i + 1) "mask/ints/block" [0] = 1) : queryMask.live w = (shape (i + 1) w).g + 1 ∧ headMask.live w = (shape (i + 1) w).h + 1 :=
  have p (m) (k : m ∈ Sized.whole (i + 1)) : m.live w = m.live w - 1 + 1 := (Nat.sub_add_cancel (T.needs i hi ("block", m) (List.mem_append_left _ (List.mem_map_of_mem k)) up)).symm
  ⟨p _ (by simp [Sized.whole]), p _ (by simp [Sized.whole])⟩
variable [Deal] (k : fits c) (T : (family c).Tidy w)
include k T
theorem heated_of (f : (family c).Format w) : Heated w := by
  have H i hi := hot (i := i) k T f hi; have T' := tidy_old T; let _ := dial c
  obtain ⟨W, b, rfl, h⟩ := f
  have at' (i) (hi : i ≤ layers) := (h.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi)))))).of_all (.head _)
  have r : 0 ≤ W.weights 0 "model/ints/heats" [0] ∧ W.weights 0 "model/ints/heats" [0] ≤ 1 := by simpa [World.weights] using (at' 0 (Nat.zero_le _) _ ok_zero).within _ (.tail _ (.head _))
  refine ⟨fun j hj => ?_, by omega, fun i hi => ?_, fun i hi far => ?_, fun g hg up => ?_, fun i hi up t g hg x hx => ?_⟩
  · have H := at' 0 (Nat.zero_le _) _ (ok_zero.update (v := heat) (Nat.le_of_lt_succ hj)); have z := H.zero _ (.tail _ (.head _)); have m := few_warmth j hj
    have s : 0 ≤ W.weights 0 "words/warm" [j] ∧ W.weights 0 "words/warm" [j] ≤ 4095 := by simpa [World.weights] using H.within _ (.head _)
    refine ⟨s, fun up => ?_⟩
    rw [Ex.val_mul, show (awake 0).val W _ = 1 from up, one_mul] at z
    replace z : prime ∣ W.weights 0 "words/warm" [j] - 2048 - W.weights 0 "model/ints/heats" [0] * (warmth.getD j 0 - 2048) := by simpa [hj, Menu.word, World.weights] using z
    obtain k | k : W.weights 0 "model/ints/heats" [0] = 0 ∨ W.weights 0 "model/ints/heats" [0] = 1 := (by omega) <;> rw [k] at z ⊢ <;> have := zero_of_le z (by omega) (by omega) <;> simp only [zero_ne_one, if_true, if_false] <;> omega
  · have := T.parts i hi _ (.tail _ (.head _)); exact ⟨this.2 _ (.head _), this.2 _ (.tail _ (.head _)), this.1.trans (congrArg _ (add_zero _))⟩
  · have z : prime ∣ W.weights (i + 1) "mask/ints/far" [0] * word (W.weights (i + 1)) "words/turns" := (at' _ hi _ ok_zero).zero _ (.head _)
    have t : 0 ≤ word (W.weights (i + 1)) "words/turns" ∧ word (W.weights (i + 1)) "words/turns" < 2 ^ 1 := (shown (of_decide_eq_true k).1 b T' (h.of_all (.head _)) hi).words ("turns", 1) (by simp [Sized.singles])
    rw [far, one_mul] at z; exact zero_of_le z (by omega) (by omega)
  · have bit (j) (hj : j < 4) := (far_is T (i := 4 * g + 4 - j) (by omega) (by omega)).1
    have z := room_nonneg (h.of_all (.tail _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hg))))) (by simp [floorRoom, atMost]) (by simp [floorRoom, atMost]) ok_zero
    have v (i k e) : (switch i k).val W e = W.weights i ("mask/ints/" ++ k) [0] := rfl
    simp only [floorRoom, atMost, Ex.val_sub, Ex.val_upTo, v, String.reduceAppend] at z
    by_contra! no
    rw [up, sum_eq_zero fun j m => (bit j (mem_range.1 m)).trans (if_neg fun x => no j (mem_range.1 m) (of_decide_eq_true x))] at z
    exact absurd (z (by norm_num)) (by norm_num)
  have z := heads_live T' hi up
  exact @Hot.scale (shape (i + 1) W.weights) _ _ (H _ hi up (by omega)) t g (z.1 ▸ hg) x (z.2 ▸ hx)
theorem heated_to (f : (@Sized.family _ (dial c) _).Format w) (H : Heated w) : (family c).Format w := by
  let _ := dial c; have T' := tidy_old T; obtain ⟨k0, k1, -⟩ := of_decide_eq_true k; have n := Menu.layers_le
  have S i hi := sound (i := i) k0 k1 hi T' f
  obtain ⟨V, b, rfl, h⟩ := f
  have R i hi := (shown (i := i) k0 b T' h hi).ranges
  have v (W : World) (i k e) : (switch i k).val W e = W.weights i ("mask/ints/" ++ k) [0] := rfl
  obtain ⟨V', b', same, fl⟩ := more_rooms (keys := ["far/floor"]) (qs := floorAt) (n := layers + 1) b (by simp [boundData]) (fun i hi => (hot_ok i (by omega)).2.2.1) fun i hi q m e _ => by
    unfold floorAt at m; split at m; swap; · cases m
    obtain rfl := List.mem_singleton.1 m
    obtain ⟨g, rfl⟩ : ∃ g, i = 4 * g + 4 := ⟨i / 4 - 1, by omega⟩
    simp only [floorRoom, atMost, Ex.val_sub, Ex.val_upTo, v, String.reduceAppend, sum_range_succ, sum_range_zero]
    have bit (j) (hj : j < 4) : V.weights (4 * g + 4 - j) "mask/ints/far" [0] = 0 ∨ V.weights (4 * g + 4 - j) "mask/ints/far" [0] = 1 := by have := (far_is T (i := 4 * g + 4 - j) (by omega) (by omega)).1; split_ifs at this <;> omega
    have a := bit 0 (by omega); have a1 := bit 1 (by omega); have a2 := bit 2 (by omega); have a3 := bit 3 (by omega)
    obtain z | z : V.weights (4 * g + 4) "mask/ints/block" [0] = 0 ∨ V.weights (4 * g + 4) "mask/ints/block" [0] = 1 := (T'.lead (4 * g + 3 + 1) (by omega)).imp_right (·.1)
    · omega
    obtain ⟨j, hj, x⟩ := H.floored g (by omega) z
    interval_cases j <;> omega
  have ww : V'.weights = V.weights := funext₂ fun _ _ => same _ (by simp [Keyed])
  have asleep {U : World} (T : Sized.family.Tidy U.weights) {i} (hi : i ≤ layers) : (∀ e, (awake i).val U e = 0) ∨ Sized.family.on i U.weights (Sized.family.lead i) = 1 := (T.lead i hi).imp (fun z e => (val_awake e).trans z) (·.1)
  obtain ⟨U, bU, eq, hU⟩ := fill (keys := hotKeys) (xs := hotRooms) (n := layers + 1) b' (by simp [boundData]) (fun i hi => (hot_ok i (by omega)).1) fun U _ eq i hi => by
    have uw : U.weights = V.weights := (funext₂ fun _ _ => eq _ (by simp)).trans ww
    rw [← uw] at T' H S R
    have hl : i ≤ layers := by omega
    refine List.forall_mem_map.2 fun q m => ?_
    rcases asleep T' hl with z | up; · exact .zero z
    suffices g : ∀ e, Ok e → ∀ q ∈ @heatRooms (shape i U.weights) i, 0 ≤ q.a.val U e ∧ q.a.val U e < 128 ^ q.limbs by
      have k e he := g e he _ ((natural_heat (shape i U.weights) i).2 ▸ List.mem_map_of_mem m)
      have fine : (@heatRooms rooms i).all ((Sized.under (Sized.whole i) 1).fine ·.a) = true := by clear * -; cases i <;> computes
      refine fun e he => (Good.live (whole_lives T' hl up 1) (List.all_eq_true.1 fine q m) (fun e he => (k e he).1) (.inr fun e he => (k e he).2) e he).imp (fun z vs x s => z vs x fun _ m => s (List.mem_append_right _ m)) fun z => ?_
      rwa [show Ex.val U (Masks.sums _ _) e = (awake i).val U e * ((Sized.under (Sized.whole i) 1).sums q.a).val U e from rfl, val_awake, up, one_mul]
    intro e he
    rcases i with _ | i
    · have lt : e heat < 32 := Nat.lt_succ_of_le (he heat)
      have := (H.warm _ lt).2 up; have := few_warmth _ lt; have := H.heats
      have x : (Ints.weight 0 "words/warm" (Nemotron.each [heat])).val U e = U.weights 0 "words/warm" [e heat] := by simp [World.weights]
      have y : (Menu.word 0 "model/ints/heats").val U e = U.weights 0 "model/ints/heats" [0] := rfl
      simp only [heatRooms, if_true, List.forall_mem_cons, atMost, Ex.val_sub, x, y, Ex.val_one, Ex.val_ofNat]
      refine ⟨?_, ?_, ?_, nofun⟩ <;> split_ifs at * <;> omega
    have z := heads_live T' hl up; have A := S _ hl up (by omega); have ok := shape_ok (i + 1) U.weights; have r := R _ hl; have hotter := H.hot i hl up
    rw [z.1, z.2] at hotter; clear z
    generalize shape (i + 1) U.weights = Z at *
    have eg : e gA < Z.g + 1 := Nat.lt_succ_of_le (he gA); have eh : e hA < Z.h + 1 := Nat.lt_succ_of_le (he hA); have ec : e cA < 64 := Nat.lt_succ_of_le (he cA)
    obtain ⟨r1, r2, len, -⟩ := (A.reach _ eg _ eh).2 _ (.head _); replace r1 := (r1 _ ec).1; have := mul_nonneg r2 A.turn.1
    have r3 : U.weights (i + 1) "words/q_length" [e gA, e hA] < 2 ^ 22 := Int.lt_of_le_sub_one (r ⟨"words/q_length", [@gA rooms, @hA rooms], 0, 2 ^ 22 - 1, 0⟩ (by simp [ranges]) _ (.cons (show _ ≤ 15 by have := ok.2.1; omega) (.cons (show _ ≤ 31 by have := ok.2.2.1; omega) .nil))).2
    simp only [heatRooms, Nat.add_one_ne_zero, if_false, List.forall_mem_cons, atMost]
    change _ < _ * 2 ^ 24 at len
    rcases A.facts.turns with u | u
    · obtain ⟨d, a⟩ := hotter u _ eg _ eh; replace d := d _ ec
      simp [u] at d r1 r2 len this ⊢; omega
    · simp [u] at r1 r2 len this ⊢; omega
  have uw : U.weights = V.weights := (funext₂ fun _ _ => eq _ (by simp)).trans ww
  have both (x : Nm) (p : x.key ∉ "far/floor" :: hotKeys) : U x = V x := (eq x fun k => p (.tail _ k.2)).trans (same x fun k => p (List.mem_singleton.1 k.2 ▸ .head _))
  refine ⟨U, bU, uw, .all (List.forall_mem_cons.2 ⟨.all (List.forall_mem_cons.2 ⟨(h.of_all (.head _)).congr rfl fun x m => both x (by revert x; decide), List.forall_mem_map.2 fun i m =>
    (h.of_all (.tail _ (List.mem_map_of_mem m))).congr (once_apart i).1 fun x p => both x (of_decide_eq_true (List.all_eq_true.1 (once_apart i).2 x p))⟩),
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i m => ?_, List.forall_mem_map.2 fun g m => ?_⟩⟩)⟩; swap
  · have lt : 4 * g + 4 < layers + 1 := by have := List.mem_range.1 m; omega
    exact (fl _ lt _ (by rw [floorAt, if_pos (by omega)]; exact .head _)).congr rfl fun x p => eq x fun k => (hot_ok _ (by omega)).2.2.2 x p k.2
  have hi := List.mem_range.1 m
  refine .all (List.forall_mem_cons.2 ⟨fun e he => ?_, List.forall_mem_singleton.2 (hold_sub (hot_ok i (by omega)).2.1 (.all (List.forall_mem_map.2 (hU i hi))))⟩)
  rw [← uw] at T' H
  rcases i with _ | i
  · have lt : e heat < 32 := Nat.lt_succ_of_le (he heat); have heats := H.heats
    refine ⟨fun a m => ?_, nofun, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩
    · suffices a.val U e = 0 from this ▸ dvd_zero _
      rcases asleep T' (Nat.zero_le _) with z | up
      · rcases List.mem_pair.1 m with rfl | rfl <;> rw [Ex.val_mul, z, zero_mul]
      have x := (H.warm _ lt).2 up; have y := (H.warm 0 (by decide)).2 up
      rcases List.mem_pair.1 m with rfl | rfl <;> rw [Ex.val_mul] <;> refine mul_eq_zero_of_right _ ?_
      · show U.weights 0 "words/warm" [0] + _ = 0
        rw [y]; split <;> rfl
      · suffices U.weights 0 "words/warm" [e heat] - 2048 - U.weights 0 "model/ints/heats" [0] * (warmth.getD (e heat) 0 - 2048) = 0 by simpa [lt, Menu.word, World.weights] using this
        rw [x]; rcases heats with k | k <;> simp [k]
    · simpa [World.weights] using (H.warm _ lt).1
    · simp [World.weights, show e Menu.unit = 0 from Nat.le_zero.1 (he _)] at heats ⊢; omega
  refine ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩
  show prime ∣ U.weights (i + 1) "mask/ints/far" [0] * word (U.weights (i + 1)) "words/turns"
  rcases (H.split i (by omega)).2.1 with z | z
  exacts [by simp [z], by simp [H.apart i (by omega) z]]
end KL.Reach.Int
namespace KL.Menu
open Spec
open Reach.Int (Heated)
attribute [-instance] Depth.plain
attribute [local instance] Depth.reach
variable [P : Depth] {D : Llama.Dial} {w : Tensors}
theorem common_mix (fs : List Family) (g : Family → Family) : common (fs.map fun F => Reach.mix F (g F)) = common fs := by
  have m : masks (fs.map fun F => Reach.mix F (g F)) = masks fs := by simp only [masks, List.flatMap_map]; rfl
  have s (i) : switches (fs.map fun F => Reach.mix F (g F)) i = switches fs i := by simp only [switches, List.flatMap_map, List.map_map]; rfl
  have r : rooms (fs.map fun F => Reach.mix F (g F)) = rooms fs := by simp only [rooms, byFamily, List.map_map]; rfl
  have l : layerOnce (fs.map fun F => Reach.mix F (g F)) = layerOnce fs := funext fun i => by simp only [layerOnce, List.flatMap_map, List.map_map]; rfl
  simp only [common, both, m, s, r, l, byFamily, List.flatMap_map, List.map_map]; rfl
/-- **What far asks beside the format for one slot**, but for wide's rows. -/
def Further (w : Tensors) : Prop := (Depth.ints → Heated w) ∧ (Depth.super → ∀ i < layers, w (i + 1) "mask/super/state_space" [0] = 1 → ∀ j ≤ 7, w 0 "mask/group*" [j] = 1)
theorem heated_seen {x} : Heated ((Reach.intsParts x).seen w) ↔ Heated w := by
  constructor <;> refine fun h => h.congr ?_ <;> simp only [List.forall_mem_cons] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> exact fun _ => rfl
theorem further_of (s : fulfilled D) (f : Depth.far) (h : (body (families D)).Format w) : Further w ∧ Unwide w := by
  obtain ⟨x, rfl, k, e⟩ := reached.cells (fulfilled.far s f).1; let N := Reach.dealOf farthest
  replace h : (body (Reach.families x)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr (e ▸ h)
  obtain ⟨⟨-, -, o⟩, ⟨-, fit, -⟩, ⟨p, q, r⟩, -⟩ := of_decide_eq_true k; have T := (chosen o h.1).choose_spec.tidy
  refine ⟨⟨fun y => ?_, fun y i hi up => ?_⟩, unwide_of (h.2 _ ((Reach.mem_families x).2 (.inr (.inr rfl))))⟩
  · have m := (Reach.mem_families x).2 (.inl ⟨y, rfl⟩); exact heated_seen.1 (Reach.Int.heated_of fit (tidy_seen p (T _ m)) (h.2 _ m))
  · have m := (Reach.mem_families x).2 (.inr (.inl ⟨y, rfl⟩))
    have a (i k) (z : k ∈ ["mask/super/state_space", "mask/group*"]) : Reach.superParts.seen (Reach.pickParts.seen w) i k = w i k :=
      (kept.see (K := Reach.superParts) (kind := .weight) (k := k) (W := ofWeights _) (by revert k; simp [kept, Parts.key, Parts.spot, Parts.split, Reach.superParts, superParts, Family.placing, List.lookup]) i).trans
        (kept.see (K := Reach.pickParts) (kind := .weight) (k := k) (W := ofWeights w) (by revert k; simp [kept, Parts.key, Parts.spot, Parts.split, Reach.pickParts, pickParts, Family.placing, List.erase_cons]) i)
    exact a 0 _ (.tail _ (.head _)) ▸ Super.Hybrid.Far.all_groups (tidy_seen q (tidy_seen r (T _ m))) (h.2 _ m) hi ((congrFun (a _ _ (.head _)) _).trans up)
/-- **The bridge back**, for tensors that leave wide's rows at 0. -/
theorem far_format (s : fulfilled D) (f : Depth.far) (h : (body (nearby D)).Format w) (more : Further w) (blank : ∀ i k, wideKey k → w i k = 0) : (body (families D)).Format w := by
  obtain ⟨x, rfl, k, e⟩ := reached.cells (fulfilled.far s f).1; have a := of_decide_eq_true (fulfilled.far s f).2; obtain ⟨⟨c, -⟩, -, b, b', b''⟩ := of_decide_eq_true a.2.2
  let N := Reach.dealOf farthest; have p := far_parted f
  obtain ⟨⟨a, -, o⟩, ⟨-, fit, -, u⟩, ⟨p1, p2, p3⟩, -⟩ := of_decide_eq_true k
  have T := (chosen (of_decide_eq_true c).2.1 h.1).choose_spec.tidy
  obtain ⟨V, v, rfl, H⟩ := h.1
  have all : (common (families ⟨some x⟩)).Passes [] V.weights := ⟨V, v, rfl, among_holds b (fun ⟨_, _, _⟩ l e z => by obtain ⟨⟨⟩, z⟩ := of_decide_eq_true z; exact congrFun (blank _ _ z) _) H fun y m e he => by
    split at m; swap; · cases m
    obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 m; have := (more.1 ‹_›).split i (List.mem_range.1 hi); have z : e unit = 0 := Nat.le_zero.1 (he _)
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, World.weights] at m this
    have l := (T _ (mem_nearby.2 (.inl ⟨p.1, .inl ⟨‹_›, rfl⟩⟩))).lead (i + 1) (List.mem_range.1 hi)
    replace l : V ⟨.weight, i + 1, "mask/ints/block"⟩ [0] = 0 ∨ V ⟨.weight, i + 1, "mask/ints/block"⟩ [0] = 1 := l.imp_right And.left
    obtain ⟨n | n, r | r, t⟩ := this <;> rw [n, r] at t <;> rcases m with rfl | rfl | rfl | rfl | rfl <;> simp [word, bitRule, z, n, r, t] at l ⊢⟩
  have same := congrArg (·.Format V.weights) (Reach.alike k).same
  have all' : (common (Reach.families x)).Passes [] V.weights := by rw [Reach.families_mix, common_mix, ← e]; exact all
  have T' := (chosen o all').choose_spec.tidy
  refine e ▸ same.mp ⟨all', fun F m => ?_⟩
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl := (Reach.mem_families x).1 m
  · have z : (ints ⟨some x⟩).Format V.weights := h.2 _ (mem_nearby.2 (.inl ⟨p.1, .inl ⟨y, rfl⟩⟩))
    exact Reach.Int.heated_to fit (tidy_seen p1 (T' _ m)) (by rw [ints_seen_far, ← p.2.2]; exact z) (heated_seen.2 (more.1 y))
  · have m' : super ∈ nearby ⟨some x⟩ := mem_nearby.2 (.inl ⟨p.1, .inr (.inl ⟨y, rfl⟩)⟩); have g := of_decide_eq_true c; have q := (g.2.2.2.2.2.2.2.1 p.1).2
    obtain ⟨U, sm, fill⟩ := (((Super.Hybrid.total g.2.2.2.2.2.1 (suited.suits c lone_broad).1).inParts q.1).inParts q.2).once _ (T _ m') (h.2 _ m')
    let X : World := fun n => if n.kind = .cell then U n else V n
    have bX : Based [] X := ⟨fun n l => by simp only [X]; split; exacts [sm .., v.small ..], nofun⟩
    refine (((Super.Hybrid.Far.dealt a (Reach.seated k).1 u).inParts p2).inParts p3).format X bX (T' _ m) (among_holds b' nofun (fill X (fun n k => if_pos k.1) bX rfl) (List.forall_mem_map.2 fun i hi e _ => ?_))
    obtain z | z : V.weights (i + 1) "mask/super/state_space" [0] = 0 ∨ V.weights (i + 1) "mask/super/state_space" [0] = 1 := ((T _ m').parts i (List.mem_range.1 hi) _ (.head _)).2 _ (.head _)
    · exact mul_eq_zero_of_left z _
    have := more.2 y i (List.mem_range.1 hi) z
    refine mul_eq_zero_of_right _ ?_; simp [X, World.weights, Finset.sum_range_succ] at this ⊢; simp [this]
  let X : World := fun n => if n.kind = .weight then V n else 0
  refine ⟨X, ⟨fun n l => by simp only [X]; split; exacts [v.small .., by simp [prime_val]], nofun⟩, rfl, among_holds (S := {}) b'' (fun ⟨_, _, _⟩ l e z => ?_) fun _ _ => ⟨nofun, nofun, nofun⟩⟩
  simp only [X]; split; swap; · rfl
  rename_i y; obtain ⟨⟩ := y; exact congrFun (blank _ _ (of_decide_eq_true z rfl)) _
end KL.Menu
