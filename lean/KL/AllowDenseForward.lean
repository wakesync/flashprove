-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowDenseForward.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowDenseLayer
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Allow.DenseEq
open Finset Function KL KL.Spec KL.Ints KL.Sized
open KL.Nemotron hiding Layer cell line
open KL.Llama (Dial turnBits pA cA member position)
open KL.Menu (Mask wide layers)
open Conditions (Everywhere HasBits Unsigned IsSingle NeuronsInRange innerOver productBound HasRadius activationPart ActivationFits SmallCoefficients NormTakes)
open Conditions.Dense (LayerInRange HeadFits AttentionFits NeuronsFit LengthsFit)
variable [ρ : Reach] [d : Dial] [Menu.Depth] {B : Batch} {U : World} {i : ℕ}
attribute [local irreducible] Mask.live
theorem layer_holds (h : Sized.once.Hold U) (hi : i ≤ layers) : (onceAt i).Hold U := h.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le hi))))
theorem singles_le : ∀ q ∈ Sized.singles i, q.2 ≤ 96 := by unfold Sized.singles; split_ifs <;> decide
theorem singles_of (hW : Based boundData U) (h : Sized.once.Hold U) (hi : i ≤ layers) : Singles (U.weights i) i := fun q k =>
  (told_iff hW (singles_le q k)).1 ((layer_holds h hi).of_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem k))))
theorem part_alive (T : Sized.family.Tidy U.weights) (p : 0 < groupMask.live U.weights) (g) : (Sized.under Sized.part g).Lives ((shape i U.weights).top (shape i U.weights).r) U :=
  lives (List.forall_mem_cons.2 ⟨⟨T.width, rfl⟩, List.forall_mem_singleton.2 ⟨⟨T.masks 0 (Nat.zero_le _) groupMask (by simp [Sized.family]), p⟩, rfl⟩⟩)
theorem capped_le [Z : Shape] {G cap} {f : List ℕ → ℤ} {l} (h : Capped G (Z.c + 1) cap fun k => f (l ++ k)) : innerG G f l l ≤ cap := by simpa only [Capped, innerG, sq] using h
theorem layer_of (c : fits B) (t : Sized.tame) (tb : turnBits = 24) (hW : Based boundData U) (T : Sized.family.Tidy U.weights) (h : Sized.once.Hold U) (hi : i < layers) (up' : U.weights (i + 1) "mask/ints/block" [0] = 1) :
    @LayerOk _ (shape (i + 1) U.weights) U.weights (i + 1) Llama.spare crest (groupMask.live U.weights) := by
  have up : Sized.family.on (i + 1) U.weights (Sized.family.lead (i + 1)) = 1 := (on_is "block").trans up'
  have h0 := Nat.add_one_ne_zero i
  have S := shown c hW T h hi; have sg := singles_of hW h hi; have z := (sizes_of T hi up').1; have ok := shape_ok (i + 1) U.weights
  have L := bounded c t hW T h hi up; have H := headed c t hW T h hi up h0; have C := lines_of c t hW T h hi up h0
  have P name l top := parts_of c t hW T h hi up h0 (name := name) (l := l) (top := top)
  have hb := unswitch (S.bounds up).1 fun e => (val_awake e).trans up; have o := (S.bounds up).2 h0
  obtain ⟨-, r1, r2⟩ := ranges_iff.1 S.ranges
  have rb (p : 0 < groupMask.live U.weights) : (@routedBounds (i + 1) (shape (i + 1) U.weights)).Hold U := by
    have m : (Sized.under Sized.part 1, @routedBounds (i + 1) Sized.rooms) ∈ onceKinds (i + 1) := .tail _ (.tail _ (.tail _ (.head _)))
    exact (natural_once (shape (i + 1) U.weights) (i + 1)).2.2.2 ▸ Masks.hold (part_alive (i := i + 1) T p 1) (fun _ _ => rfl)
      (List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 c _ (List.mem_range.2 (Nat.succ_lt_succ hi)))).2 _ m) ((layer_holds h hi).of_all (List.mem_append_right _ (List.mem_map_of_mem m)))
  have hr : (shape (i + 1) U.weights).r = groupMask.live U.weights - 1 := rfl
  clear S; generalize shape (i + 1) U.weights = Z at *; generalize groupMask.live U.weights = R at *
  have w1 : word (U.weights (i + 1)) "words/cap" = U.weights (i + 1) "words/cap" [0] := single_word (sg ("cap", 44) (by simp [Sized.singles]))
  have w2 : word (U.weights (i + 1)) "words/inner_cap" = U.weights (i + 1) "words/inner_cap" [0] := single_word (sg ("inner_cap", 44) (by simp [Sized.singles]))
  have w3 : word (U.weights (i + 1)) "words/often" = U.weights (i + 1) "words/often" [0] := single_word (sg ("often", 16) (by simp [Sized.singles]))
  replace L := all_bounds.1 L; replace hb := (all_bounds.1 hb).2.2.2; dsimp only at C P; rw [w1] at C; rw [w2] at P
  refine ⟨plain_of tb sg z L.2.1 L.2.2.1, fun r m => ?_, fun q hq h hh p hp k hk => ?_, fun q hq h hh => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · exact Range.holds (by rcases List.mem_pair.1 m with rfl | rfl <;> simp [Range.ok, hA, pA, cA]) hW (o.of_all (by rcases List.mem_pair.1 m with rfl | rfl; exacts [.tail _ (.head _), .tail _ (.tail _ (.head _))]))
  · exact ⟨capped_le (C _ (.head _) [q, h, p, k] (by simp; omega)).2, capped_le (C _ (.tail _ (.head _)) [h, p, k] (by simp; omega)).2, capped_le (C _ (.tail _ (.tail _ (.head _))) [h, p, k] (by simp; omega)).2⟩
  · have E := (ok_zero.update (v := gA) hq).update (v := hA) hh
    have one (key hs first) (m : (⟨key, hs, pA, cA, Sized.channel, first, 1, 1⟩ : Heads) ∈ Sized.heads) (m' : (key, hs) ∈ [("q", [gA, hA]), ("k", [hA]), ("v", [hA])]) (ap : ∀ u ∈ hs, u.name = 11 ∨ u.name = 12) {e} (he : Ok e) :
        HasRadius (headMatrix (U.weights (i + 1)) key (hs.map e) (if first then U.weights (i + 1) ("first_" ++ key) else 0)) (U.weights (i + 1) ("words/" ++ key ++ "_reach") (hs.map e)) := by
      refine ⟨rootOf U (i + 1) key (hs.map e), fun x mx y my => ?_⟩
      simp only [mem_product, mem_range] at mx my
      obtain ⟨e', he', k, k1, k2, k3, k4⟩ : ∃ e', Ok e' ∧ hs.map e' = hs.map e ∧ e' pA = x.1 ∧ e' cA = x.2 ∧ e' pB = y.1 ∧ e' cB = y.2 :=
        ⟨_, (((he.update (v := pA) (Nat.le_of_lt_succ mx.1)).update (v := cA) (Nat.le_of_lt_succ mx.2)).update (v := pB) (Nat.le_of_lt_succ my.1)).update (v := cB) (Nat.le_of_lt_succ my.2),
          by iterate 4 rw [keeps fun u m => by have := ap u m; simp; omega], by simp⟩
      constructor
      · have dg (j) (hj : j ≤ 5) : 0 ≤ U ⟨.cell, i + 1, key ++ "/root"⟩ (j :: (hs.map e ++ [x.1, x.2, y.1, y.2])) ∧ U ⟨.cell, i + 1, key ++ "/root"⟩ (j :: (hs.map e ++ [x.1, x.2, y.1, y.2])) ≤ 127 := by
          have := (o.of_all (.head _) _ (he'.update (v := Axis.limb 6) hj)).within _ (List.mem_map_of_mem m)
          simp only [Heads.limbs, vals_each, List.map_cons, List.map_append] at this
          rw [keeps fun u m => by have := ap u m; simp; omega] at this
          simpa [k, k1, k2, k3, k4] using this
        have := dg 0; have := dg 1; have := dg 2; have := dg 3; have := dg 4; have := dg 5
        simp only [rootOf, sum_range_succ, sum_range_zero]; omega
      · have a := le_of_atMost (H _ (List.mem_flatMap.2 ⟨_, m, .head _⟩) _ he'); have b := le_of_atMost (H _ (List.mem_flatMap.2 ⟨_, m, .tail _ (.head _)⟩) _ he')
        have v := val_rest (key := key) (first := first) ap w3 hW he' fun p hp c hc a ha x hx => by
          rw [one_mul]; exact ((C _ m' _ (by rw [tops, List.map_append]; exact List.rel_append (Ok.tops he' hs) (by simp; omega))).1 a ha x hx).1
        values [v, Heads.reach, k, k1, k2, k3, k4, Prod.mk.eta] at a b
        rw [abs_le]; constructor <;> linarith only [a, b]
    exact ⟨by simpa using one "q" [gA, hA] false (.head _) (.head _) (by simp) E, by simpa using one "k" [hA] true (.tail _ (.head _)) (.tail _ (.head _)) (by simp) E⟩
  · obtain ⟨a, b, -, s⟩ := P "" [] Z.n (.inl ⟨rfl, rfl, rfl⟩)
    refine ⟨fun j hj => ?_, activation_of hW rfl a hb r1 ok.2.2.2.1 b hg, fun n m j hj => capped_le (s g hg j hj n m)⟩
    have E := (ok_zero.update (v := dense) hg).update (v := three) (Nat.le_of_lt_succ hj)
    have := L.1 _ E; rw [val_silu rfl E] at this
    simp (disch := simp) only [update_self, update_other] at this; linarith only [this]
  · have rb := rb (by omega); have hg : g ≤ Z.r := by omega
    refine ⟨fun j hj => ?_, fun x => ?_⟩
    · have := Sized.short_of (g := Sized.group) rfl ((rb.of_all (.head _)).of_all (.head _)) (fun e => (val_awake e).trans up) (fun k hk f hf p hp => by
        have := r2.2.2.1 [k, f, p] (.cons (Nat.lt_of_le_of_lt hk ok.2.2.2.2) (.cons hf (.cons hp .nil))); simp only [Nat.succ_eq_add_one] at this; rw [abs_le]; omega) g hg j hj
      refine this.trans ?_; interval_cases j <;> norm_num
    · have al : U.weights 0 "live/experts" [0] = 1 := (Sized.live_is hW T h (by decide)).trans (if_pos (T.needs i hi ("experts", expertMask) (by simp [Sized.family]) ((on_is "experts").trans x)))
      obtain ⟨a, b, -⟩ := P "routed_" [0] Z.r (.inr ⟨x, rfl, rfl, 0, by decide, al, rfl⟩)
      exact ⟨activation_of hW rfl a (unswitch (rb.of_all (.tail _ (.head _))) fun _ => x) r2 ok.2.2.2.2 b hg,
        fun E hE l n m j hj => capped_le ((P "routed_" [E] Z.r (.inr ⟨x, rfl, rfl, E, hE, l, rfl⟩)).2.2.2 g hg j hj n m)⟩
theorem own_of {w C} (c : fits B) (t : Sized.tame) (tb : turnBits = 24) (s : IsSpare C Llama.spare crest) (T : Sized.family.Tidy w) (f : Sized.family.Format w) : Own layers C w := by
  obtain ⟨U, hW, rfl, h⟩ := f
  refine ⟨⟨fun i hi x m => singles_of hW h hi x (List.mem_append_left _ m), fun i hi => ?_, angles_iff.1 (shown c hW T h (Nat.zero_le _)).ranges, fun e he => ?_⟩, fun up => ?_, fun i hi up => ?_⟩
  · have hi : i + 1 ≤ layers := by omega
    have r := ranges_iff.1 (shown c hW T h hi).ranges
    exact ⟨⟨fun x m => singles_of hW h hi x (List.mem_append_right _ m), r.1⟩, r.2⟩
  · exact (Sized.live_is hW T h he).trans ((T.masks 0 (Nat.zero_le _) expertMask (by simp [Sized.family])).2 (e % 64) (show _ ≤ 63 by omega)).symm
  · exact start_of (Z := shape 0 U.weights) (singles_of hW h (Nat.zero_le _)) (bounded c t hW T h (Nat.zero_le _) ((on_is "family").trans up))
  · have z := sizes_of T hi up
    rw [z.2]; exact (layer_iff (Z := shape (i + 1) U.weights) z.1 s).2 (layer_of c t tb hW T h hi up)
end Allow.DenseEq
