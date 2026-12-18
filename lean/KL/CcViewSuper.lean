-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcViewSuper.lean: the view of int_hybrid is the network that the weights hold. -/
import KL.CcViewKit
import KL.ReadHybridHeld
import KL.ReachFurther
namespace KL.Menu.Views.Super
attribute [-instance] Spec.Reach.short Depth.plain
attribute [local instance] Menu.Depth.reach
attribute [local irreducible] Mask.live
open Finset Spec Narrow Eval.Hybrid
open KL.Super.Hybrid (key grained firstLeast)
variable [Depth] {D : Llama.Dial} {w y : Tensors} {Z : KL.Super.Hybrid.Shape}
/-- The masks as they lie. -/
def lying (j : ℕ) : Mask := [wide, ⟨0, "mask/group", ⟨7, 8⟩, 1⟩, ⟨0, "mask/member0", ⟨15, 9⟩, 2⟩, ⟨0, "mask/query0", ⟨15, 17⟩, 4⟩, ⟨0, "mask/key_head", ⟨31, 16⟩, 1⟩, ⟨0, "mask/pick", ⟨Depth.picks.2 - 1, 23⟩, 1⟩,
  ⟨0, "mask/expert", ⟨63, 22⟩, 1⟩, ⟨0, "mask/m0", ⟨8192 / Depth.grain * Depth.grain - 1, 24⟩, Depth.grain⟩, ⟨0, "mask/s0", ⟨8191, 25⟩, 256⟩].getD j wide
theorem lying_is {j} (m : j ∈ List.range' 1 8) : ((grained ((KL.Super.Hybrid.masks 0).getD j wide)).inParts superParts).flatMap (·.inParts pickParts) = [lying j] ∧
    ((grained ((KL.Super.Hybrid.Far.masks 0).getD j wide)).inParts Reach.superParts).flatMap (·.inParts Reach.pickParts) = [lying j] := by
  unfold lying Reach.pickParts pickParts; simp only [List.range', List.mem_cons, List.not_mem_nil, or_false] at m
  by_cases p : Depth.picks.2 - 1 = 31 <;> [rw [p]; rw [List.erase_cons_tail (by simpa using p), List.erase_nil]] <;> generalize Depth.picks.2 - 1 = n <;>
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> first | with_unfolding_all rfl | simp [grained, KL.Super.Hybrid.masks, KL.Super.Hybrid.Far.masks, Mask.inParts, Parts.split, Parts.short, Mask.name, Reach.superParts, superParts, Family.placing, KL.Super.Hybrid.neuron, show @KL.Super.Hybrid.Shape.neuron KL.Super.Hybrid.rooms = 16127 from rfl, show @KL.Super.Hybrid.Shape.neuron KL.Super.Hybrid.Far.rooms = 16127 from rfl]
theorem own_is (p : Depth.parted) {j} (m : j ∈ List.range' 1 8) : own (kit D) j = [lying j] := by rw [← (lying_is m).1]; unfold own mask raw; simp only [p, if_true]; rfl
abbrev sized (w : Tensors) (j : ℕ) : ℕ := (lying j).live w
abbrev plainKeys : List String := ["through", "attention", "wide", "three_bytes"].map key ++ ["model/super/start_epsilon/low", "model/super/start_epsilon/high", "model/super/group_epsilon", "router_scale", "expert_scale", "shared_down_scale"] ++
  ["out", "wide_out", "o", "shared_down"].flatMap fun k => [k ++ "_keep", k ++ "_least"]
/-- The family sees sizes and numbers as they lie. -/
structure Shows (w : Tensors) (Z : KL.Super.Hybrid.Shape) (y : Tensors) : Prop where
  sizes : [Z.group, Z.head, Z.query, Z.keyHead, Z.pick, Z.expert, Z.neuron, Z.shared] = (List.range' 1 8).map (sized w · - 1)
  least : Z.least = max (2 ^ 20) (min (w 0 "model/super/group_epsilon" [0]) (2 ^ 40))
  plain : ∀ k ∈ plainKeys, ∀ i, y i k = w i k
  heads : ∀ k ∈ ["step_scale", "z_scale", "floor"], ∀ i, ∀ g ≤ 7, ∀ l, y i k (g :: l) = w i k (g :: l)
theorem twice {K L F B a b m} (c : parted K F B) (d : parted L (F.inParts K a b) B) (k : m ∈ F.masks 0) : m.live (K.seen (L.seen w)) = (((m.inParts K).flatMap (·.inParts L)).map (·.live w)).prod := by
  rw [live_parts (((of_decide_eq_true c).2.2 0 (Nat.zero_le _)).1.1 m k)]
  have : ∀ z ∈ m.inParts K, z.live (L.seen w) = ((z.inParts L).map (·.live w)).prod := fun z u => live_parts (((of_decide_eq_true d).2.2 0 (Nat.zero_le _)).1.1 z (List.mem_flatMap.2 ⟨_, k, u⟩))
  generalize m.inParts K = l at this
  induction l with | nil => rfl | cons z l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons, this z (.head _), ih fun x m => this x (.tail _ m)]
theorem grained_live (m : Mask) (v) : (grained m).live v = m.live v := by unfold grained; split <;> unfold Mask.live <;> rfl
theorem picked {k} (m : k ∈ plainKeys ++ ["step_scale", "z_scale", "floor"]) (i) : pickParts.seen w i k = w i k :=
  kept.see (K := pickParts) (kind := .weight) (k := k) (W := ofWeights w) (by revert k; simp [key, kept, Parts.key, Parts.spot, Parts.split, pickParts, Family.placing, List.erase_cons]) i
theorem shows_near {B} (c : suited D B) (p : Depth.parted) : let y := superParts.seen (pickParts.seen w); Shows w (KL.Super.Hybrid.shapeOf y) y := by
  have q := ((of_decide_eq_true c).2.2.2.2.2.2.2.1 p).2
  have a {k} (m : k ∈ plainKeys) (i) : superParts.seen (pickParts.seen w) i k = w i k :=
    (kept.see (K := superParts) (kind := .weight) (k := k) (W := ofWeights _) (by revert k; simp [key, kept, Parts.key, Parts.spot, Parts.split, superParts, Family.placing, List.lookup]) i).trans (picked (List.mem_append_left _ m) i)
  refine ⟨.trans (b := (List.range' 1 8).map fun j => KL.Super.Hybrid.topOf _ 0 ((KL.Super.Hybrid.masks 0).getD j wide).axis.name) rfl (List.map_congr_left fun j m => ?_), by rw [← a (by simp) 0]; rfl, fun _ => a, fun k m i g le l => ?_⟩
  · have z : (KL.Super.Hybrid.masks 0).getD j wide ∈ (KL.Super.Hybrid.masks 0).extract 1 9 := by revert j; decide
    rw [KL.Super.Hybrid.top_is (List.mem_of_mem_drop (List.mem_of_mem_take z)), ← grained_live, twice q.1 q.2 (List.mem_map_of_mem z), (lying_is m).1]; simp
  rw [← picked (w := w) (List.mem_append_right _ m)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> exact if_pos le
theorem shows_far [Reach.Deal] {x} (c : Reach.checked x) : let y := Reach.superParts.seen (Reach.pickParts.seen w); Shows w (KL.Super.Hybrid.Far.shapeOf y) y := by
  have q := (of_decide_eq_true c).2.2.1.2
  have a {k} (m : k ∈ plainKeys ++ ["step_scale", "z_scale", "floor"]) (i) : Reach.superParts.seen (Reach.pickParts.seen w) i k = w i k :=
    (kept.see (K := Reach.superParts) (kind := .weight) (k := k) (W := ofWeights _) (by revert k; simp [key, kept, Parts.key, Parts.spot, Parts.split, Reach.superParts, superParts, Family.placing, List.lookup]) i).trans (by rw [← picked (w := w) m i, ← pick_seen_far]; rfl)
  refine ⟨.trans (b := (List.range' 1 8).map fun j => KL.Super.Hybrid.Far.topOf _ 0 ((KL.Super.Hybrid.Far.masks 0).getD j wide).axis.name) rfl (List.map_congr_left fun j m => ?_), by rw [← a (by simp) 0]; rfl,
    fun _ m => a (List.mem_append_left _ m), fun k m i g le l => congrFun (a (List.mem_append_right _ m) i) _⟩
  have z : (KL.Super.Hybrid.Far.masks 0).getD j wide ∈ (KL.Super.Hybrid.Far.masks 0).extract 1 9 := by revert j; decide
  rw [KL.Super.Hybrid.Far.top_is (List.mem_of_mem_drop (List.mem_of_mem_take z)), ← grained_live, twice q.1 q.2 (List.mem_map_of_mem z), (lying_is m).2]; simp
theorem Shows.written (S : Shows w Z y) (few : Z.group ≤ 7) (far n i) : (layer far Z n y i).map Block.written = (layer far Z n w i).map Block.written := by
  have a := S.plain; have b := S.heads; simp only [plainKeys, List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.forall_mem_cons] at a b
  have l : (last far Z n y i).written = (last far Z n w i).written := by simp only [last, KL.Super.Hybrid.lit, a]; split <;> simp only [Eval.Hybrid.closed, Block.written, moe, Eval.Hybrid.words, Eval.Hybrid.attention, MoE.fields, Attention.fields, a]
  have f : (first far Z n y i).written = (first far Z n w i).written := by
    have g {h} (m : h < (Z.group + 1) * (Z.head + 1)) : h / (Z.head + 1) ≤ 7 := by have := Nat.div_lt_of_lt_mul (m.trans_eq (mul_comm ..)); omega
    have x (k) (z : ∀ i, ∀ g ≤ 7, ∀ l, y i k (g :: l) = w i k (g :: l)) : Eval.array ((Z.group + 1) * (Z.head + 1)) (fun h => y (256 + i) k [h / (Z.head + 1), h % (Z.head + 1)]) = Eval.array _ fun h => w (256 + i) k [h / (Z.head + 1), h % (Z.head + 1)] :=
      congrArg Dsl.Value.list (List.map_congr_left fun h m => congrArg _ (z _ _ (g (List.mem_range.1 m)) _))
    have x' : Eval.array (64 * ((Z.group + 1) * (Z.head + 1))) (fun c => y (256 + i) "z_scale" [c / 64 / (Z.head + 1), c / 64 % (Z.head + 1), c % 64]) = Eval.array _ fun c => w (256 + i) "z_scale" [c / 64 / (Z.head + 1), c / 64 % (Z.head + 1), c % 64] :=
      congrArg Dsl.Value.list (List.map_congr_left fun h m => congrArg _ (b.2.1 _ _ (g (Nat.div_lt_of_lt_mul (List.mem_range.1 m))) _))
    simp only [Eval.Hybrid.first, KL.Super.Hybrid.lit, a]; cases decide (w i (key "wide") [0] = 1) <;> simp only [Eval.Hybrid.closed, Block.written, mamba, Eval.Hybrid.words, Mamba2.fields, KL.Super.Mamba.last, Bool.false_eq_true, if_true, if_false, a, x _ b.1, x _ b.2.2.1, x']
  simp only [layer, KL.Super.Hybrid.lit, a]; split <;> simp only [List.map, l, f]
open Eval Levers
variable {held : String → Dsl.Value}
local notation "Has" => Narrow.Is (levers D) w held
local macro "entries" : tactic => `(tactic| (refine node_is ?_; repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons ⟨rfl, Narrow.Is.atom⟩ ?_ | refine List.Forall₂.cons ⟨rfl, ?_⟩ ?_ | fail))
/-- What the common rules give of masks and switches. -/
structure Known (w : Tensors) (Z : KL.Super.Hybrid.Shape) : Prop where
  (parted : Depth.parted) (tidy : Menu.super.Tidy w) (kept : ∀ j < 9, Kept w (lying j))
  sizes : [Z.group, Z.head, Z.query, Z.keyHead, Z.pick, Z.expert, Z.neuron, Z.shared] = (List.range' 1 8).map (sized w · - 1)
theorem lying_mem {j} (m : j ∈ List.range' 1 8) : lying j ∈ Menu.super.masks 0 ∧ ∀ i, (["", "state_space", "state_space", "attention", "attention"].getD j "experts", lying j) ∈ Menu.super.needs i := by
  obtain ⟨a, b, c⟩ := List.mem_flatMap.1 ((lying_is m).1 ▸ List.mem_singleton_self (lying j))
  refine ⟨List.mem_flatMap.2 ⟨a, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (a := (KL.Super.Hybrid.masks 0).getD j wide) (by clear b c; revert j; decide), b⟩, c⟩,
    fun i => List.mem_flatMap.2 ⟨(_, a), List.mem_flatMap.2 ⟨(_, grained ((KL.Super.Hybrid.masks 0).getD j wide)), ?_, List.mem_map_of_mem b⟩, List.mem_map_of_mem c⟩⟩
  clear b c; simp only [List.range', List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> repeat first | exact .head _ | refine .tail _ ?_
variable (K : Known w Z) {i : ℕ} (hi : i < layers)
include K hi
theorem Known.live (j) (up : w (i + 1) (key (["", "state_space", "state_space", "attention", "attention"].getD j "experts")) [0] = 1) (m : j ∈ List.range' 1 8 := by decide) :
    [Z.group, Z.head, Z.query, Z.keyHead, Z.pick, Z.expert, Z.neuron, Z.shared].getD (j - 1) 0 + 1 = sized w j := by
  have := K.tidy.needs i hi _ ((lying_mem m).2 _) up; rw [K.sizes]
  simp only [List.range', List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.sub_add_cancel this
omit hi in
theorem Known.own (D) : ∀ j ∈ [1, 2, 3, 4, 5, 6, 7, 8], own (kit D) j = [lying j] ∧ Kept w (lying j) := fun j m => ⟨own_is K.parted m, K.kept j (by revert j; decide)⟩
omit K hi in
/-- A row of numbers on one axis of the text. -/
theorem row_is {p x k kind least most axes n} {f : ℕ → List ℕ} (a : spotAt (kit D) p = some { layer := 256 + i, keys := [k], least, most, axes := [axes], under := [(i, key kind)] }) (up : w i (key kind) [0] = 1)
    (h : (∀ m ∈ axes.filterMap (·.2), Kept w m) ∧ n = (axes.map (real w)).prod ∧ ∀ c, f c = digits (axes.map (real w)) c) : Has (pinned (kit D) p x) (Eval.array n fun c => w (256 + i) k (f c)) :=
  array_is a fun _ => ⟨⟨by simpa [Spot.masks] using h.1, List.forall_mem_singleton.2 up⟩, covers ⟨rfl, rfl⟩, by simp [Eval.array, Dsl.Value.array, shapeOf, spread, index, h.2]⟩
omit K hi in
theorem closes {kind k} (m : (kind, k) ∈ [("narrow", "out"), ("wide", "wide_out"), ("attention", "o"), ("experts", "shared_down")]) (up : w (i + 1) (key kind) [0] = 1) :
    Has (keep (kit D) (i + 1) k) (.int (w (256 + (i + 1)) (k ++ "_keep") [0])) ∧ Has (least (kit D) (i + 1) k) (rmsNormText (Eval.array 8 fun c => w (256 + (i + 1)) (k ++ "_least") [c])) := by
  have a (x) (z : x ∈ ["_keep", "_least"]) : ∃ least most, spotAt (kit D) (at' (i + 1) (k ++ x)) = some { layer := 256 + (i + 1), keys := [k ++ x], least, most, axes := [[(KL.Super.Axis.eighth, none)]], under := [(i + 1, key kind)] } := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m z
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases z with rfl | rfl <;> exact ⟨_, _, by with_unfolding_all rfl⟩
  obtain ⟨_, _, b⟩ := a _ (.head _); obtain ⟨_, _, c⟩ := a _ (.tail _ (.head _))
  refine ⟨first_is b ⟨nofun, List.forall_mem_singleton.2 up⟩ ⟨⟨rfl, rfl, rfl⟩, _, rfl⟩, ?_⟩; entries
  exact row_is c up ⟨nofun, rfl, fun _ => rfl⟩
theorem Known.bits (k) (m : k < 4 := by decide) : let q := [("layer", "state_space", "through"), ("state_space", "narrow", "wide"), ("layer", "attention", "experts"), ("experts", "two_bytes", "three_bytes")].getD k default; let s x := w (i + 1) (key x) [0]
    s q.1 = 1 → (s q.2.1 ≠ 1 → s q.2.2 = 1) ∧ (s q.2.2 ≠ 1 → s q.2.1 = 1) := by
  have h q m := K.tidy.parts i hi q m
  replace h : ∀ q ∈ KL.Super.Hybrid.family.parts, w (i + 1) (key q.1) [0] = (q.2.map fun x => w (i + 1) (key x) [0]).sum ∧ ∀ x ∈ q.2, w (i + 1) (key x) [0] = 0 ∨ w (i + 1) (key x) [0] = 1 := h
  simp only [KL.Super.Hybrid.family, List.forall_mem_cons, List.map, List.sum_cons, List.sum_nil] at h
  interval_cases k <;> dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] <;> omega
attribute [local simp] Hybrid.attention moe mamba
theorem second_is (up : w (i + 1) (key "layer") [0] = 1) : Has (second (kit D) (i + 1)) (last Depth.far Z (width w) w (i + 1)).written := by
  have o := K.own D; simp only [List.forall_mem_cons] at o
  rw [last, apply_ite Block.written]
  refine either (fun a => ?_) fun a => ?_
  · replace a := of_decide_eq_true a; have x := K.live hi 3 a; have y := K.live hi 4 a; have c := closes (D := D) (held := held) (.tail _ (.tail _ (.head _))) a
    refine ⟨a, ?_⟩; entries
    · exact count_is (by simp [o]) (by simp [o, ← x, ← y, mul_comm]) (by simp)
    · exact count_is (by simp [o]) (by simp [o, ← y]) (by simp)
    · unfold blockwise; cases Depth.far <;> exact .atom
    exacts [c.1, c.2]
  replace a := (K.bits hi 2 (by decide) up).1 fun z => a (decide_eq_true z); have c := closes (D := D) (held := held) (.tail _ (.tail _ (.tail _ (.head _)))) a
  have x := K.live hi 5 a; have y := K.live hi 6 a; have z := K.live hi 7 a; have v := K.live hi 8 a
  have each {k least most} (e : spotAt (kit D) (at' (i + 1) k) = some { layer := 256 + (i + 1), keys := [k], least, most, axes := [(Nemotron.Axis.home, none) :: Levers.masked (own (kit D) 6)], under := [(i + 1, key "experts")] }) :
      Has (arrayed (kit D) (at' (i + 1) k)) (Eval.array (8 * (Z.expert + 1)) fun e => w (256 + (i + 1)) k [e / (Z.expert + 1), e % (Z.expert + 1)]) := row_is e a (by simp [o, Levers.masked, real, digits, ← y])
  refine ⟨a, ?_⟩; entries
  · exact count_is (by simp [o]) (by simp [o, ← y]) (by simp)
  · have e : (counting 1 (own (kit D) 5)).most = Depth.picks.1 := by
      have := K.parted; simp only [o, counting, lying]; revert this; unfold Depth.picks Depth.parted; split <;> simp_all
    rw [← e]; exact count_is (by simp [o]) (by simp [o, ← x]) (by simp)
  · exact each (by with_unfolding_all rfl)
  · exact each (by with_unfolding_all rfl)
  · entries
    · exact count_is (by simp [o]) (by simp [o, ← z]) (by simp)
    · rw [← ite_not]; exact either (fun b => ⟨(K.bits hi 3 (by decide) a).2 fun z => b (decide_eq_true z), .atom⟩) fun b => ⟨of_decide_eq_true (not_not.1 b), .atom⟩
    · exact hidden_is
  · entries
    · exact count_is (by simp [o]) (by simp [o, ← v]) (by simp)
    · exact row_is (axes := Levers.masked [wide]) (by with_unfolding_all rfl) a ⟨List.forall_mem_singleton.2 (K.kept 0 (by decide)), (mul_one _).symm, fun _ => rfl⟩
  exacts [c.1, c.2]
theorem mixer_is (up : w (i + 1) (key "state_space") [0] = 1) (eight : Depth.far → Z.group = 7) (eps : held "groups" = .int Z.least ∧ Z.least = max (2 ^ 20) (min (w 0 "model/super/group_epsilon" [0]) (2 ^ 40))) :
    Has (mixer (kit D) (i + 1)) (first Depth.far Z (width w) w (i + 1)).written := by
  have o := K.own D; simp only [List.forall_mem_cons] at o
  have x := K.live hi 1 up; have y := K.live hi 2 up; have b := (K.bits hi 1 (by decide) up).2
  have by' {u v} (f : Bool → Dsl.Value) (p : w (i + 1) (key "wide") [0] = 1 → Has u (f true)) (q : w (i + 1) (key "narrow") [0] = 1 → Has v (f false)) : Has (byFormat (i + 1) u v) (f (KL.Super.Hybrid.lit w (i + 1) "wide")) := by
    cases e : KL.Super.Hybrid.lit w (i + 1) "wide"; exacts [have := b (of_decide_eq_false e); .cases (.tail _ (.head _)) this (q this), have := of_decide_eq_true e; .cases (.head _) this (p this)]
  have each {k least most} (e : spotAt (kit D) (at' (i + 1) k) = some { layer := 256 + (i + 1), keys := [k], least, most, axes := [Levers.masked (own (kit D) 1 ++ own (kit D) 2)], under := [(i + 1, key "state_space")] }) :
      Has (pinned (kit D) (at' (i + 1) k) (some (.outer "groups"))) (Eval.array ((Z.group + 1) * (Z.head + 1)) fun e => w (256 + (i + 1)) k [e / (Z.head + 1), e % (Z.head + 1)]) := row_is e up (by simp [o, Levers.masked, real, digits, ← x, ← y])
  suffices h : ∀ g s, Has g (.int (Z.group + 1 : ℕ)) → Has s (.word (if Depth.far then "extended" else "standard")) → Has (mixes (kit D) (i + 1) g s) (first Depth.far Z (width w) w (i + 1)).written by
    unfold mixer; split <;> rename_i f
    exacts [h _ _ (eight f ▸ .atom) (if_pos f ▸ .atom), h _ _ (count_is (by simp [o]) (by simp [o, ← x]) (by simp)) (if_neg f ▸ .atom)]
  intro g s hg hs; entries
  · exact count_is (by simp [o]) (by simp [o, ← x, ← y]) (by simp)
  · exact hg
  · exact by' (fun h => .word (if h then "high" else "low")) (fun _ => .atom) fun _ => .atom
  · exact each (by with_unfolding_all rfl)
  · refine row_is (axes := Levers.masked (own (kit D) 1 ++ own (kit D) 2) [⟨63, 10⟩]) (by with_unfolding_all rfl) up ?_
    simp [o, Levers.masked, real, digits, ← x, ← y, Nat.div_div_eq_div_mul, Nat.mod_mul_right_div_self, mul_comm, mul_left_comm]
  · exact each (by with_unfolding_all rfl)
  · refine eps.1 ▸ .once (eps.1 ▸ one_is (i := 0) (key := "model/super/group_epsilon") (bits := 33) (least := 2 ^ 20) rfl fun n r e => ?_)
    rw [eps.2, show w 0 _ [0] = n from e]; omega
  · exact hs
  · exact by' (fun h => .int (w (256 + (i + 1)) (KL.Super.Mamba.last h ++ "_keep") [0])) (fun a => (closes (.tail _ (.head _)) a).1) fun a => (closes (.head _) a).1
  · exact by' (fun h => rmsNormText (Eval.array 8 fun c => w (256 + (i + 1)) (KL.Super.Mamba.last h ++ "_least") [c])) (fun a => (closes (.tail _ (.head _)) a).2) fun a => (closes (.head _) a).2
omit K hi
/-- **The network that the weights hold is what the view says.** -/
theorem hosted (s : fulfilled D) (p : Depth.parted) (h : (body (families D)).Format w) (has : Depth.super) (on : w 0 "mask/super/family" [0] = 1) : let N := opened Depth.context w
    ∃ held, ∃ H ∈ hosts D, H.scheme = .hybrid ∧ H.ends.map (·.1) ⊆ N.ends.fields.map (·.1) ∧ H.Is (levers D) w held (N.layers.map (.list <| ·.map Block.written)) N.ends.fields := by
  have c := (near_suited s).1; have f := near_format s h; have ok := (of_decide_eq_true c).2.1; obtain ⟨G, C⟩ := chosen ok f.1
  have m : Menu.super ∈ nearby D := mem_nearby.2 (.inl ⟨p, .inr (.inl ⟨has, rfl⟩)⟩)
  obtain rfl := (C.others _ m).resolve_right fun z => by cases on.symm.trans z
  obtain ⟨Z, y, S, e⟩ : ∃ Z y, Shows w Z y ∧ opened Depth.context w = read Depth.far Z y tokens Depth.context w := by
    unfold opened; cases u : Depth.far
    · exact ⟨_, _, shows_near c p, by simp only [Says.Menu.view, p, if_true, Bool.false_eq_true, if_false]⟩
    · obtain ⟨x, -, k, -⟩ := reached.cells (fulfilled.far s u).1; exact ⟨_, _, @shows_far _ w (Reach.dealOf farthest) _ k, rfl⟩
  have K : Known w Z := ⟨p, C.tidy _ m, fun j hj => kept_of ok f.1 (by
    cases j; exacts [.head _, .tail _ (.tail _ (List.mem_flatMap.2 ⟨0, by simp, List.mem_flatMap.2 ⟨_, m, (lying_mem (List.mem_range'_1.2 (by omega))).1⟩⟩))]), S.sizes⟩
  have few : Z.group = sized w 1 - 1 ∧ sized w 1 ≤ 8 := ⟨(List.cons.inj S.sizes).1, KL.Super.Hybrid.live_le _⟩
  have deep := C.deep; have val i (hi : i < layers) : w (i + 1) (key "layer") [0] = if i < depth w then 1 else 0 := deep.2 (i + 1) hi
  rw [e]; refine ⟨fun _ => .int Z.least, host (kit D), by simp [hosts, has], rfl, List.Subset.refl _, ?_⟩
  simp only [Hybrid.read, List.map_map, Function.comp_def, S.written (by omega)]
  refine host_is on ⟨Says.Menu.some_layer C f.1, deep.1⟩ val (fun i lt => ?_) ?_
  · have hi := lt.trans_le deep.1; have up := (val i hi).trans (if_pos lt); have l := second_is (D := D) (held := fun _ => .int Z.least) K hi up
    rw [layer, apply_ite (List.map _), apply_ite Dsl.Value.list, ← ite_not]
    refine either (fun a => ?_) fun a => ⟨of_decide_eq_true (not_not.1 a), list_is (.cons l .nil)⟩
    replace a := (K.bits hi 0 (by decide) up).2 fun z => a (decide_eq_true z)
    refine ⟨a, list_is (.cons (mixer_is K hi a (fun u => ?_) ⟨rfl, S.least⟩) (.cons l .nil))⟩
    have := ((further_of s u h).1.2 has i hi a 7 le_rfl).symm.trans ((K.kept 1 (by decide)).runs.2 7 le_rfl); unfold sized at few; split_ifs at this <;> omega
  simp only [Ends.fields, List.forall_mem_cons]
  refine ⟨⟨by decide, _, rfl, .atom⟩, ⟨by decide, _, rfl, used_is fun _ _ => rfl⟩, ⟨by decide, _, rfl, count_is (List.forall_mem_singleton.2 (K.kept 0 (by decide))) (by simp [Eval.Hybrid.ends, width]) K.tidy.width.2⟩,
    ⟨by decide, _, rfl, .atom⟩, ⟨by decide, _, rfl, ?_⟩, ⟨by decide, _, rfl, ?_⟩, nofun⟩ <;> entries
  · entries; refine one_is (i := 0) (key := "model/super/start_epsilon") (bits := 69) (least := 0) rfl fun n _ e => .trans ?_ e
    simp only [Eval.Hybrid.ends, firstLeast, S.plain _ (show "model/super/start_epsilon/low" ∈ _ by simp), S.plain _ (show "model/super/start_epsilon/high" ∈ _ by simp)]; rfl
  · exact gain_is
end KL.Menu.Views.Super
