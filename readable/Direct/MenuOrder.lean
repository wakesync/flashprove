-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the format of a class's weights says of switches, masks and words. -/
import Direct.MenuFit
import Direct.MenuViews
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Readable.Menu
open KL.Menu (Depth layers)
variable [Setting] {name : String} {f : List ℕ → ℤ} {w : Tensors} {W : Spec.World} {i : ℕ} {x : Both}
theorem lit_zero {n} (r : (Reading.flat ("mask/" ++ name) [n + 1]).Holds wordOf f) : Lit name 0 ↔ (f [0] : F) = 1 := by
  rw [r [0] (.cons n.succ_pos .nil)]; rfl
theorem switch_of (r : (Reading.flat ("mask/" ++ name) [1]).Holds wordOf f) (b : f [0] = 0 ∨ f [0] = 1) : Limit name 1 ∧ (Lit name 0 ↔ f [0] = 1) := by
  have e : maskValue (maskNamed name 1).words 0 = f [0] := (r [0] (.cons one_pos .nil)).symm
  refine ⟨⟨fun i h => by rw [Nat.lt_one_iff.1 h]; rfl, ?_, by rintro _ ⟨⟩ i h; rw [Nat.lt_one_iff.1 h]; rfl⟩, (lit_zero r).trans ?_⟩
  · rcases b with b | b; exacts [⟨0, by simp [e, b]⟩, ⟨1, by simp [e, b]⟩]
  · rcases b with b | b <;> simp [b]
theorem star_val {n} [Limit name n] (r : (Reading.cycle ("mask/" ++ name) 1 n 1).Holds wordOf f) (small : ∀ l, 2 * |f l| < Spec.prime) (lt : i < n) :
    f [i] = if Lit name i then 1 else 0 := bit_val (small _) (by rw [r i (by omega), Nat.div_one, Nat.mod_eq_of_lt lt, Limit.word lt])
theorem seen_eq {K : KL.Menu.Parts} {k} (own : K.key .weight k = k) (split : k ≠ K.mask ++ "*") (off : ∀ q ∈ K.weights, k ≠ q.1) : K.seen w i k = w i k := by
  funext l; simp [KL.Menu.Parts.seen, World.weights, KL.Menu.Parts.see, KL.Menu.Parts.split, KL.Menu.Parts.spot, KL.Menu.Parts.name, ofWeights, own, split, show K.weights.lookup k = none from List.lookup_eq_none_iff.2 (by simpa using off)]
variable [Depth]
abbrev turnedOn (w : Tensors) (i : ℕ) (family kind : String) : ℤ := w i ("mask/" ++ family ++ "/" ++ kind) [0]
/-- The family's name, kinds and needs. -/
def Alike (G : KL.Menu.Family) (q : String × String) (needs : ℕ → List (String × ℕ × String)) : Prop := (G.name = q.1 ∧ G.whole = q.2) ∧
  (∀ y ∈ nesting, y.1 = q.1 → y.2 ∈ G.parts) ∧ (∀ y ∈ kinds, y.1 = q.1 → ∀ k ∈ y.2, k = q.2 ∨ ∃ z ∈ G.parts, k ∈ z.2) ∧
  ∀ i, (G.needs (i + 1)).map (fun y => (y.1, y.2.layer, y.2.key)) = needs (i + 1)
def intsNeeds (i : ℕ) := [("block", 0, "mask/d0"), ("block", 0, "mask/query"), ("block", 0, "mask/head0"), ("block", i, "mask/dense"),
  ("block", i, "mask/dense_groups"), ("experts", 0, "mask/expert0"), ("experts", 0, "mask/routed0")]
def superNeeds (_ : ℕ) := [("layer", 0, "mask/d0"), ("state_space", 0, "mask/group"), ("state_space", 0, "mask/member0"), ("attention", 0, "mask/query0"),
  ("attention", 0, "mask/key_head"), ("experts", 0, "mask/pick"), ("experts", 0, "mask/expert"), ("experts", 0, "mask/m0"), ("experts", 0, "mask/s0")]
def wideNeeds (i : ℕ) := [("block", 0, "mask/d0"), ("block", 0, "mask/wide_head0"), ("block", i, "mask/wide/dense"), ("block", i, "mask/wide/dense_groups"),
  ("experts", 0, "mask/wide_expert"), ("experts", 0, "mask/wide_group"), ("experts", i, "mask/wide/chosen")]
/-- The masks read their words, and the class has room for several picks and groups of neurons. -/
structure Limits' : Prop where
  (model : ∀ q ∈ modelMasks, Limit q.2.1 q.2.2.1) (layer : ∀ i < layers, ∀ q ∈ layerMasks, Limit (s!"layer{i}" ++ "/" ++ q.1) q.2)
  sizes : 1 < Depth.picks.2 ∧ 1 < 8192 / Depth.grain ∧ 0 < Depth.grain
section
theorem Limited.limits [Outline] (h : Limited) (deep : Model.layers = layers) (sizes : 1 < Depth.picks.2 ∧ 1 < 8192 / Depth.grain ∧ 0 < Depth.grain) :
    Limits' := ⟨h.1, deep ▸ h.2, sizes⟩
variable {fs : List KL.Menu.Family} (ok : KL.Menu.ok fs) (lim : Limits') (h : HasWording wordOf w)
include h
theorem switch_reads (lt : i < layers) {q k} (a : q ∈ kinds) (b : k ∈ q.2) :
    (Reading.flat ("mask/" ++ s!"{s!"layer{i}"}/{q.1}/{k}") [1]).Holds wordOf (w (i + 1) ("mask/" ++ q.1 ++ "/" ++ k)) :=
  h.layer i lt _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, a, List.mem_map_of_mem b⟩))))
theorem mask_reads {q} (a : q ∈ modelMasks) : (Reading.flat ("mask/" ++ q.2.1) [q.2.2.1]).Holds wordOf (w 0 ("mask/" ++ q.1)) ∧
    (Reading.cycle ("mask/" ++ q.2.1) 1 q.2.2.1 q.2.2.2).Holds wordOf (w 0 ("mask/" ++ q.1 ++ "*")) := by
  constructor <;> refine h.model (_, _) ?_ <;> iterate 5 refine List.mem_append_left _ ?_
  exacts [List.mem_flatMap.2 ⟨_, a, .head _⟩, List.mem_flatMap.2 ⟨_, a, .tail _ (.head _)⟩]
theorem mask_reads' (lt : i < layers) {q} (a : q ∈ layerMasks) : let name := "mask/" ++ (s!"layer{i}" ++ "/" ++ q.1)
    (Reading.flat name [q.2]).Holds wordOf (w (i + 1) ("mask/" ++ q.1)) ∧ (Reading.cycle name 1 q.2 1).Holds wordOf (w (i + 1) ("mask/" ++ q.1 ++ "*")) := by
  constructor <;> refine h.layer i lt (_, _) ?_ <;> iterate 3 refine List.mem_append_left _ ?_
  exacts [List.mem_flatMap.2 ⟨_, List.mem_map_of_mem a, .head _⟩, List.mem_flatMap.2 ⟨_, List.mem_map_of_mem a, .tail _ (.head _)⟩]
include ok lim
theorem orderly_of {I S X} (p : (KL.Menu.common fs).Passes [] w) (s : [I, S, X] ⊆ fs)
    (like : Alike I ("ints", "block") intsNeeds ∧ Alike S ("super", "layer") superNeeds ∧ Alike X ("wide", "block") wideNeeds)
    (further : ∀ i < layers, ∀ k ∈ ["q", "k", "o", "down"], Spec.prime ∣ turnedOn w (i + 1) "wide" k * (1 - turnedOn w (i + 1) "wide" "block"))
    (bytes : ∀ i < layers, ∀ b < 3, Spec.prime ∣ w (i + 1) "mask/bytes*" [b] - turnedOn w (i + 1) "super" "two_bytes" * (if b < 2 then 1 else 0) -
      turnedOn w (i + 1) "super" "three_bytes")
    (groups : Depth.far → ∀ i < layers, Spec.prime ∣ turnedOn w (i + 1) "super" "state_space" * (∑ j ∈ Finset.range 8, w 0 "mask/group*" [j] - 8)) : Orderly := by
  obtain ⟨G, C⟩ := KL.Menu.chosen ok p
  have fam q (m : q ∈ leads) : ∃ Y ∈ fs, ∃ n, Alike Y q n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl; exacts [⟨I, s (by simp), _, like.1⟩, ⟨S, s (by simp), _, like.2.1⟩, ⟨X, s (by simp), _, like.2.2⟩]
  have on {Y : KL.Menu.Family} {q n} (a : Alike Y q n) (i k) : Y.on i w k = turnedOn w i q.1 k := by rw [← a.1.1]; rfl
  have owner q (m : q ∈ leads) : Switch "start" q.1 "family" ∧ (Up "start" q.1 "family" ↔ turnedOn w 0 q.1 "family" = 1) := by
    obtain ⟨Y, y, _, a⟩ := fam q m
    refine switch_of (h.model (_, _) ?_) (a.1.1 ▸ ((C.tidy Y y).lead 0 (Nat.zero_le _)).imp_right And.left)
    iterate 4 refine List.mem_append_left _ ?_
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨(q.1, _), List.mem_map_of_mem (List.mem_map_of_mem (f := Prod.fst) m), .head _⟩)
  have lead i (lt : i < layers) {Y q n} (y : Y ∈ fs) (a : Alike Y q n) : turnedOn w (i + 1) q.1 q.2 = 0 ∨ turnedOn w (i + 1) q.1 q.2 = 1 ∧ turnedOn w 0 q.1 "family" = 1 := by
    simpa only [on a, KL.Menu.Family.lead, a.1.2, Nat.succ_ne_zero, if_false] using (C.tidy Y y).lead (i + 1) lt
  have bit i (lt : i < layers) q (m : q ∈ kinds) k (j : k ∈ q.2) : turnedOn w (i + 1) q.1 k = 0 ∨ turnedOn w (i + 1) q.1 k = 1 := by
    obtain rfl | ⟨l, c, e⟩ : q = ("all", ["identity"]) ∨ ∃ l ∈ leads, q.1 = l.1 := by revert q; simp [kinds]
    · cases List.mem_singleton.1 j; have : turnedOn w (i + 1) "all" "identity" = _ := C.skip i lt
      dsimp only; rw [this]; split <;> simp
    obtain ⟨Y, y, _, a⟩ := fam l c
    obtain rfl | ⟨z, b, d⟩ := a.2.2.1 q m e k j
    exacts [e ▸ (lead i lt y a).imp_right And.left, e ▸ on a .. ▸ ((C.tidy Y y).parts i lt z b).2 k d]
  have sw i lt q m k j := switch_of (switch_reads h lt m j) (bit i lt q m k j)
  have up i (lt : i < layers) family k (m : ∃ q ∈ kinds, q.1 = family ∧ k ∈ q.2) : (Up s!"layer{i}" family k ↔ turnedOn w (i + 1) family k = 1) ∧
      (turnedOn w (i + 1) family k = 0 ∨ turnedOn w (i + 1) family k = 1) := let ⟨q, a, b, c⟩ := m; b ▸ ⟨(sw i lt q a k c).2, bit i lt q a k c⟩
  obtain ⟨W, ⟨small, -⟩, rfl, p⟩ := p
  have z a m := (p.of_all (.head _) _ ok_zero).zero a m
  have one {y : ℤ} (d : Spec.prime ∣ 1 - y) : (y : F) = 1 := by have := cast_zero.2 d; push_cast at this; exact (sub_eq_zero.1 this).symm
  refine ⟨lim.model, lim.layer, lim.sizes, fun q m => (owner q m).1, fun i lt q m k j => (sw i lt q m k j).1, fun i lt q m => ?_, fun i lt q m u => ?_,
    ⟨(lit_zero (mask_reads h (.head _)).1).2 (one (by simpa using! z _ (.tail _ (.tail _ (.head _))))), fun i lt => ?_⟩,
    fun i lt k m u => ?_, fun i lt b l => ?_, fun far i lt u j l => ?_⟩
  · obtain ⟨⟨l, c, e⟩, a, b, two, k⟩ : (∃ l ∈ leads, q.1 = l.1) ∧ ∃ a b, q.2.2 = [a, b] ∧ ∀ k ∈ [q.2.1, a, b], ∃ y ∈ kinds, y.1 = q.1 ∧ k ∈ y.2 := by
      revert q; unfold nesting kinds; split <;> simp
    obtain ⟨Y, y, _, o⟩ := fam l c; have := ((C.tidy Y y).parts i lt _ (o.2.1 q m e)).1
    simp only [List.forall_mem_cons] at k; have k1 := up i lt _ _ k.1; have k2 := up i lt _ _ k.2.1; have k3 := up i lt _ _ k.2.2.1
    simp only [two, on o, ← e, List.map, List.sum_cons, List.sum_nil] at this
    simp only [two, List.exists_mem_cons_iff, List.pairwise_pair, k1.1, k2.1, k3.1, List.not_mem_nil, false_and, exists_false, or_false]; omega
  · obtain ⟨Y, y, _, a⟩ := fam q m
    have k : ∃ y ∈ kinds, y.1 = q.1 ∧ q.2 ∈ y.2 := by revert q; simp [kinds]
    have u := (up i lt _ _ k).1.1 u; have o := ((lead i lt y a).resolve_left (by omega)).2
    obtain rfl := (C.others Y y).resolve_right (by rw [on a]; omega)
    have d j l := C.deep.2 (j + 1) l; simp only [on a, KL.Menu.Family.lead, a.1.2, Nat.succ_ne_zero, if_false] at d
    refine ⟨(owner q m).2.2 o, fun j l => (up j (by omega) _ _ k).1.2 ?_⟩
    have := d i lt; rw [d j (by omega), if_pos (by split at this <;> omega)]
  · have need {Y q n} (y : Y ∈ fs) (a : Alike Y q n) {k j key} (m : (k, j, key) ∈ n (i + 1)) (u : Up s!"layer{i}" q.1 k)
        (c : ∃ y ∈ kinds, y.1 = q.1 ∧ k ∈ y.2 := by simp [kinds]) : (W.weights j key [0] : F) = 1 := by
      obtain ⟨r, b, ⟨⟩⟩ := List.mem_map.1 (a.2.2.2 i ▸ m)
      have := z _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, List.mem_append_right _
        (List.mem_flatMap.2 ⟨Y, y, List.mem_append_right _ (List.mem_map_of_mem b)⟩)⟩))
      exact one (by simpa only [Ex.val_mul, show (Y.switch (i + 1) r.1).val W _ = 1 from (on a ..).trans ((up i lt _ _ c).1.1 u), one_mul, Ex.val_sub] using! this)
    have a key {name} (e : (W.weights 0 ("mask/" ++ key) [0] : F) = 1) (m : (key, name) ∈ modelMasks.map fun q => (q.1, q.2.1) := by simp [modelMasks]) :
        Lit name 0 := by
      obtain ⟨⟨_, _, _ | n, _⟩, j, ⟨⟩⟩ := List.mem_map.1 m; swap; · exact (lit_zero (mask_reads h j).1).2 e
      have := lim.sizes; replace j := List.mem_map_of_mem (f := (·.2.2.1)) j
      simp only [modelMasks, List.map, List.mem_cons, List.not_mem_nil, or_false] at j; omega
    have b key n (e : (W.weights (i + 1) ("mask/" ++ key) [0] : F) = 1) (m : (key, n + 1) ∈ layerMasks := by decide) : Lit (s!"layer{i}" ++ ("/" ++ key)) 0 :=
      String.append_assoc ▸ (lit_zero (mask_reads' h lt m).1).2 e
    have nI := @need _ _ _ (s (.head _)) like.1; have nS := @need _ _ _ (s (.tail _ (.head _))) like.2.1
    have nX := @need _ _ _ (s (.tail _ (.tail _ (.head _)))) like.2.2
    simp only [needed, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun u => ⟨a "query" (nI ?_ u), a "head0" (nI ?_ u), b "dense" 3 (nI ?_ u), b "dense_groups" 63 (nI ?_ u)⟩,
      fun u => ⟨a "expert0" (nI ?_ u), a "routed0" (nI ?_ u)⟩, fun u => ⟨a "group" (nS ?_ u), a "member0" (nS ?_ u)⟩,
      fun u => ⟨a "query0" (nS ?_ u), a "key_head" (nS ?_ u)⟩, fun u => ⟨a "pick" (nS ?_ u), a "expert" (nS ?_ u), a "m0" (nS ?_ u), a "s0" (nS ?_ u)⟩,
      fun u => ⟨a "wide_head0" (nX ?_ u), b "wide/dense" 3 (nX ?_ u), b "wide/dense_groups" 63 (nX ?_ u)⟩,
      fun u => ⟨a "wide_expert" (nX ?_ u), a "wide_group" (nX ?_ u), b "wide/chosen" 7 (nX ?_ u)⟩⟩ <;> simp [intsNeeds, superNeeds, wideNeeds]
  · have c : ∃ y ∈ kinds, y.1 = "wide" ∧ k ∈ y.2 := by revert k; simp [kinds]
    have := further i lt k m; rw [(up i lt _ _ c).1.1 u, one_mul] at this; have o := up i lt "wide" "block" (by simp [kinds])
    exact o.1.2 (o.2.resolve_left fun e => by simpa [e] using one this)
  · have := lim.layer i lt _ (.head _); have r := star_val (mask_reads' h lt (.head _)).2 (small _) l
    have a := up i lt "super" "two_bytes" (by simp [kinds]); have c := up i lt "super" "three_bytes" (by simp [kinds])
    have d := bytes i lt b l; rw [String.append_assoc (s₂ := "/")] at r
    rw [show W.weights _ "mask/bytes*" _ = if Lit (s!"layer{i}" ++ "/bytes") b then 1 else 0 from r] at d
    replace d := zero_of_small d (by rw [Spec.prime_val, abs_lt]; rcases a.2 with e | e <;> rw [e] <;> split_ifs <;> omega)
    rw [a.1, c.1]; rcases a.2 with e | e <;> rw [e] at d ⊢ <;> split_ifs at d <;> simp only [*] <;> simp <;> omega
  · have m : ("group", "group", 8, 1) ∈ modelMasks := by repeat constructor
    have := lim.model _ m; have r j (l : j < 8) : W.weights 0 "mask/group*" [j] = if Lit "group" j then 1 else 0 := star_val (mask_reads h m).2 (small _) l
    have d := groups far i lt; rw [(up i lt _ _ (by simp [kinds])).1.1 u, one_mul, Finset.sum_congr rfl fun j m => r j (Finset.mem_range.1 m)] at d
    by_contra no
    have le := Finset.sum_lt_sum (s := Finset.range 8) (f := fun j => if Lit "group" j then (1 : ℤ) else 0) (g := fun _ => 1) (fun _ _ => by split <;> simp)
      ⟨j, Finset.mem_range.2 l, by simp [no]⟩
    have ge := Finset.sum_nonneg (s := Finset.range 8) (f := fun j => if Lit "group" j then (1 : ℤ) else 0) fun _ _ => by split <;> simp
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at le
    have := zero_of_small d (by rw [Spec.prime_val, abs_lt]; omega); omega
omit ok lim h in
theorem super_seen {K P : KL.Menu.Parts} {k} (a : K.own = false ∧ K.mask = "" ∧ ∀ q ∈ K.weights, k ≠ q.1) (b : P.own = false ∧ P.mask = "" ∧ ∀ q ∈ P.weights, q.1 = "mask/pick*")
    (c : k ≠ "" ++ "*" ∧ k ≠ "mask/pick*" := by decide) : K.seen (P.seen w) i k = w i k :=
  (seen_eq (by simp [KL.Menu.Parts.key, a]) (a.2.1 ▸ c.1) a.2.2).trans (seen_eq (by simp [KL.Menu.Parts.key, b]) (b.2.1 ▸ c.1) fun q m => b.2.2 q m ▸ c.2)
omit ok lim h in
theorem bytes_of {b} (l : b < 3) {z : List Spec.Ex} (k : ∀ e, Ok e → ∀ a ∈ (Super.Hybrid.counts i).zero.headD 0 :: z, Spec.prime ∣ a.val W e) :
    Spec.prime ∣ W.weights i "mask/bytes*" [b] - turnedOn W.weights i "super" "two_bytes" * (if b < 2 then 1 else 0) - turnedOn W.weights i "super" "three_bytes" := by
  have := k _ (ok_zero.update (v := ⟨2, 37⟩) (Nat.le_of_lt_succ l)) _ (.head _)
  interval_cases b <;> simpa [Super.Hybrid.counts, Rules.all, Super.Hybrid.masks, KL.Menu.Mask.on, Super.Hybrid.piece, Super.Hybrid.Bytes.top] using! this
variable (format : (KL.Menu.body fs).Format w)
include format
attribute [local instance] Depth.reach
theorem orderly_near {D} (near : Depth.far = false) (s : [KL.Menu.ints D, KL.Menu.super, KL.Menu.broad] ⊆ fs) : Orderly := by
  obtain ⟨U, -, u, a⟩ := format.2 _ (s (.tail _ (.head _))); obtain ⟨V, -, v, b⟩ := format.2 _ (s (.tail _ (.tail _ (.head _))))
  refine orderly_of ok lim h format.1 s ⟨⟨⟨rfl, rfl⟩, ?_, ?_, fun _ => by computes⟩, ⟨⟨rfl, rfl⟩, ?_, ?_, fun _ => by computes⟩, ⟨rfl, rfl⟩, ?_, ?_, fun _ => by computes⟩ (fun i lt k m => ?_) (fun i lt j l => ?_) (by simp [near])
  iterate 6 simp only [nesting, kinds, near]; exact of_decide_eq_true (by computes)
  · have e k (m : k ∈ ["block", "q", "k", "o", "down"]) : V ⟨.weight, i + 1, "mask/wide/" ++ k⟩ [0] = turnedOn w (i + 1) "wide" k :=
      congrFun ((congrFun₂ v _ _).trans (seen_eq ?_ ?_ ?_)) _
    · have := ((((b.of_all (List.mem_map_of_mem (List.mem_range.2 (Nat.succ_lt_succ lt)))).of_all (.head _)).of_all
        (List.mem_map_of_mem m)).of_all (.head _) _ ok_zero).zero _ (.head _)
      rw [← e k (.tail _ m), ← e _ (.head _), mul_one_sub]; simpa [Broad.inBlock, Broad.switch, Ints.weight] using this
    all_goals revert k; exact of_decide_eq_true (by computes)
  · have e k (m : k ∈ ["mask/bytes*", "mask/super/two_bytes", "mask/super/three_bytes"]) : U.weights (i + 1) k = w (i + 1) k :=
      (congrFun₂ u _ _).trans (super_seen ⟨rfl, rfl, ?_⟩ ⟨rfl, rfl, List.forall_mem_map.2 fun _ _ => rfl⟩ ?_)
    · have := bytes_of l fun e o => (((a.of_all (.tail _ (List.mem_map_of_mem (List.mem_range.2 lt)))).of_all (.head _)).of_all (.head _) e o).zero
      rwa [turnedOn, turnedOn, e _ (by decide), e _ (by decide), e _ (by decide)] at this
    all_goals revert k; exact of_decide_eq_true (by computes)
theorem orderly_far [KL.Reach.Deal] {c} (far : Depth.far) (s : [KL.Reach.ints c, KL.Reach.super, KL.Reach.unserved] ⊆ fs) : Orderly := by
  obtain ⟨U, -, u, a⟩ := format.2 _ (s (.tail _ (.head _))); obtain ⟨V, -, v, b⟩ := format.2 _ (s (.tail _ (.tail _ (.head _))))
  have e i k (m : k ∈ ["mask/bytes*", "mask/super/two_bytes", "mask/super/three_bytes", "mask/super/state_space", "mask/group*"]) : U.weights i k = w i k := by
    refine (congrFun₂ u _ _).trans (super_seen ⟨rfl, rfl, ?_⟩ ⟨rfl, rfl, List.forall_mem_map.2 fun _ _ => rfl⟩ ?_) <;> revert k <;> exact of_decide_eq_true (by computes)
  have z i lt e o := (((a.of_all (.tail _ (List.mem_map_of_mem (a := i) (List.mem_range.2 lt)))).of_all (.head _)).of_all (.head _) e o).zero
  refine orderly_of ok lim h format.1 s ⟨⟨⟨rfl, rfl⟩, ?_, ?_, fun _ => by computes⟩, ⟨⟨rfl, rfl⟩, ?_, ?_, fun _ => by computes⟩, ⟨rfl, rfl⟩, ?_, ?_, fun _ => by computes⟩ (fun i lt k m => Dvd.dvd.mul_right ?_ _) (fun i lt j l => ?_) fun _ i lt => ?_
  iterate 6 simp only [nesting, kinds, far]; exact of_decide_eq_true (by computes)
  · exact v ▸ (b _ ok_zero).zero _ (.tail _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, List.mem_map_of_mem (.tail _ (.tail _ (.tail _ m)))⟩)))
  · have := bytes_of l (z i lt); rwa [turnedOn, turnedOn, e _ _ (by decide), e _ _ (by decide), e _ _ (by decide)] at this
  · rw [turnedOn, ← e _ _ (by decide), ← e 0 _ (by decide)]
    simpa [Super.Hybrid.Far.entries, Super.Hybrid.Far.masks, KL.Menu.Mask.on, Super.Hybrid.group, Super.Hybrid.Shape.group] using! z i lt _ ok_zero _ (.tail _ (.head _))
end
/-! ## Words in a family's view -/
variable {P : KL.Menu.Parts}
section
variable [O : Orderly] {cut : String} (h : PlainWording x) (m : P.mask = "mask/" ++ cut)
  (s : (cut, 4) ∈ layerMasks ∧ (cut ++ "_groups", 64) ∈ layerMasks)
include h m s
theorem parts_val (lt : i < layers) : (∀ j < 4, x.W (P.parts (i + 1)).name [j] = if Lit (s!"layer{i}" ++ ("/" ++ cut)) j then 1 else 0) ∧
    ∀ j < 64, x.W (P.groups (i + 1)).name [j] = if Lit (s!"layer{i}" ++ ("/" ++ cut) ++ "_groups") j then 1 else 0 := by
  have : LayerNo s!"layer{i}" i := ⟨rfl, lt⟩
  have ne : ∀ q ∈ layerMasks, q.1 ≠ "" := by decide
  have := O.bound (layer := s!"layer{i}") s.1; have := O.bound (layer := s!"layer{i}") s.2
  simpa only [KL.Menu.Parts.parts, KL.Menu.Parts.groups, KL.Menu.Mask.name, m, String.append_assoc] using And.intro
    (fun j => star_val (i := j) (name := s!"layer{i}" ++ ("/" ++ cut)) (h.star' s.1 (ne _ s.1)) (x.small _))
    fun j => star_val (i := j) (name := s!"layer{i}" ++ ("/" ++ (cut ++ "_groups"))) (h.star' s.2 (ne _ s.2)) (x.small _)
theorem Wording.bits : PartBits P x.W := fun _ lt => (parts_val h m s lt).imp (fun a j l => by rw [a j l]; split <;> simp) fun a j l => by rw [a j l]; split <;> simp
theorem Wording.look {κ} (k : ∀ key, P.key .weight key = κ key) (no : ∀ q ∈ modelReadings, q.1 ≠ κ ("mask/" ++ cut ++ "*")) :
    Wording κ cut ((Look.of P).both x) := by
  have same i key (ne : key ≠ "mask/" ++ cut ++ "*") : ((Look.of P).both x).W ⟨.weight, i, key⟩ = x.W ⟨.weight, i, κ key⟩ :=
    ((Look.of P).same _ _ fun c => ne (m ▸ (of_decide_eq_true c.1).2)).trans (k key ▸ rfl)
  have star : ∀ layer, ∀ q ∈ layerReadings layer, q.1 ≠ "mask/" ++ "" ++ "*" := fun layer q j => by
    have : "mask/*" ∉ (layerReadings layer).map (·.1) := by unfold layerReadings kinds; split <;> exact of_decide_eq_true (by computes)
    exact fun e => this (List.mem_map.2 ⟨q, j, e⟩)
  refine ⟨fun key r j => ?_, fun i lt key r ne j => ?_, fun _ i lt j l => ?_⟩
  · rw [Both.Reads, same _ _ fun e => no _ j (e ▸ rfl)]; exact h.model _ _ j
  · rw [Both.Reads, same _ _ ne]; exact h.layer i lt _ _ (star _ _ j) j
  · have := parts_val h m s lt
    refine (if_pos ⟨by simp [KL.Menu.Parts.split, m], by simp [m]⟩).trans ?_
    simp only [List.headD, this.1 (j / 64) (by omega), this.2 (j % 64) (by omega)]; simp
omit m s
theorem model_keys : ∀ k ∈ ["mask/dense*", "mask/wide/dense*"], k ∉ modelReadings.map (·.1) := by
  unfold modelReadings modelNumbers; split <;> exact of_decide_eq_true (by computes)
theorem Wording.ints (own : P.own = false := by rfl) (m : P.mask = "mask/dense" := by rfl) : PartBits P x.W ∧ IntsWording ((Look.of P).both x) :=
  ⟨h.bits (cut := "dense") m (by decide), h.look m (by decide) (by simp [KL.Menu.Parts.key, own]) fun q j e => model_keys h _ (.head _) (List.mem_map.2 ⟨q, j, e⟩)⟩
theorem wide_key (key) : KL.Menu.broadParts.key .weight key = wideKey key := by
  unfold wideKey KL.Menu.Parts.key; cases KL.Menu.Parts.shared key <;> rfl
theorem Wording.wide : PartBits KL.Menu.broadParts x.W ∧ WideWording ((Look.of KL.Menu.broadParts).both x) :=
  ⟨h.bits (cut := "wide/dense") (by rfl) (by decide), h.look rfl (by decide) (wide_key h) fun q j e =>
    model_keys h _ (.tail _ (.head _)) (List.mem_map.2 ⟨q, j, e.trans (by decide +kernel)⟩)⟩
end
/-- Weights in a family's view. -/
theorem BookedAt.look [Outline] [Booked] {κ layer family l} (b : BookedAt κ layer family i l) (k : ∀ key, P.key .weight key = κ key)
    (ne : ∀ q ∈ l, q.1 ≠ P.mask ++ "*") : @BookedAt _ _ (Look.of P).booked id layer family i l :=
  fun q m => ⟨fun c => ne q m (of_decide_eq_true c.1).2, by have := b q m; rwa [← k] at this⟩
end Readable.Direct
