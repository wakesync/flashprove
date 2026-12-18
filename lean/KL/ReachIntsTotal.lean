-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachIntsTotal.lean: the integer family on dealt requests pays its debts for completeness (after MenuIntsTotal). -/
import KL.ReachIntsFill
set_option linter.unusedSectionVars false
namespace KL.Reach.Int
open Finset Function Spec KL.Ints Sized
open Llama (Dial)
open Menu (Family layers)
attribute [local instance] Reach.far
variable (c : Cells) [Deal] [Menu.Depth] {w : Tensors}
/-- Untrusted: the kind that a cell belongs to, and its indices. -/
def owners : Std.HashMap String (ℕ × List Ix) := .ofList ((kinds c 1).zipIdx.flatMap fun (q, k) =>
  (q.2.2.bits.map (fun b => (b.1.table, b.1.ixs)) ++ q.2.2.zero.filterMap fun | .add a _ => q.1.head a | _ => none).map fun b => (b.1.key, k, b.2))
def marksOf (o : Std.HashMap String (ℕ × List Ix)) : Marks := fun n => if n.kind = .cell ∧ n.key ∈ layerKeys then o[n.key]?.map fun q => let i := n.layer % 1024
  (gate i ([if i = 0 then "family" else "block", "far", "plain"].getD q.1 "experts"), q.2.reverse.map fun | .on [v] => ((Sized.under (if q.1 = 3 then part else Sized.whole i) 0).find v).map (·.2) | _ => none) else none
/-- Each kind's cells are cut by its switch and masks. -/
def cut : Bool := let M := marksOf (owners c); let _ := rooms; let _ := dial c; (once c).reads (onceKeys c) boundData ∧ ∀ i ≤ layers, let a := (beneath (Sized.whole i) (awake i)).cuts M (gate i (Sized.family.lead i)) []
  let x := (Sized.under part (switch i "experts")).cuts M (gate i "experts") [gate i "block"]
  a (tables c i) (layer c i) ∧ (i ≠ 0 → a [] (promisedWhole room i) ∧ (Sized.under [Menu.wide] (switch i "plain")).cuts M (gate i "plain") [gate i "block"] [inner.inner room i none] (inner.inner room i none).own ∧
    x [routedInner room i, routedTable room i] (routing room i) ∧ x [⟨choice room i, 51, [], {}⟩] (promisedPart room i) ∧ (beneath farMasks (switch i "far")).cuts M (gate i "far") [gate i "block"] (farTables c i) (farAll c i))
variable {c}
attribute [local irreducible] Menu.Mask.live layer tables routing routedInner routedTable Norm.inner Masks.cuts once onceKeys Rules.reads farAll farTables
/-- From the rules of the live kinds at their sizes to all rules on the rooms. -/
theorem roomed (k : cut c) (T : (family c).Tidy w) {H : World → Prop} (h : Fills (Keyed layerKeys) fun W => H W → W.weights = w → ∀ i ≤ layers, (family c).on i w ((family c).lead i) = 1 → ∀ e, Ok e → let _ := shape i w
      (layer c i).At W e ∧ (i ≠ 0 → ((promisedWhole room i).At W e ∧ (inner.inner room i none).own.At W e) ∧ (w i "mask/ints/experts" [0] = 1 → (routing room i).At W e ∧ (promisedPart room i).At W e) ∧ (isFar (w i) → (farAll c i).At W e)))
    (blind : ∀ W W' : World, (∀ m, ¬Keyed layerKeys m → W m = W' m) → ((∀ m l, 2 * |W' m l| < prime) → ∀ m l, 2 * |W m l| < prime) → H W' → H W) :
    Fills (Keyed layerKeys) fun W => H W → W.weights = w → ∀ i ≤ layers, ((family c).rules room i).Hold W ∧ ((family c).promised room i).Hold W := h.clip ((marksOf (owners c)).alive (ofWeights w)) fun W W' same zero small h y hw i hi => by
  let _ := dial c
  have out (m) (n : ¬Keyed layerKeys m) : W m = W' m := funext fun l => (same m l (absurd · n)).symm
  obtain rfl : W.weights = w := (funext₂ fun _ _ => out ⟨.weight, _, _⟩ (nomatch ·.1)).trans hw
  replace k := (of_decide_eq_true k).2 i hi; replace h := h (blind W W' out small y) rfl i hi
  have n := natural (c := c) (shape i W.weights) i; have n' := Sized.natural (B := room) (d := dial c) (.inr ⟨rfl, .inr rfl⟩) (shape i W.weights) i; have T' := tidy_old T
  generalize owners c = o at *
  have al (m l) : (marksOf o).alive W m l ↔ (marksOf o).alive (ofWeights W.weights) m l := forall₂_congr fun q k => by
    simp only [marksOf, Option.mem_def, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at k
    obtain ⟨-, x, -, rfl⟩ := k
    refine and_congr .rfl (forall₄_congr fun a b k z => ?_)
    obtain ⟨y, -, u⟩ := List.mem_map.1 (List.of_mem_zip b).1
    rw [← u] at z; split at z; swap; · cases z
    obtain ⟨z, z', rfl⟩ := Option.mem_map.1 z; obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some z'); rfl
  have key {K : Masks} {g also ts R} (k : K.cuts (marksOf o) g also ts R) (s h) : (Rules.all [K.rules R, {zero := ts.flatMap K.zeros}]).Hold W' ∧ Rules.Hold {zero := (hashed R).flatMap K.zeros} W' :=
    have z {ts} k := Masks.hold_clip (ts := ts) (W' := W') k s (fun m l a => same m l fun _ => (al m l).1 a) (fun m l a => zero m l (by_contra fun n => a (by simp [Marks.alive, marksOf, show ¬(_ ∧ _) from n])) (mt (al m l).2 a)) h
    ⟨z k, (z (cuts_hashed k)).of_all (.tail _ (.head _))⟩
  have cast {R R' : Rules} (e : R = R') (h : R'.Hold W) : R.Hold W := e ▸ h
  have top {R} (z : (family c).on i W.weights ((family c).lead i) = 1 → Rules.Hold (Rules.to _ R) W) {ts} k := key (K := beneath (Sized.whole i) (awake i)) (g := gate i (Sized.family.lead i)) (also := []) (ts := ts) k rfl
    ((T'.lead i hi).imp ((on_is _).symm.trans ·) fun u => ⟨⟨(on_is _).symm.trans u.1, nofun⟩, _, whole_lives T' hi u.1 0, z u.1⟩)
  have a := top (fun u => cast n.1.2 fun e he => (h u e he).1) k.1
  obtain _ | i := i; · exact ⟨.all (List.forall_mem_singleton.2 a.1), .all (List.forall_mem_cons.2 ⟨fun _ _ => ⟨nofun, nofun, nofun⟩, List.forall_mem_singleton.2 a.2⟩)⟩
  have h0 := i.succ_ne_zero; have kd := kind T' hi h0; replace k := k.2 h0; have fr := far_is T hi h0
  have up {x} (u : Sized.family.on (i + 1) W.weights x = 1) (b : Sized.family.on (i + 1) W.weights "block" = 1) : W (gate (i + 1) x) [0] = 1 ∧ ∀ k ∈ [gate (i + 1) "block"], W k [0] ≠ 0 :=
    ⟨(on_is _).symm.trans u, List.forall_mem_singleton.2 (((on_is _).symm.trans b).trans_ne one_ne_zero)⟩
  have x {R} (z : (∀ e, Ok e → _) → Rules.Hold (Rules.to _ R) W) {ts} k := key (K := Sized.under part (switch (i + 1) "experts")) (ts := ts) k rfl (kd.2.2.1.imp ((on_is _).symm.trans ·) fun u => have b := by omega
    ⟨up u b, _, part_lives T' hi h0 u _, z fun e he => ((h b e he).2 h0).2.1 ((on_is "experts").symm.trans u)⟩)
  have p := key k.2.1 rfl (kd.2.1.imp ((on_is _).symm.trans ·) fun u => have b := by omega
    ⟨up u b, _, wide_lives T' _, cast (congrArg Tab.own n'.2.1) fun e he => ((h b e he).2 h0).1.2⟩)
  have r := x (fun z => cast n'.2.2.2.2 fun e he => (z e he).1) k.2.2.1; have q := (x (fun z => cast (natural_promised _ i).2 fun e he => (z e he).2) k.2.2.2.1).1
  have f := key k.2.2.2.2 rfl ((em (isFar (W.weights (i + 1)))).symm.imp (fun u => fr.1.trans (if_neg u)) fun u => ⟨up (fr.1.trans (if_pos u)) (fr.2 u), _, far_lives T hi h0 (fr.2 u) _, cast n.2.2 fun e he => ((h (fr.2 u) e he).2 h0).2.2 u⟩)
  refine ⟨.all (List.forall_mem_cons.2 ⟨a.1, List.forall_mem_cons.2 ⟨f.1, List.forall_mem_cons.2 ⟨p.1, List.forall_mem_singleton.2 r.1⟩⟩⟩), .all (List.forall_mem_cons.2 ⟨.all (List.forall_mem_cons.2
    ⟨(top (fun u => cast (natural_promised _ i).1 fun e he => ((h u e he).2 h0).1.1) k.1).1.of_all (.head _), List.forall_mem_singleton.2 fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, (q e he).within⟩⟩),
    List.forall_mem_cons.2 ⟨a.2, List.forall_mem_cons.2 ⟨f.2, List.forall_mem_cons.2 ⟨p.2, List.forall_mem_singleton.2 r.2⟩⟩⟩⟩)⟩
  have bare {K : Masks} {a} (vs : List Var) (h : ∀ v ∈ vs, K.find v = none) : vs.foldr K.masked a = a := by induction vs <;> simp_all [Masks.masked]
  have z := (q e he).zero
  rw [show (Rules.all _).zero = (fun x g => [(Sized.under part g).live (x - x * live).free (x - x * live), x - x * g]) (chosenPlanes room (i + 1)) (switch (i + 1) "experts") by computes] at z
  beta_reduce at z; rw [Masks.live, bare _ fun v m => Option.isNone_iff_eq_none.1 ((List.all_eq_true (p := fun v => ((Sized.under part (switch (i + 1) "experts")).find v).isNone)).1 (by computes) v (List.mem_dedup.1 m))] at z
  exact ((z _ (.head _)).add ((z _ (.tail _ (.head _))).mul_right (1 - live.val W' e))).trans (dvd_of_eq (by values [Sized.under]; ring))
omit [Menu.Depth] in
theorem deal_kind : ∀ q ∈ Deal.data, q.1.kind = .data := List.forall_mem_append.2 ⟨by simp, List.forall_mem_flatMap.2 fun _ _ => by simp⟩
/-- **The integer family pays its debts for completeness.** -/
theorem served (f : fair c) (ok : Deal.ok) (k : fits c) (x : cut c) (same : Menu.tileData room = tiles room) : Served (family c) where
  once _ _ f := f.fills (keys := onceKeys c) (of_decide_eq_true x).1
  range _ _ _ T fm d hu _ ht := ranged f k T fm d hu ht
  off w T _ off := (roomed (H := fun _ => True) x T (.none fun _ _ _ i hi u => by have := T.lead i hi; omega) fun _ _ _ _ => id).imp fun _ h => h trivial
  live w u d T fm D hu := by
    refine (roomed (H := fun W => _ ∧ _ ∧ _ ∧ _) x T ((filled f k T fm D ok hu).imp fun W h a b i hi up => h a.1 b a.2.1 a.2.2.1 a.2.2.2 i (by have := D.2 i hi; split_ifs at this <;> omega)) ?_).imp
      fun W h a b c d e => h ⟨same ▸ a, c, d, fun i hi => by simpa only [min_eq_left hi] using e i (hi.trans D.1)⟩ b
    intro W W' eq small ⟨a, b, y, d⟩
    have w : W.weights = W'.weights := funext₂ fun _ _ => eq ⟨.weight, _, _⟩ (nomatch ·.1)
    have s (i key) (k : key ∉ layerKeys := by decide) := eq ⟨.cell, i, key⟩ (k ·.2)
    have p (i x e) : Cell.bits ⟨⟨.cell, i, "stream"⟩, x⟩ W e = Cell.bits ⟨⟨.cell, i, "stream"⟩, x⟩ W' e := funext fun _ => congrFun (s i "stream") _
    refine ⟨⟨small a.small, fun q m => eq _ (fun k => ?_) ▸ a.data q m⟩, by rw [Filled, embedded, s 0 "embedded"]; exact b, ?_, ?_⟩
    · have : (tiles room ++ numbers).all (·.1.kind = .data) = true := by computes
      rw [← List.append_assoc] at m
      exact nomatch ((List.mem_append.1 m).elim (fun m => of_decide_eq_true (List.all_eq_true.1 this q m)) (deal_kind q)).symm.trans k.1
    · simpa only [Menu.Family.Streamed, Menu.stream, Menu.x, Menu.features, Ex.val_leaf, p, s _ "stream/x", s _ "stream/features", w] using y
    · simpa only [Menu.stream, p] using d
end KL.Reach.Int
