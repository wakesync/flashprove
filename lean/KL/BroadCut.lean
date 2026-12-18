-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadCut.lean: from the family wide's live kinds at their sizes to its rules on the rooms (after MenuIntsTotal). -/
import KL.BroadSizes
import KL.SpecClip
set_option linter.unusedSectionVars false
namespace KL.Broad
open Finset Function Spec KL.Ints
open Sized (hashed)
open Menu (layers)
variable [Reach] [Menu.Depth] {B : Batch} {w : Tensors}
def gate (i : ℕ) (kind : String) : Nm := ⟨.weight, i, "mask/wide/" ++ kind⟩
/-- Untrusted: the kind that a cell belongs to, and its indices. -/
def owners : Std.HashMap String (ℕ × List Ix) := .ofList ((kinds ⟨8, 1, 32, false⟩ 1).zipIdx.flatMap fun (q, k) =>
  (q.2.2.bits.map (fun b => (b.1.table, b.1.ixs)) ++ q.2.2.zero.filterMap fun | .add a _ => q.1.head a | _ => none).map fun b => (b.1.key, k, b.2))
def marks (o : Std.HashMap String (ℕ × List Ix)) : Marks := fun n => if n.kind = .cell ∧ n.key ∈ layerKeys then o[n.key]?.map fun q =>
  (gate n.layer (((if n.layer = 0 then "family" else "block") :: "plain" :: "experts" :: normedKinds).getD q.1 ""), q.2.reverse.map fun | .on [v] => ((under (if q.1 = 2 then part n.layer else whole n.layer) 0).find v).map (·.2) | _ => none) else none
variable (B) in
/-- Each kind's cells are cut by its switch and masks. -/
def cut : Bool := let M := marks owners; let _ := aimed; once.reads onceKeys onceData ∧ ∀ i ≤ layers, let a := (under (whole i) (awake i)).cuts M (gate i (family.lead i)) []; let x ms k := (under ms (switch i k)).cuts M (gate i k) [gate i "block"]
  a (tables B i) (layer B i) ∧ (i ≠ 0 → a [] (promisedWhole B i) ∧ x [Menu.wide] "plain" [inner.inner B i none] (inner.inner B i none).own ∧
    x (part i) "experts" [routedInner B i, lines B i, routedTable B i] (routing B i) ∧ x (part i) "experts" [] (promisedPart B i) ∧ ∀ k ∈ normedKinds, x (whole i) k [] (further B i k))
theorem natural_promised (Z : Shape) (i) : (@promisedWhole B (i + 1) rooms).to ((under (whole (i + 1)) 0).sized (Z.top Z.n)) = promisedWhole B (i + 1) ∧ (@promisedPart B (i + 1) rooms).to ((under (part (i + 1)) 0).sized (Z.top Z.r)) = promisedPart B (i + 1) := by
  constructor <;> computes
theorem cuts_hashed {K : Masks} {M g also ts R} (c : K.cuts M g also ts R) : K.cuts M g also (hashed R) R := by
  simp only [Masks.cuts, hashed, decide_eq_true_eq, List.map_map, List.all_append, Bool.and_eq_true, comp_def] at c ⊢; tauto
theorem data_kinds {L} : (Menu.tileData B ++ data B ++ B.layout L).all (·.1.kind = .data) = true := by
  unfold Menu.tileData; generalize Menu.Depth.reach = R; obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> computes
/-- The rules of a live layer's kinds, at its sizes. -/
def Met (B : Batch) (w : Tensors) (i : ℕ) (W : World) (e : Env) : Prop := let _ := shape i w
  (layer B i).At W e ∧ (i ≠ 0 → ((promisedWhole B i).At W e ∧ (inner.inner B i none).own.At W e) ∧ (lit (w i) "experts" = 1 → (routing B i).At W e ∧ (promisedPart B i).At W e) ∧ ∀ k ∈ normedKinds, lit (w i) k = 1 → (further B i k).At W e)
attribute [local irreducible] Menu.Mask.live layer tables routing routedInner routedTable lines further Norm.inner Masks.cuts once onceKeys Rules.reads
theorem roomed (c₀ : fits B) (c : cut B) (n : Natural B) (T : family.Tidy w) (f : family.Format w) {H : World → Prop} (h : Fills (Keyed layerKeys) fun W => H W → W.weights = w → ∀ i ≤ layers, family.on i w (family.lead i) = 1 → ∀ e, Ok e → Met B w i W e)
    (blind : ∀ W W' : World, (∀ m, ¬Keyed layerKeys m → W m = W' m) → ((∀ m l, 2 * |W' m l| < prime) → ∀ m l, 2 * |W m l| < prime) → H W' → H W) :
    Fills (Keyed layerKeys) fun W => H W → W.weights = w → ∀ i ≤ layers, (family.rules B i).Hold W ∧ (family.promised B i).Hold W := h.clip ((marks owners).alive (ofWeights w)) fun W W' same zero small h y hw i hi => by
  have out (m) (n : ¬Keyed layerKeys m) : W m = W' m := funext fun l => (same m l (absurd · n)).symm
  obtain rfl : W.weights = w := (funext₂ fun _ _ => out ⟨.weight, _, _⟩ (nomatch ·.1)).trans hw
  replace c := (of_decide_eq_true c).2 i hi; replace h := h (blind W W' out small y) rfl i hi; replace n := n (shape i W.weights) i
  generalize owners = o at *
  have al (m l) : (marks o).alive W m l ↔ (marks o).alive (ofWeights W.weights) m l := forall₂_congr fun q k => by
    simp only [marks, Option.mem_def, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at k
    obtain ⟨-, x, -, rfl⟩ := k
    refine and_congr .rfl (forall₄_congr fun a b k z => ?_)
    obtain ⟨y, -, u⟩ := List.mem_map.1 (List.of_mem_zip b).1
    rw [← u] at z; split at z; swap; · cases z
    obtain ⟨z, z', rfl⟩ := Option.mem_map.1 z; obtain ⟨_, -, v⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some z')
    rcases List.mem_cons.1 v with rfl | v; · rfl
    split_ifs at v; exacts [List.mem_singleton.1 v ▸ .rfl, nomatch v]
  have key {K : Masks} {g also ts R} (k : K.cuts (marks o) g also ts R) (s h) : (Rules.all [K.rules R, {zero := ts.flatMap K.zeros}]).Hold W' ∧ Rules.Hold {zero := (hashed R).flatMap K.zeros} W' :=
    have z {ts} k := Masks.hold_clip (ts := ts) (W' := W') k s (fun m l a => same m l fun _ => (al m l).1 a) (fun m l a => zero m l (by_contra fun n => a (by simp [Marks.alive, marks, show ¬(_ ∧ _) from n])) (mt (al m l).2 a)) h
    ⟨z k, (z (cuts_hashed k)).of_all (.tail _ (.head _))⟩
  have og j x : W (gate j x) [0] = family.on j W.weights x := (on_is (w := W.weights) (i := j) x).symm
  have cast {R R' : Rules} (e : R = R') (h : R'.Hold W) : R.Hold W := e ▸ h
  have top {R} (z : family.on i W.weights (family.lead i) = 1 → Rules.Hold (Rules.to _ R) W) {ts} k := key (K := under (whole i) (awake i)) (g := gate i (family.lead i)) (also := []) (ts := ts) k rfl
    ((T.lead i hi).imp ((og _ _).trans ·) fun u => ⟨⟨(og _ _).trans u.1, nofun⟩, _, whole_lives T hi u.1 _, z u.1⟩)
  have a := top (fun u => cast n.1.2 fun e he => (h u e he).1) c.1
  obtain _ | i := i; · exact ⟨.all (List.forall_mem_singleton.2 a.1), .all (List.forall_mem_cons.2 ⟨fun _ _ => ⟨nofun, nofun, nofun⟩, List.forall_mem_singleton.2 a.2⟩)⟩
  have h0 := i.succ_ne_zero; have k := kind T hi h0; have ib := in_block c₀ T f hi h0; replace c := c.2 h0
  have up {x} (u : family.on (i + 1) W.weights x = 1) (b : family.on (i + 1) W.weights "block" = 1) : W (gate (i + 1) x) [0] = 1 ∧ ∀ k ∈ [gate (i + 1) "block"], W k [0] ≠ 0 :=
    ⟨(og _ _).trans u, List.forall_mem_singleton.2 (((og _ _).trans b).trans_ne one_ne_zero)⟩
  have x {R} (z : (∀ e, Ok e → _) → Rules.Hold (Rules.to _ R) W) {ts} c := key (K := under (part (i + 1)) (switch (i + 1) "experts")) (ts := ts) c rfl (k.2.2.1.imp ((og _ _).trans ·) fun u => have b := by omega
    ⟨up u b, _, part_lives T hi h0 u _, z fun e he => ((h b e he).2 h0).2.1 ((on_is "experts").symm.trans u)⟩)
  have p := key c.2.1 rfl (k.2.1.imp ((og _ _).trans ·) fun u => have b := by omega
    ⟨up u b, _, wide_lives T _, cast (congrArg Tab.own n.2.1) fun e he => ((h b e he).2 h0).1.2⟩)
  have r := x (fun z => cast n.2.2.1.2 fun e he => (z e he).1) c.2.2.1; have q := (x (fun z => cast (natural_promised _ i).2 fun e he => (z e he).2) c.2.2.2.1).1
  have g y m := key (c.2.2.2.2 y m) rfl ((ib y m).imp ((og _ _).trans ·) fun u => ⟨up u.1 u.2.1, _, whole_lives T hi u.2.1 _, cast (n.2.2.2 h0 y m) fun e he => ((h u.2.1 e he).2 h0).2.2 y m ((og _ _).trans u.1)⟩)
  refine ⟨.all (List.forall_mem_map.2 (List.forall_mem_cons.2 ⟨a.1, List.forall_mem_cons.2 ⟨p.1, List.forall_mem_cons.2 ⟨r.1, List.forall_mem_map.2 fun y m => (g y m).1⟩⟩⟩)), .all (List.forall_mem_cons.2 ⟨.all (List.forall_mem_cons.2
    ⟨(top (fun u => cast (natural_promised _ i).1 fun e he => ((h u e he).2 h0).1.1) c.1).1.of_all (.head _), List.forall_mem_cons.2 ⟨q.of_all (.head _), List.forall_mem_singleton.2 fun e he => ⟨List.forall_mem_flatMap.2 fun y m => List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun t k => ?_⟩, nofun, nofun⟩⟩⟩),
    List.forall_mem_map.2 (List.forall_mem_cons.2 ⟨a.2, List.forall_mem_cons.2 ⟨p.2, List.forall_mem_cons.2 ⟨r.2, List.forall_mem_map.2 fun y m => (g y m).2⟩⟩⟩)⟩)⟩
  · rcases ib y m with u | ⟨-, u, -⟩ <;> simp only [inBlock, Ex.val_sub, Ex.val_mul, val_switch, hw, u] <;> simp
  have z := ((g y m).2 e he).zero _ (List.mem_flatMap.2 ⟨t, k, .head _⟩)
  rcases ib y m with u | ⟨-, u, -⟩ <;> simp only [under, Ex.val_sub, Ex.val_mul, val_switch, hw, u, mul_zero, sub_zero, mul_one, sub_self, dvd_zero] at z ⊢
  exact z.sub (z.mul_right _)
end KL.Broad
