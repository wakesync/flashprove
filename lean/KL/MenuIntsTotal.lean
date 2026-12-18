-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuIntsTotal.lean: the integer family pays its debts. -/
import KL.MenuIntsLive
import KL.SpecClip
set_option linter.unusedSectionVars false
namespace KL.Sized
open Finset Function Spec KL.Ints
open Llama (Dial)
open Menu (layers)
variable [Reach] [Dial] [Menu.Depth] {B : Batch} {w : Tensors}
def gate (i : ℕ) (kind : String) : Nm := ⟨.weight, i, "mask/ints/" ++ kind⟩
/-- Untrusted: the kind that a cell belongs to, and its indices. -/
def owners : Std.HashMap String (ℕ × List Ix) := .ofList ((kinds ⟨8, 1, 32, false⟩ 1).zipIdx.flatMap fun (q, k) =>
  (q.2.2.bits.map (fun b => (b.1.table, b.1.ixs)) ++ q.2.2.zero.filterMap fun | .add a _ => q.1.head a | _ => none).map fun b => (b.1.key, k, b.2))
def marks (o : Std.HashMap String (ℕ × List Ix)) : Marks := fun n => if n.kind = .cell ∧ n.key ∈ layerKeys then o[n.key]?.map fun q =>
  (gate n.layer ([if n.layer = 0 then "family" else "block", "plain"].getD q.1 "experts"), q.2.reverse.map fun | .on [v] => ((under (if q.1 = 2 then part else whole n.layer) 0).find v).map (·.2) | _ => none) else none
variable (B) in
/-- Each kind's cells are cut by its switch and masks. -/
def cut : Bool := let M := marks owners; let _ := rooms; once.reads onceKeys boundData ∧ ∀ i ≤ layers, let a := (under (whole i) (awake i)).cuts M (gate i (family.lead i)) []; let x := (under part (switch i "experts")).cuts M (gate i "experts") [gate i "block"]
  a (tables B i) (layer B i) ∧ (i ≠ 0 → a [] (promisedWhole B i) ∧ (under [Menu.wide] (switch i "plain")).cuts M (gate i "plain") [gate i "block"] [inner.inner B i none] (inner.inner B i none).own ∧
    x [routedInner B i, routedTable B i] (routing B i) ∧ x [⟨choice B i, 51, [], {}⟩] (promisedPart B i))
theorem natural_promised (Z : Shape) (i) : (@promisedWhole B (i + 1) rooms).to ((under (whole (i + 1)) 0).sized (Z.top Z.n)) = promisedWhole B (i + 1) ∧ (@promisedPart B (i + 1) rooms).to ((under part 0).sized (Z.top Z.r)) = promisedPart B (i + 1) := by
  constructor <;> computes
theorem cuts_hashed {K : Masks} {M g also ts R} (c : K.cuts M g also ts R) : K.cuts M g also (hashed R) R := by
  simp only [Masks.cuts, hashed, decide_eq_true_eq, List.map_map, List.all_append, Bool.and_eq_true, comp_def] at c ⊢; tauto
attribute [local irreducible] Menu.Mask.live layer tables routing routedInner routedTable Norm.inner Masks.cuts once onceKeys Rules.reads
/-- From the rules of the live kinds at their sizes to all rules on the rooms. -/
theorem roomed (c : cut B) (n : Natural B) (T : family.Tidy w) {H : World → Prop} (h : Fills (Keyed layerKeys) fun W => H W → W.weights = w → ∀ i ≤ layers, family.on i w (family.lead i) = 1 → ∀ e, Ok e → let _ := shape i w
      (layer B i).At W e ∧ (i ≠ 0 → ((promisedWhole B i).At W e ∧ (inner.inner B i none).own.At W e) ∧ (w i "mask/ints/experts" [0] = 1 → (routing B i).At W e ∧ (promisedPart B i).At W e)))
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
    obtain ⟨z, z', rfl⟩ := Option.mem_map.1 z; obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some z'); rfl
  have key {K : Masks} {g also ts R} (k : K.cuts (marks o) g also ts R) (s h) : (Rules.all [K.rules R, {zero := ts.flatMap K.zeros}]).Hold W' ∧ Rules.Hold {zero := (hashed R).flatMap K.zeros} W' :=
    have z {ts} k := Masks.hold_clip (ts := ts) (W' := W') k s (fun m l a => same m l fun _ => (al m l).1 a) (fun m l a => zero m l (by_contra fun n => a (by simp [Marks.alive, marks, show ¬(_ ∧ _) from n])) (mt (al m l).2 a)) h
    ⟨z k, (z (cuts_hashed k)).of_all (.tail _ (.head _))⟩
  have cast {R R' : Rules} (e : R = R') (h : R'.Hold W) : R.Hold W := e ▸ h
  have top {R} (z : family.on i W.weights (family.lead i) = 1 → Rules.Hold (Rules.to _ R) W) {ts} k := key (K := under (whole i) (awake i)) (g := gate i (family.lead i)) (also := []) (ts := ts) k rfl
    ((T.lead i hi).imp ((on_is _).symm.trans ·) fun u => ⟨⟨(on_is _).symm.trans u.1, nofun⟩, _, whole_lives T hi u.1 _, z u.1⟩)
  have a := top (fun u => cast n.1.2 fun e he => (h u e he).1) c.1
  obtain _ | i := i; · exact ⟨.all (List.forall_mem_singleton.2 a.1), .all (List.forall_mem_cons.2 ⟨fun _ _ => ⟨nofun, nofun, nofun⟩, List.forall_mem_singleton.2 a.2⟩)⟩
  have h0 := i.succ_ne_zero; have k := kind T hi h0; replace c := c.2 h0
  have up {x} (u : family.on (i + 1) W.weights x = 1) (b : family.on (i + 1) W.weights "block" = 1) : W (gate (i + 1) x) [0] = 1 ∧ ∀ k ∈ [gate (i + 1) "block"], W k [0] ≠ 0 :=
    ⟨(on_is _).symm.trans u, List.forall_mem_singleton.2 (((on_is _).symm.trans b).trans_ne one_ne_zero)⟩
  have x {R} (z : (∀ e, Ok e → _) → Rules.Hold (Rules.to _ R) W) {ts} c := key (K := under part (switch (i + 1) "experts")) (ts := ts) c rfl (k.2.2.1.imp ((on_is _).symm.trans ·) fun u => have b := by omega
    ⟨up u b, _, part_lives T hi h0 u _, z fun e he => ((h b e he).2 h0).2 ((on_is "experts").symm.trans u)⟩)
  have p := key c.2.1 rfl (k.2.1.imp ((on_is _).symm.trans ·) fun u => have b := by omega
    ⟨up u b, _, wide_lives T _, cast (congrArg Tab.own n.2.1) fun e he => ((h b e he).2 h0).1.2⟩)
  have r := x (fun z => cast n.2.2.2.2 fun e he => (z e he).1) c.2.2.1; have q := (x (fun z => cast (natural_promised _ i).2 fun e he => (z e he).2) c.2.2.2).1
  refine ⟨.all (List.forall_mem_cons.2 ⟨a.1, List.forall_mem_cons.2 ⟨p.1, List.forall_mem_singleton.2 r.1⟩⟩), .all (List.forall_mem_cons.2 ⟨.all (List.forall_mem_cons.2
    ⟨(top (fun u => cast (natural_promised _ i).1 fun e he => ((h u e he).2 h0).1.1) c.1).1.of_all (.head _), List.forall_mem_singleton.2 fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, (q e he).within⟩⟩),
    List.forall_mem_cons.2 ⟨a.2, List.forall_mem_cons.2 ⟨p.2, List.forall_mem_singleton.2 r.2⟩⟩⟩)⟩
  have bare {K : Masks} {a} (vs : List Var) (h : ∀ v ∈ vs, K.find v = none) : vs.foldr K.masked a = a := by induction vs <;> simp_all [Masks.masked]
  have z := (q e he).zero
  rw [show (Rules.all _).zero = (fun x g => [(under part g).live (x - x * live).free (x - x * live), x - x * g]) (chosenPlanes B (i + 1)) (switch (i + 1) "experts") by computes] at z
  beta_reduce at z; rw [Masks.live, bare _ fun v m => Option.isNone_iff_eq_none.1 ((List.all_eq_true (p := fun v => ((under part (switch (i + 1) "experts")).find v).isNone)).1 (by computes) v (List.mem_dedup.1 m))] at z
  exact ((z _ (.head _)).add ((z _ (.tail _ (.head _))).mul_right (1 - live.val W' e))).trans (dvd_of_eq (by values [under]; ring))
/-- **The integer family pays its debts for completeness.** -/
theorem total [Dial.Sound] [Halved B] (hB : B.tiled) (c : fits B) (k : tame) (x : cut B) (n : Natural B) (tiled : Menu.tileData B = tiles B) (all : ∀ L, B.admits L) : family.Total B where
  once _ _ f := f.fills (keys := onceKeys) (of_decide_eq_true x).1
  range _ _ _ T f d hu _ ht := (ranged c k T f d hu (ht.trans_le (Nat.mul_le_mul_left _ (@Folds.out _ (folded B) B _ rfl).2))).imp_right .inl
  off w T _ off := (roomed (H := fun _ => True) x n T (.none fun _ _ _ i hi u => by have := T.lead i hi; omega) fun _ _ _ _ => id).imp fun _ h => h trivial
  live L w u d T f D hu := by
    refine (roomed (H := fun W => _ ∧ _ ∧ _ ∧ _) x n T ((filled hB c k T f D (all L) hu).imp fun W h a b i hi up => h a.1 b a.2.1 a.2.2.1 a.2.2.2 i (by have := D.2 i hi; split_ifs at this <;> omega)) ?_).imp
      fun W h a b c d e => h ⟨tiled ▸ a, c, d, fun i hi => by simpa only [min_eq_left hi] using e i (hi.trans D.1)⟩ b
    intro W W' same small ⟨a, b, c, d⟩
    have w : W.weights = W'.weights := funext₂ fun _ _ => same ⟨.weight, _, _⟩ (nomatch ·.1)
    have s (i key) (k : key ∉ layerKeys := by decide) := same ⟨.cell, i, key⟩ (k ·.2)
    have p (i x e) : Cell.bits ⟨⟨.cell, i, "stream"⟩, x⟩ W e = Cell.bits ⟨⟨.cell, i, "stream"⟩, x⟩ W' e := funext fun _ => congrFun (s i "stream") _
    refine ⟨⟨small a.small, fun q m => same _ (fun k => ?_) ▸ a.data q m⟩, s 0 "embedded" ▸ b, ?_, ?_⟩
    · have : (Menu.tileData B ++ numbers ++ B.layout L).all (·.1.kind = .data) = true := by unfold Menu.tileData; generalize Menu.Depth.reach = R; obtain ⟨_ | _⟩ := R <;> obtain ⟨_, _, _, _ | _⟩ := B <;> computes
      exact nomatch (of_decide_eq_true (List.all_eq_true.1 this q (tiled ▸ m))).symm.trans k.1
    · simpa only [Menu.Family.Streamed, Menu.stream, Menu.x, Menu.features, Ex.val_leaf, p, s _ "stream/x", s _ "stream/features", w] using c
    · simpa only [Menu.stream, p] using d
end KL.Sized
namespace KL.Sized
open Spec
attribute [local instance] Menu.Depth.reach
/-- **In the class's slots.** -/
theorem total_at [Menu.Depth] [Llama.Dial] [Llama.Dial.Sound] {B : Batch} (hB : Menu.suits B) (c : fits B) (k : tame) (x : cut B) : family.Total B := have := hB.folds; total hB.tiled c k x (natural hB.2) rfl hB.admits
end KL.Sized
