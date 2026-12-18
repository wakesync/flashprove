-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadTotal.lean: the family wide pays its debts for completeness (after MenuIntsTotal). -/
import KL.BroadLive
import KL.BroadPass
import KL.BroadCut
namespace KL.Broad
open Finset Function Spec KL.Ints
attribute [local instance] Menu.Depth.reach
variable [Menu.Depth] {B : Batch} {w : Tensors} {d : ℕ}
attribute [local irreducible] Menu.Mask.live layer routing further Norm.inner Masks.cuts once onceKeys Rules.reads
theorem solid (c : fits B) (k : tame) (T : family.Tidy w) (f : family.Format w) (D : family.Deep w d) : Solid w d :=
  have up i (hi : i ≤ d) := (D.2 i (hi.trans D.1)).trans (if_pos hi); ⟨⟨roots T 0, opens c k T f (up 0 d.zero_le)⟩, fun i hi => sound c k (hi.trans D.1) T f (up i hi)⟩
/-- **In the class's slots.** -/
theorem filled (c : fits B) (k : tame) (x : cut B) (hB : Menu.suits B) : family.Total B where
  once _ _ f := f.fills (keys := onceKeys) (of_decide_eq_true x).1
  range w u d T f D hu t ht := ⟨fun i _ c _ => code_range .., .inl ((solid c k T f D).length c T f ((D.2 0 (Nat.zero_le _)).trans (if_pos d.zero_le)) hu (by have := hB.sizes; omega))⟩
  head := headed c
  steady := steady c
  small _ _ w u d _ _ _ _ t _ := head_small w u d t
  off w T f off := (roomed (H := fun _ => True) c x (natural hB.2) T f (.none fun _ _ _ i hi u => by have := T.lead i hi; omega) fun _ _ _ _ => id).imp fun _ h => h trivial
  live L w u d T f D hu := by
    have : Sized.Halved B := hB.folds
    refine (roomed (H := fun W => _ ∧ _ ∧ _ ∧ _) c x (natural hB.2) T f ((lived hB.tiled c T f D (solid c k T f D) (hB.admits L) hu).imp fun W h a b i hi up => h a.1 b a.2.1 a.2.2.1 a.2.2.2 i (by have := D.2 i hi; split_ifs at this <;> omega)) ?_).imp
      fun W h a b c d e => h ⟨a, c, d, fun i hi => by simpa only [min_eq_left hi] using e i (hi.trans D.1)⟩ b
    intro W W' same small ⟨a, b, c, d⟩
    have w : W.weights = W'.weights := funext₂ fun _ _ => same ⟨.weight, _, _⟩ (nomatch ·.1)
    have s (i key) (k : key ∉ layerKeys := by decide) := same ⟨.cell, i, key⟩ (k ·.2)
    have p (i x e) : Cell.bits ⟨⟨.cell, i, "stream"⟩, x⟩ W e = Cell.bits ⟨⟨.cell, i, "stream"⟩, x⟩ W' e := funext fun _ => congrFun (s i "stream") _
    refine ⟨⟨small a.small, fun q m => same _ (fun k => ?_) ▸ a.data q m⟩, s 0 "embedded" ▸ b, ?_, ?_⟩
    · have : (Menu.tileData B ++ data B ++ B.layout L).all (·.1.kind = .data) = true := data_kinds
      exact nomatch (of_decide_eq_true (List.all_eq_true.1 this q m)).symm.trans k.1
    · simpa only [Menu.Family.Streamed, Menu.stream, Menu.x, Menu.features, Ex.val_leaf, p, s _ "stream/x", s _ "stream/features", w] using c
    · simpa only [Menu.stream, p] using d
end KL.Broad
