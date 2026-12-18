-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the carry. A fold means the same in all logics. -/
import Prover.ChainCarry
noncomputable section
namespace Readable.Direct.Mod
open Chain
section
variable [Setting] {ω : World} {x : Fold} {y : Fold.V}
@[denM] theorem den_fold {a b c d e a' b' c' d' e'} : den ω a a' → den ω b b' → den ω c c' → den ω d d' → den ω e e' →
    den ω (Fold.mk a b c d e) ⟨a'.held, b'.held, c'.held, d'.held, e'⟩ := fun a b c d e => ⟨a.1, b.1, c.1, d.1, e, trivial⟩
@[denM] theorem den_foldA : den ω x y → den ω x.a (.of y.a) := (den_of ·.1)
@[denM] theorem den_foldOnM : den ω x y → den ω x.onM (.of y.onM) := (den_of ·.2.1)
@[denM] theorem den_foldC0 : den ω x y → den ω x.c0 (.of y.c0) := (den_of ·.2.2.1)
@[denM] theorem den_foldLow : den ω x y → den ω x.low y.low := (·.2.2.2.2.1)
@[denM] theorem den_foldWords (h : den ω x y) : den ω x.words y.words := .cons (den_foldLow h) (.cons (congrArg (·.later) (den_foldLow h)) .nil)
@[denM] theorem den_limbsOf [Far] {a b a' b'} (h : den ω a a') (g : den ω b b') :
    den ω (Chain.limbsOf a b) ((Dy.Chain.limbsOf.V a' b').map (·.toM)) :=
  List.forall₂_map_right_iff.2 ((Dy.Chain.limbsOf.den _ le_rfl _ _ h _ le_rfl _ _ g).imp fun _ _ => Dy.den_termM)
end
twinM Fold.numbers carry carryRun
/-- The terms on numbers. -/
def onWords [Setting] (l : List (LeafV × Number)) (words : Number → Values) : F := (l.map fun y =>
  ∑ card ∈ Finset.range cardCount, ∑ k ∈ Finset.range 8, (y.1.held.res (8 * card + k) : F) * words y.2 [card, k]).sum
theorem makes_foldNumbers [Setting] [Far] {x : Fold.V} {w} : Makes (Chain.Fold.numbers.V x w) fun l => l.map (·.2) = x.words ∧
    (∀ y ∈ l, y.1.Residue) ∧ ∀ words, onWords l words = w * x.number words :=
  Makes.bind (f := fun a => onNumber.V _ >>= fun b => pure [(a, x.low), (b, x.low.later)]) makes_onNumber fun _ a => makes_onNumber.bind fun _ b =>
    .pure ⟨rfl, by simp [a.1, b.1], fun _ => by simp [onWords, a.2, b.2, Fold.V.number, Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_assoc]⟩
theorem worth_numbers [Setting] {x : LateClaim.V} {l next left unseen z words} :
    LateClaim.V.worth { x with next, numbers := x.numbers ++ l, left, unseen } z words = x.worth z words + onWords l words := by
  simp only [LateClaim.V.worth, LateSum.V.terms, LateSum.V.onCells, LateClaim.V.out, LateSum.V.out, LateSum.claims.V, List.map_append, List.sum_append,
    onWords, List.map_map, Function.comp_def, Prod.map, id]; ring
end Mod
variable [S : Setting] {ω : World}
open Chain
@[den] theorem den_foldWords {x : Fold} {y} (h : den ω x y) : den ω x.words y.words :=
  .cons (Fold.low.den h) (.cons (congrArg (·.later) (Fold.low.den h)) .nil)
twin Chain.foldOf
def _root_.Readable.Chain.carrying.V [Far] (region : Option ℕ) (held : List ℕ) : Lead.V :=
  ⟨@fun q n => letI := lateAt q n; Mod.Chain.carryRun.V region, 0, [], held⟩
@[den] theorem den_carrying [Far] {a b a' b'} (h : den ω a a') (g : den ω b b') : den ω (carrying a b) (carrying.V a' b') := by
  cases den_eq h; cases den_eq g
  exact ⟨fun q n => letI := lateAt q n; Mod.Chain.carryRun.den _ le_rfl _ _ (Mod.den_refl ..), rfl⟩
namespace Dy
instance : Sem Fold Fold.V := .of _
@[denD] theorem den_foldC {x : Fold} {y} : den ω x y → den ω x.c (.of y.c) := (den_of ·.2.2.2.1)
twinD Fold.residues
end Readable.Direct.Dy
