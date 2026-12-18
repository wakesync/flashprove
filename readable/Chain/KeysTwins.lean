-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 1 of the run: the twins. -/
import Prover.ChainPrime
noncomputable section
namespace Readable.Chain
open Direct Finset Model
@[den] theorem den_folds [Setting] {ω a b a' b'} : den ω a a' → den ω b b' → den ω (Folds.mk a b) ⟨a', b'⟩ := fun h _ => h
@[den] theorem den_allFolds [Setting] {ω} {a : Folds} {b} : den ω a b → den ω a.all b.all := id
variable [M : Far]
/-- The folds read only R. -/
structure Folded [Setting] (y : Folds.V) (P : Tabs Direct.F → Pairs) (R : List ℕ) : Prop where
  (framed : Framed) (cards : cardCount = M.cards) (length : y.all.length = layers) (lows : y.lows = (P · |>.lows))
  (pairs : ∀ θ θ', (∀ j ∈ R, θ j = θ' j) → P θ = P θ')
  (keys : ∀ z ∈ y.all, z.1.Good ∧ Dy.Tensor.reads.V z.1 ⊆ R ∧ z.1.axes ⊆ tokens ++ Bfloat.heads)
end Chain
namespace Direct.Mod
open Readable.Chain Finset Model
variable [Setting] {ω : World}
local notation "c" => Setting.parameters.cards
@[denM] theorem den_allFolds {a : Folds} {b} : den ω a b → den ω a.all b.all := id
@[denM] theorem den_lows {a : Folds} {b} : den ω a b → den ω a.lows b.lows := fun _ => trivial
@[denM] theorem den_leafDigits {x : Leaf} {y width count signed} (h : den ω x y) :
    den ω (digitsOf x width count signed) (pure (.of (digitsBy y.shape (y.raw · |>.valMinAbs) width count signed))) :=
  outward (m := monadLift _) (m' := monadLift _) LeafV.of (Direct.den_leafDigits h.1) (by beside [digitsOf]) fun _ _ _ => den_of
variable [M : Far] (y : Folds.V) (θ : Tabs F)
twinM Chain.byKeys Chain.claimOnKeys
/-- A layer's term on W. -/
def onKeys (z : Dy.Tensor.V × Fold.V) (layer : ℕ) (s : Reduced.V) : Rider := fun θ => ∑ card ∈ range c, ∑ seat ∈ range seats,
  ∑ key ∈ range (volume tokens), Reduced.coef.V s 1 * Reduced.eq.V s 0 card * Reduced.eq.V s 1 seat * Reduced.eq.V s 2 layer *
    eqAtV s.points[3]! key * keyed θ z card seat key
end Readable.Direct.Mod
