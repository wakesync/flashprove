-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twinD of Protocol/Head. -/
import Dyadic.Twins.Safeguard
import Protocol.Head
noncomputable section
namespace Readable.Direct.Dy
open Readable.Model Model
twin_structureD Output
def _root_.Readable.Direct.Dy.Model.under.V [Setting] : Axes → ℕ → StateT Relation.V V Tensor.V
  | [], _ => pure 0
  | x :: rest, n => do
    let lower : Tensor.V := ← StateT.lift (marking.V [x] (· < n / volume rest))
    let less ← rest.foldlM (fun (a : Tensor.V) y => return a * (← StateT.lift (marking.V [y] fun _ => true))) lower
    if rest = [] then return less
    pure (less + (← StateT.lift (marking.V [x] (· = n / volume rest))) * (← V rest (n % volume rest)))
@[denD] theorem den_under [Setting] {ω} : ∀ {A : Axes} {n : ℕ}, den ω (under A n) (under.V A n)
  | [], _ => by rw [under, under.V]; twinD
  | x :: rest, n => by
    have ih := @den_under _ ω rest (n % volume rest); change List Axis at rest
    rw [under, under.V]; generalize under rest _ = y at ih; show den _ _ _; twinD
twinD scoreTable noiseTable picking scores report judge
end Readable.Direct.Dy
