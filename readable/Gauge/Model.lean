-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge of a class's function and format. -/
import Gauge.Tensor
import Protocol.Hiding.ClassFormat
import Protocol.Hiding.Far.Ends
set_option linter.unusedSectionVars false
namespace Readable.Gauge
open Readable.Model Model Menu Hybrid
instance : Plain Bounds := {}
instance : Plain KL.Budget.Cost := {}
instance : Plain KL.Budget.Line := {}
instance : Plain KL.Budget.Size := {}
instance : Plain KL.Every.Plan := {}
instance : Plain KL.Every.Widths := {}
instance : Plain KL.Nemotron.Pieces := {}
instance : Plain KL.Reach.Deal := {}
instance : Plain KL.Super.Box := {}
instance : Plain KL.Super.Code := {}
instance : Plain KL.Super.Curve := {}
instance : Plain KL.Super.Cut := {}
instance : Plain KL.Super.Doubling := {}
instance : Plain KL.Super.Lower := {}
instance : Plain KL.Super.Run := {}
instance : Plain KL.Super.Silu := {}
instance : Plain Reach := {}
twin_pageG Protocol.Norm
twin_pageG Protocol.Attention
twin_pageG Protocol.Hiding.Kinds
twin_pageG Protocol.Hiding.Facts
twin_pageG Protocol.Hiding.IntegerFormat
twin_pageG Protocol.Hiding.GeneralFormat
twin_pageG Protocol.Hiding.Gadgets
twin_pageG Protocol.Hiding.Cuts
twin_pageG Protocol.Hiding.HybridFormat
twin_pageG Protocol.Hiding.Far.Format
twin_pageG Protocol.Layer
twin_pageG Protocol.Hiding.Blocks
twin_overG Site.innerNorm
twin_pageG Protocol.Hiding.Integer
twin_pageG Protocol.Hiding.Broad
twin_pageG Protocol.Hiding.Steps
twin_pageG Protocol.Hiding.Scan
twin_pageG Protocol.Hiding.StateSpace
twin_pageG Protocol.Hiding.Hybrid
twin_pageG Protocol.Classifier.Repeated
twin_pageG Protocol.Safeguard
def _root_.Readable.Gauge.Model.under.V [Setting] : Axes → ℕ → StateT Relation.V V Tensor.V
  | [], _ => pure 0
  | x :: rest, n => do
    let lower ← StateT.lift (marking.V [x] (· < n / volume rest)) >>= fun a => pure (a : Tensor.V)
    let less ← rest.foldlM (fun (a : Tensor.V) y => return a * (← StateT.lift (marking.V [y] fun _ => true))) lower
    if rest = [] then return less
    pure (less + (← StateT.lift (marking.V [x] (· = n / volume rest))) * (← V rest (n % volume rest)))
@[denG] theorem den_under [Setting] {ω} : ∀ {A : Axes} {n : ℕ}, den ω (under A n) (under.V A n)
  | [], _ => by rw [under, under.V]; twinG
  | x :: rest, n => by
    have ih := @den_under _ ω rest (n % volume rest); change List Axis at rest
    rw [under, under.V]; generalize under rest _ = y at ih; show den _ _ _; twinG
twin_pageG Protocol.Head
twin_pageG Protocol.Schedule
twin_pageG Protocol.Hiding.Schedule
twin_pageG Protocol.Hiding.ClassFormat
twin_pageG Protocol.Long.Pieces
twin_pageG Protocol.Hiding.Far.Deal
twin_pageG Protocol.Hiding.Far.Integer
twin_pageG Protocol.Hiding.Far.Hybrid
end Readable.Gauge
