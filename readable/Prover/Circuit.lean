-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover's steps in the delegation. -/
import Direct.Books
import Direct.CircuitMath
import Direct.Fixed
import Prover.Offer
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] (x : Circuit)
def wiring : ℕ → ℕ := x.addressIn (Setting.files x.file)
def inputOf (inputs : List Values) (r : ℕ) : F := (inputs.map (· [r])).sum
def wiresOf (inputs : List Values) (outputs : Values) (h : Hid) : Values :=
  Offer.pick h.leaves id (x.Right (wiring x) (inputOf inputs) Setting.parameters.direct outputs)
/-- From the wires and the sheets: both sides of the gates, and each sheet beside its outputs. -/
def gateOperands (sizes : List ℕ) (v : List Values) : List (List Values) :=
  [0, 1].map (fun s is => x.read (wiring x) (x.byAddress v[0]!) is[0]! s is[1]!) ::
    (starts sizes).mapIdx fun n first => [fun is => v[0]! [is[0]!, first + is[1]!], v[n + 1]!]
def scattered (onSide : Values) (r : Reduced.V) (is : List ℕ) : F := ∑ q ∈ range x.cards ×ˢ range 2 ×ˢ range x.gates,
  if wiring x (2 * x.gates * q.1 + (x.gates * q.2.1 + q.2.2)) = x.cells * is[0]! + is[1]! then
    onSide [q.2.1] * Reduced.eq.V r 0 q.1 * Reduced.eq.V r 1 q.2.2 else 0
at_hint "wires" b : Circuit × List Leaf × Leaf × Secret => (·.fill b.2.2.2 (wiresOf b.1 (b.2.1.map (·.entry)) b.2.2.1))
at_hint "gates" b : Circuit × List ℕ × Secret × List Secret => Mind.onSecrets (b.2.2.1 :: b.2.2.2) (gateOperands b.1 b.2.1)
at_hint "scattered" b : Circuit × Leaf × Reduced × Secret =>
  Mind.onSecrets [b.2.2.2] fun v => [[scattered b.1 b.2.1 b.2.2.1, v[0]!]]
at_hint "factors" b : ℕ × ℕ × ℕ × List ℕ × List Coin × ℕ => Mind.onSecrets []
    fun _ => (inHalves (digitFactors b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1) b.2.2.2.2.2).map fun p => [p.1, p.2]
end Readable.Direct
