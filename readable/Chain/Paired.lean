-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of long requests, and the sums of their pairs. -/
import Chain.Region
import Dyadic.Planned
import Chain.Implied
import Dyadic.Twins.Order
import Protocol.Chain.Schedule
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat Readable.Chain Chain Readable.Model
twin_structureD Readable.Chain.Step
twinD Readable.Chain.Step.bare Region.reads Readable.Chain.Step.fits foldValues
variable [Setting] [M : Readable.Far]
abbrev plansOf (steps : List Step.V) : List Plan.V := steps.map (·.toPlan)
abbrev pairing (steps : List Step.V) : List (String × Dy.Chain.Region.V × Tensor.V) := steps.filterMap (·.pairs)
def pairsAt (steps : List Step.V) (Θ : Tabs F) : Pairs := pairsIn ((pairing steps).map (·.2.1.toP)) (tabsP Θ)
namespace Chain.Region.V
variable (r : Region.V) (values : Tensor.V) (Θ : Tabs F)
/-- The values of the head's source, in units of 2 ^ -133. -/
def seen (head key d : ℕ) : ℤ :=
  ⌊(Tensor.summed.V (r.picked * values) [source]).rat Θ (Readable.Chain.spot [(tokens, key), (Bfloat.heads, head), (coordinates,
      d)]) * 2 ^ 133⌋
/-- **The implicit sums**, as limbs. -/
def sums : Direct.Values := let P := pairsOf fun _ => r.toP.bits (tabsP Θ); let H := M.frame.heads
  Readable.Chain.imp fun k n => if k < 2 then P.implicit k 0 (n % H) (n / H) 1 else
    P.implicit 0 0 (n / 128 % H) (n / 128 / H) (r.seen values Θ (n / 128 % H) · (n % 128))
structure Paired : Prop where
  (fine : r.toP.Fine) (picked : r.picked.Good) (good : values.Good ∧ values.axes ⊆ tokens ++ source :: coordinates)
  whole : ∀ Θ, Tame Θ → ∀ η, InRange η → Bit (r.picked.val Θ η) ∧ ∃ n : ℤ, |n| ≤ 2 ^ 266 ∧ values.val Θ η * 2 ^ 133 = n
end Chain.Region.V
def Implied (steps : List Step.V) (Θ : Tabs F) : Prop := ∀ q ∈ pairing steps, Θ q.2.1.number = (.lift <| q.2.1.sums q.2.2 Θ ·)
end Readable.Direct.Dy
