-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RecastAfter.lean: files that are written anew under bytes which a first step has made. -/
import KL.Recast
import KL.Sealed
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.Recast
open FlashProve FlashProve.Compiler Ride
variable {I : Interface} {M P F X A B : Type} (R : X → Recast I M P F) (one : X)
/-- The programs that the published bytes name. -/
def each (same : ∀ x, (R x).back = (R one).back) : Recast (I.also X) M (P × X) F where
  Known := Σ x, (R x).Known
  start c p := do pure ⟨p.2, ← (R p.2).start c p.1⟩
  shows p k := ((R k.1).shows p.1 k.2, p.2)
  mode k := (R k.1).mode k.2
  back := (R one).back
  back_mode k m := same k.1 ▸ (R k.1).back_mode k.2 m
  file k := (R k.1).file k.2
  part := (R one).part
end VerifiableInference.Recast
