-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the declarations of a batch in bf16. -/
import Dyadic.Twins.Ends
import Dyadic.Twins.Seatings
import Dyadic.ToP
import Direct.Twins.Head
import Protocol.Floats.Schedule
noncomputable section
namespace Readable.Direct.Dy
open Readable.Bfloat Bfloat
section
variable [Setting] {ω : World}
/-- Layouts have no tiles. -/
instance : Sem Kept Kept := ⟨fun _ a b => a = b ∧ a.tiling = none, fun _ => id⟩
@[denD] theorem den_stack {a b : Kept} (h : den ω a b) : den ω a.stack b.stack := congrArg _ h.1
@[denD] theorem den_guardLayout [Outline] : den ω guardLayout guardLayout := ⟨rfl, rfl⟩
@[denD] theorem den_laidOut [Bfloat] {a b} (h : den ω a b) : den ω (layout a) (layout b) := den_eq h ▸ List.forall₂_same.2 fun k m => ⟨rfl, by
  simp only [layout, layOracles, List.mem_map] at m; obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := m; rfl⟩
def Model.Output.V.toP (o : Model.Output.V) : Readable.Model.Output.V := { o with parts := o.parts.map (.map id (.map id (·.toP))) }
theorem den_outputP {a : Model.Output} {b} (h : den ω a b) : Direct.den ω a b.toP := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
  List.forall₂_map_right_iff.2 (h.2.2.2.2.1.imp fun _ _ e => ⟨e.1, e.2.1, den_tensorP e.2.2⟩), trivial⟩
end
twin_structureD Plan
twinD plan declareAll schedule blocks ownExact Plan.completed
end Readable.Direct.Dy
