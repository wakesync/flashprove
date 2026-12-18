-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch in bf16, from empty states. -/
import Floats.BatchTwins
import Dyadic.Twins.Seatings
import Direct.Twins.Short
noncomputable section
namespace Readable.Direct.Dy
open Bfloat Readable.Bfloat
variable [Setting] [M : Bfloat]
def Bfloat.function.V : XV (List Table.V × List Plan.V) := StateT.lift (StateT.lift seatings.V) >>= fun y => schedule.V y.1
    (plainLayer.V y.2)
theorem den_function {ω} : den ω (function (@plainLayer M)) function.V := by unfold function function.V; twinD
end Direct.Dy
open Direct Bfloat
twin Bfloat.seating
variable [M : Bfloat]
def Bfloat.body [Seating] (own : String → Own) : F (List OwnCheck) :=
  (stages own oracles supported (function (@plainLayer M)) .plain (pure ())).run' ({}, {}) |>.run' {}
variable [Setting] (Q : Seating.V)
def Bfloat.body.V (own : String → Own) : FV (List OwnCheck.V) := (Dy.Bfloat.stages.V Q own Dy.Bfloat.function.V).run'
  (⟨#[], [], [], [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩], [], [], [], []⟩, ⟨[], #[], [], [], []⟩) |>.run' ⟨[], [], [], [], [], [], ()⟩
theorem Bfloat.body.den {ω} : den ω (@body _) body.V := fun _ _ _ _ q _ l _ _ e => by
  cases den_eq e
  exact den_run' (Dy.den_run' (Dy.den_stages _ _ (Sem.mono l q) Dy.den_function) (by twinD)) ⟨.nil, .nil, .nil, .nil, .nil, .nil,
      rfl, rfl⟩
end Readable
