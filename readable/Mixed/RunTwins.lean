-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the planned stages with houses. -/
import Floats.BatchTwins
import Mixed.StageTwins
import Mixed.Links
import Mixed.Quiet
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Ho
def sendWithin := delta% @Bfloat.sendWithin
twin sendWithin
end Readable.Direct.Ho
namespace Readable.Direct.Dy.Ho
open Readable.Bfloat Bfloat List Direct.Ho
variable [Setting] {ω : World}
instance (priority := 2000) : Sem Lodging Lodging.V := .of _
instance (priority := 2000) : Sem Floats (Floats.V × Lodging.V) := .of _
instance : Sem Tenancy Tenancy := .of _
inherit_typeD House Veiled
abbrev YV := StateT (Sites.V × Relation.V) Ho.LV
def declaring {β} (m : XV β) : YV β := fun p => LiftSem.lift P L ((m.run p.1).run p.2) >>= fun y => pure (y.1.1, y.1.2, y.2)
instance : LiftSem X Y := ⟨declaring, fun h _ le _ _ d => den_bind (den_monadLift (den_run (den_run (Sem.mono le h) d.1) d.2))
  fun _ _ _ _ e => den_pure ⟨e.1.1, e.1.2, e.2⟩⟩
instance : LiftSem H L := ⟨lodging, fun {α _ _ _ _ _} => @Direct.LiftSem.den _ H L _ _ _ _ _ _ _ _ _ _ _ _ (Sem.out α) _ _ _⟩
@[denD] theorem den_orHoused {α β} [Sem α β] {x : S α} {y z v} : den ω x y → den ω z v → den ω (orHoused x z) (either y v) :=
  @Direct.Ho.den_orHoused _ _ _ _ (Sem.out α) _ _ _ _
inheritD Lodging.sides
@[denD] theorem den_lets {a : Lodging} {b t u} (h : den ω a b) (g : den ω t u) : den ω { a with tenancies := t } { b with tenancies := u } :=
  ⟨h.1, den_eq g ▸ Direct.den_refl .., h.2.2⟩
twinD Plan.tenancies
@[denD] theorem den_riders : den ω Readable.advisedRiders Ho.advisedRiders.V := Direct.Ho.den_riders
def takeCopies := delta% @Bfloat.takeCopies
twinD takeCopies
@[denD] theorem den_takeCopies [Bfloat] : den ω Bfloat.takeCopies takeCopies.V := takeCopies.den
def run := delta% @Plan.run
twinD run
@[denD] theorem den_run' [Bfloat] : den ω Plan.run run.V := run.den
def sending [Bfloat] (Q : Readable.Seating.V) (own : String → Own) (first : First) (x : Due.V) (outputs : List Model.Output.V) :=
  Ho.sendWithin.V Q own first x (outputs.map (·.toP))
end Readable.Direct.Dy.Ho
