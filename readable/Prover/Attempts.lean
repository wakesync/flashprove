-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A batch has two attempts: the second runs if a hope of the first fails (Rig.hopes, Hid.Fair). -/
import Direct.HonestPlanKept
import Direct.HonestPlanHides
import Direct.HonestPlanOk
import Direct.HonestTotal
import KL.KlpRooms
noncomputable section
namespace Readable.Direct
open KL KL.Klv Function Rig
local notation "F" => ZMod prime
/-- A prover, and that the promises give it a right state. -/
structure Prover (R : Rig) where
  (valid : Leaves F → Hid → Prop) (serves : Leaves F → Hid → Leaves F → Prop)
  strategy : Strategy R.P valid serves
  promised : R.Promised (R.vow.add R.mine) valid serves
def scrollOf (promised : List Props) (plan : Plan) (view : View) (pin : Claim) (hopes : List Hope := []) (second : Option Plan := none) : Tries Scroll :=
  let one (p : Plan) (tails) : Scroll := { slots := 2 ^ 45, size := 2 ^ 64, promised, view, pin := (pin, []), drafts := [{ p with cues := p.acts.map .act, tails }] }
  (one plan hopes, second.map (one · []))
abbrev Prover.plan {R} (x : Prover R) := R.plan x.strategy.say
abbrev Prover.try {R} (x : Prover R) (second) := (R.again second).plan x.strategy.say
abbrev Prover.view {R} (x : Prover R) := R.view x.strategy.rule
def Prover.scroll {R} (x : Prover R) (maskCheck : List Var × List KL.Term := ([], [])) (pin : Claim := ⟨[], []⟩) : Tries Scroll :=
  scrollOf (if R.batch then [R.vow.add R.mine] else []) x.plan (x.view maskCheck) pin
    (if R.batch then R.hopes else []) (if R.batch then x.try true else none)
end Readable.Direct
