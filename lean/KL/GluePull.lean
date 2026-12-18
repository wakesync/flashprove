-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GluePull.lean: an honest side read through a map of secrets has the same services and simulators. -/
import KL.StarTroupe
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.auxLemma false
noncomputable section
namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {A B X Y Report ι : Type} {Tape : T.Mode → Type} {P : T.Mode → Protocol T.Weights A B}
abbrev Honest.pull (h : Honest P X Tape Report) (f : Y → X) (V : Y → Prop) (b : Y) : Honest P Y Tape Report :=
  { h with committers m y := h.committers m (f y), strategy m y := h.strategy m (f y), slot := h.slot, relation y := h.relation (f y), reports y := h.reports (f y), Valid := V, blank := b }
abbrev LinkStrategies.pull (h : LinkStrategies P X Tape) (f : Y → X) : LinkStrategies P Y Tape := { h with provers m y := h.provers m (f y), strategy m y := h.strategy m (f y) }
namespace Ride
abbrev Rider.pull {N Z} (R : Rider N X Z) (f : Y → X) : Rider N Y Z :=
  { R with secret y := R.secret (f y), randomness y := R.randomness (f y), copy y := R.copy (f y), behind y := R.behind (f y), masks y := R.masks (f y), attempts y := R.attempts (f y) }
variable (h : Honest P X Tape Report) (R : ι → Rider (P h.first).Name X T.Randomness) (l : List ι) (f : Y → X) (V : Y → Prop) (b : Y)
theorem wider_pull : wider (h.pull f V b) (fun i => (R i).pull f) = (wider h R).pull f V b := by
  unfold wider; dsimp only [Honest.pull]; congr 2 <;> (try funext m; cases m <;> rfl)
theorem linking_pull (e : h.blank = f b) (later : LinkStrategies P X Tape) (t) : (h.pull f V b).linkingSimulator (later.pull f) t = h.linkingSimulator later t := by cases h; cases e; rfl
theorem later_pull (later : LinkStrategies P X Tape) : widerLater (h.pull f V b) (fun i => (R i).pull f) (later.pull f) = (widerLater h R later).pull f := by
  unfold widerLater; dsimp only [LinkStrategies.pull]; congr 1 <;> (funext m; cases m <;> rfl)
theorem simulatorWithLinks_pull (later : LinkStrategies P X Tape) (budget) (e : h.blank = f b) : simulatorWithLinks (h.pull f V b) (fun i => (R i).pull f) l (later.pull f) budget = simulatorWithLinks h R l later budget := by
  have d : cuttingWithLinks (h.pull f V b) (fun i => (R i).pull f) l budget = cuttingWithLinks h R l budget := rfl
  have k := linking_pull (wider h R) f V b e (widerLater h R later) fun _ => none
  unfold simulatorWithLinks; rw [wider_pull, later_pull, d, ← k]
end Ride
namespace Star
abbrev Node.pull (N : Node Report) (f : Y → N.Secrets) (V : Y → Prop) (b : Y) (admits : N.T.Mode → List ClientRequest → Prop) : Node Report := { N with Secrets := Y, honest := N.honest.pull f V b, later := N.later.pull f, told y := N.told (f y), admits }
theorem Node.pull_program (N : Node Report) (f : Y → N.Secrets) (V b admits) : (N.pull f V b admits).program = (N.blanked (f b)).program := by
  delta Node.program; delta Node.turn Node.bitCheck; delta Node.turn.match_1 Node.bitCheck.match_1 Node.bitCheck.match_3; rfl
end Star
end FlashProve.Compiler
namespace KL.Ridden
variable {p : ℕ} [Big p] {X Y Both : Type} (D : Ridden p X Both) (f : Y → X)
abbrev pull : Ridden p Y Both := { D with once y := D.once (f y), root y := D.root (f y), W y := D.W (f y), mix y := D.mix (f y) }
variable {D}
theorem Fits.pull {Shared V certs tails ε moves asks} (k : D.Fits Shared V certs tails ε moves asks) : (D.pull f).Fits (fun y => Shared (f y)) V certs tails ε moves asks :=
  ⟨k.passes, fun _ => k.meets _, ⟨k.side.1, k.side.2.1, k.side.2.2.1, fun _ => k.side.2.2.2.1 _, k.side.2.2.2.2⟩, fun _ => k.drops _, k.sizes, fun _ => k.shares _⟩
end KL.Ridden
