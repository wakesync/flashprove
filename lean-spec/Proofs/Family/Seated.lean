-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Scores
import Proofs.Closed.Twin
import Proofs.Extra.DeployTop

/-! Closed descriptions with their twins, on shared commitments and under one reference commitment. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Core.At Proofs.Extra Proofs.Extra.Deploy Proofs.Extra.Equal KL.Klp.Rooms

structure Seated where
  c : Closed
  t : ClosedTwin c.V
  own : KL.Klv.Scrolls
  plans : t.Plans c.files (c.prover, own)
  marks : ℕ → Bool
namespace Seated
variable (a b : Seated)
abbrev X : ParsedProverDescription a.c.V := used a.c.files a.c.prover a.c.V
abbrev T := (a.c.V.contents 0).schedules
abbrev J := a.t.E.joint.schedules
abbrev tie : SameWeightsProverDescription a.c.V (a.X 0) := ⟨a.t.E, a.own, _, a.plans⟩
abbrev side (g) := stack a.T (some (a.X 0)) g
abbrev iop := a.c.V.iopWith (ownLabels a.c.V)
abbrev comparison := a.t.E.iop.under ((ownLabels a.c.V).withReference (ownThree a.t.contents))
abbrev program (g) := oneTimeProgramOf (a.c.V.variant 0) (a.X 0) g false (a.c.V.IsWeights, a.c.V.IsSafeguard)
/-- Under one reference commitment. -/
structure Linkable : Prop where
  written : writtenForm (a.c.V.contents 0) false = writtenForm (b.c.V.contents 0) false
  root : a.J.guard = b.J.guard ∧ drawnKinds a.J.kinds (oneTimeScripts a.J.guard) = drawnKinds b.J.kinds (oneTimeScripts b.J.guard) ∧ a.t.E.pairs = b.t.E.pairs
  apart : ∀ i, let x := a.t.contents.papers.describe; let y := (b.c.V.contents i).schedules.describe; ¬ x <+: y ∧ ¬ y <+: x
  places : batchOpens a.J ≤ 3 * batchOpens a.T ∧ 16 * batchOpens a.J ≤ batchOpens b.J * batchesPerCopy b.J b.tie.joint
/-- On one commitment. -/
structure Sharing (g : Bool) : Prop where
  form : commitmentForm a.T g = commitmentForm b.T g
  room : (a.side g).only ∧ max (b.side g).once (b.side g).link * (a.c.bound.links + 1) + 2 ≤ (a.side g).form.1.1.reach (a.side g).form.1.2.2.1
  near : g → Near (a.c.V.rooms.setup 0) (b.c.V.rooms.setup 0) (a.X 0) (b.X 0)

/-- The plans serve, marked length variants in part. -/
structure Ready : Prop where
  (free : a.c.V.FixNothing) (planned : a.c.V.rooms.Planned a.X (a.marks ·))
  renews : ∀ {m u}, m ≤ a.c.bound.links → u ≤ a.c.bound.batches → AllowsLinks a.T (a.X 0) m u
theorem partly (free : a.c.V.FixNothing) (several : a.c.V.last ≠ 0)
    (shown : ParsedProverDescription.ShownPartly (V := a.c.V) (withCommonTape <| a.c.prover.programs ·) a.marks) : a.Ready := by
  letI := Closed.intake fun _ => a.c
  have e : a.X = Long.wide a.c.prover a.c.V := funext fun _ => if_neg several
  have is := Closed.is (fun _ => a.c) 0; have k := Closed.hasBoundPartly (fun _ => a.c) 0 several shown
  exact ⟨free, e ▸ (Long.gives is k).1, e ▸ Long.renews is k⟩
variable [a.c.Whole]
theorem renews {m u} (few : m ≤ a.c.bound.links) (short : u ≤ a.c.bound.batches) : AllowsLinks a.T (a.X 0) m u :=
  @Front.renews (Closed.intake fun _ => a.c) _ _ _ _ (Closed.is (fun _ => a.c) 0) (Closed.hasBound (fun _ => a.c) 0) _ _ few short
theorem planned : a.c.V.FixNothing ∧ a.c.V.rooms.Planned a.X fun _ => false := by
  letI := Closed.intake fun _ => a.c
  have give := plans_give (Closed.is (fun _ => a.c) 0) (Closed.hasBound (fun _ => a.c) 0)
  obtain ⟨⟨U, ⟨X, part, accepted, _⟩, _⟩, x, y, -, d⟩ := Proved.setupsAreCoServices a.c.V (fun i => ⟨_, Closed.read (fun _ => a.c) 0 i⟩) ((Proved.witnessesExist _ _ give.1).2.2.1 give.2.1) _ give.1 ⟨0, 0⟩ (a.renews bot_le bot_le)
  obtain rfl : part = fun _ => false := funext d
  have move {U W : ParsedVerifierDescription} (a : U = W) {X : ParsedProverDescription U} {Y : ParsedProverDescription W} (b : X ≍ Y) (c : U.rooms.Planned X fun _ => false) :
      W.rooms.Planned Y fun _ => false := by subst a; cases b; exact c
  exact ⟨give.2.1, move x y accepted⟩
theorem ready (none : a.marks = fun _ => false) : a.Ready := ⟨a.planned.1, none ▸ a.planned.2, a.renews⟩
end Seated

end Proofs
