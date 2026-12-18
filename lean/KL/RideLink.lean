-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideLink.lean: the service with roots that also renews its copies; what hiding asks; the simulator. -/
import KL.RideAlso
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ride
open VerifiableInference Counted
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (R : ι → Rider (protocol honest.first).Name Secrets T.Randomness) (l : List ι) (later : LinkStrategies protocol Secrets Tape) (budget : LinkBudget)
abbrev Linked (Mode Report : Type) : Interface := (proofsOnly Mode (List ProofFiles) Report).withLinks (List ProofFiles)
/-- **The service with links and roots**: the roots lie on the first copies. -/
def serviceWithLinks (x : Secrets) : Service ((Linked T.Mode Report).also (List Made)) := ((honest.linkingService later x).within budget).also fun σ => roots honest R l x σ.2.2.1
/-- After a link a rider's mode writes an empty proof. -/
def widerLater : LinkStrategies (T := types T ι) (family honest ι) Secrets (Reel honest R) where
  links | .inl m => later.links m | .inr _ => ⟨(later.links honest.first).model, (later.links honest.first).safeguard⟩
  Fresh := later.Fresh
  draw := later.draw
  provers | .inl m => later.provers m | .inr _ => later.provers honest.first
  strategy | .inl m => later.strategy m | .inr _ => fun _ _ _ t _ => ⟨1, zeros, blankSeat t.2, fun _ _ _ _ => ([0, 0], .done ((), true))⟩
/-- The cut, and no turn is shown beyond the budget. -/
def cuttingWithLinks : Extension (Linked (T.Mode ⊕ ι) Report).ahead ((Linked T.Mode Report).also (List Made)) where
  State := List Redirect × List Served
  mode := Option.map .inl
  start c published := ((cutting honest R l).start c (published.1, published.2.filterMap (·.bind (·.getLeft?)))).bind fun y => .done (y.1, y.2, [])
  query state input := .query ((state.1.lookup input).getD input) fun answer => .done (answer, state)
  batch state shown := .done <| if budget.Allows state.2 shown.1 then (shown.2.1, fun i => shown.2.2[i]?.bind (·.2), state.1, state.2 ++ [if shown.1.isSome then .batch else .link])
    else (none, fun _ => none, state.1, state.2 ++ [.refused])
  asks _ _ := some
  part state turn _ below := .done (if state.2[turn]? = some .batch then below else none, state)
abbrev widerBudget (n : ℕ) : LinkBudget := ⟨budget.links, budget.batches + n⟩
/-- **The simulator.** -/
def simulatorWithLinks : ServiceSimulator ((Linked T.Mode Report).also (List Made)) (Option (List Bool × List ℕ)) (Option (List Report)) :=
  (((((wider honest R).linkingSimulator (widerLater honest R later) fun _ => none).within (widerBudget budget l.length)).ahead (l.map (some ∘ Sum.inr)) (some ([], []))).extend (cuttingWithLinks honest R l budget).remembering :)
variable {honest R} {G has leak admits bounds sizes abort moves asks} (g : Given honest R G has leak admits bounds sizes abort moves asks)
/-- The further premises. -/
structure GivenLinks (links opens : ℕ) where
  hides : honest.HidesLinks later g.hides links opens
  form : honest.FormLinks later links admits sizes
  /-- As FormLinks.saltsBefore, beside the riders' provers. -/
  salts : ∀ x s coins i replace, Held.Resalts replace → FreshIn (lawOf honest.sample) (fun r => ((honest.held honest.first x s coins r).map Held.trim, ((honest.strategy · x r), fun i => (R i).attempts x r),
    (later.strategy · x r), fun number fresh coins => ((honest.afterLink later number fresh).held honest.first x s coins r).map fun held => (held.trim.copy, held.attempts))) 32 fun salt both => (both.1.modify i (replace salt), both.2)
  draw : later.draw.QueryBound 0
  unlike : ∀ m, Unlike honest R (later.after m).model ∧ ∀ part ∈ (later.after m).safeguard, Unlike honest R part
  even : ∀ m x r n fresh, (∀ s a b second, ((later.provers m x r n fresh).1.attempts s a b second).2.EvenLeaves ∧ ((later.provers m x r n fresh).2.attempts s a b second).2.EvenLeaves) ∧
    ∀ t texts s a b second, ((later.strategy m x r fresh t texts).attempts s a b second).2.EvenLeaves
  turn : ∀ x r n fresh, Few ((honest.afterLink later n fresh).release honest.first x r) asks Any ∧ ∀ m t texts names, Few ((honest.afterLink later n fresh).prove m x r t texts names) asks Any
/-- As Ride.error, with the compiler's error with links. -/
def errorWithLinks (bounds : HidingBounds) (sizes : ProverSizes) (abort : ℝ≥0∞) (moves asks n b q : ℕ) : ℝ≥0∞ :=
  hidingErrorWithLinks (widerBounds bounds abort) (widerSizes sizes moves asks) 1 (widerBudget budget n) (b + n) (q + (1 + b) * (n * (2 * asks + 32))) +
    (hidingError (widerBounds bounds abort) (widerSizes sizes moves asks) 1 n 0 + (3 * n * (2 * asks + 4 + n * (4 * asks + 22) + 3 * n + (q + b * asks)) : ℕ) * (1 / 2 ^ 256))
end FlashProve.Compiler.Ride
