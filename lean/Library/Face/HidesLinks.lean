-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/HidesLinks.lean: what links add to Honest.Hides and Honest.Form, the compiled files with links as a service, its simulator, and the error.
Limits: those of Face/CompilerHides, but for the one release. Links spend the spare places of the anchors; one bound serves both anchors, and a further proof on an anchor beside them is not covered.
The simulator is told number and time of each link, and knows the budget and the bound on turns.
-/
import Face.CompilerHides
import Face.CompilerLinkService
import Face.SimulatorLinks

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)
  (later : LinkStrategies protocol Secrets Tape)

/-! ## 1. The interactive protocol -/

/-- The honest side after the link with this number and randomness. -/
def Honest.afterLink (number : ℕ) (fresh : later.Fresh) : Honest later.after Secrets Tape Report :=
  { honest with toStrategies := honest.toStrategies.afterLink later number fresh }

/-- The same, with the randomness of the link drawn after that of the commitments. -/
def Honest.atLink (number : ℕ) :
    Honest (T := { T with Randomness := T.Randomness × later.Fresh }) later.after Secrets Tape Report :=
  { honest with toStrategies := honest.toStrategies.atLink later number, sample := do pure (← honest.sample, ← later.draw) }

/-- All that is fixed before the randomness of a link is drawn. The link is on the roots and points of the setup, whose proofs were kept. -/
structure Honest.BeforeLink (secrets : Secrets) (string : List Bytes) (setup coins : ℕ → SetupCoins) (randomness : T.Randomness) : Prop where
  starts : honest.Starts secrets string
  drawn : randomness ∈ (lawOf honest.sample).support
  kept : honest.KeptOffline honest.first secrets string setup randomness
  same : ∀ i, (coins i).root = (setup i).root ∧ (coins i).point = (setup i).point

/-- **Honest-verifier zero knowledge with links** numbered 1 to "links". After each link the honest side hides as before it. Whatever the commitments hold, the view of a
link with its fresh copies at any places within the budget has at most the probabilities of a law that is given what the one-time proofs of the setup showed and the anchors at
up to "opens" places, which the coins fix. For the files of a link the last two clauses say more than those on commitments in "after". -/
structure Honest.HidesLinks {leak admits bounds} (hides : honest.Hides leak admits bounds) (links opens : ℕ) where
  after : ∀ number ∈ Set.Icc 1 links, (honest.atLink later number).Hides leak admits { bounds with spare := 0 }
  abort : ∀ number inside, (after number inside).abort ≤ hides.abort
  places : ℕ → List Bytes → (ℕ → SetupCoins) → ℕ → Finset ℕ
  few : ∀ number string coins i, (places number string coins i).card ≤ opens
  law : ℕ → List Bytes → (ℕ → SetupCoins) → List (Offline (protocol honest.first).Name) → PMF (List (Offline (protocol honest.first).Name))
  link : ∀ number ∈ Set.Icc 1 links, ∀ secrets string setup coins randomness (shown : ℕ → ℕ → Finset ℕ), honest.BeforeLink secrets string setup coins randomness →
    (∀ i copy, (shown i copy).card ≤ if copy = 0 then 0 else bounds.opens * bounds.serves) →
    let cut (places : ℕ → ℕ → Finset ℕ) (files : List (Offline _)) := files.zipIdx.map fun (one, i) => one.at (places i)
    let known := cut (fun i copy => if copy = 0 then places number string coins i else ∅) (honest.offline honest.first secrets string setup randomness)
    Dominated (lawOf later.draw) (fun fresh => (honest.afterLink later number fresh).KeptOffline honest.first secrets string coins randomness)
      (fun fresh => cut shown ((honest.afterLink later number fresh).offline honest.first secrets string coins randomness))
      ((law number string coins known).map (cut shown))
  /-- Even for a party that knows the commitments' randomness, and the fresh copies in full. -/
  leaves : ∀ number ∈ Set.Icc 1 links, ∀ secrets string setup coins randomness, honest.BeforeLink secrets string setup coins randomness →
    let play (fresh : later.Fresh) (i : ℕ) :=
      (((honest.afterLink later number fresh).held honest.first secrets string coins randomness)[i]?).map (Held.play · (coins i).tosses)
    Unguessable (lawOf later.draw) (fun fresh => (honest.afterLink later number fresh).KeptOffline honest.first secrets string coins randomness)
      (fun fresh => (honest.afterLink later number fresh).offline honest.first secrets string coins randomness)
      (fun fresh ((i, position) : ℕ × ℕ × ℕ × ℕ) => (play fresh i).bind (Play.part · position))
      (fun fresh (i, position) => ∃ one ∈ play fresh i, Play.Opens one position) bounds.guess

/-- Honest.Form after each link. The salts of the setup are independent of the copies and provers of links and of later batches; those of a link's copies and oracles are
fresh whatever the commitments' randomness is. -/
structure Honest.FormLinks (links : ℕ) (admits : T.Mode → List ClientRequest → Prop) (sizes : ProverSizes) : Prop where
  after : ∀ number ∈ Set.Icc 1 links, (honest.atLink later number).Form admits sizes
  saltsBefore : ∀ secrets string coins i replace, Held.Resalts replace →
    FreshIn (lawOf honest.sample) (fun randomness => ((honest.held honest.first secrets string coins randomness).map Held.trim,
      (honest.strategy · secrets randomness), (later.strategy · secrets randomness), fun number fresh coins =>
        ((honest.afterLink later number fresh).held honest.first secrets string coins randomness).map fun held => (held.trim.copy, held.attempts)))
      32 fun salt both => (both.1.modify i (replace salt), both.2)
  saltsOfLink : ∀ number ∈ Set.Icc 1 links, ∀ secrets string coins randomness i replace, Held.Resalts replace →
    (∀ salt held, (replace salt held).anchor = held.anchor ∧ (replace salt held).sealed = held.sealed) →
    FreshIn (lawOf later.draw) (fun fresh => (((honest.afterLink later number fresh).held honest.first secrets string coins randomness).map Held.trim,
      (later.strategy · secrets randomness fresh))) 32 fun salt both => (both.1.modify i (replace salt), both.2)

/-! ## 2. The compiled files -/

/-- **The compiled files alone, with links.** -/
def Honest.linkingService (secrets : Secrets) : LinkingService (proofsOnly T.Mode (List ProofFiles) Report) (List ProofFiles) :=
  (honest.service secrets).linking
    (fun (randomness, bitChecks) number => do
      let fresh ← later.draw
      let (_, files) ← ((honest.afterLink later number fresh).release honest.first secrets randomness).asExperimentStep
      pure (files, (number, fresh), randomness, bitChecks))
    fun (number, fresh) => ((honest.afterLink later number fresh).service secrets).batch

/-- Honest.drafter with links. It keeps the anchors of the blank secrets and runs the honest provers of links on them. -/
def Honest.linkingDrafter : LinkingDrafter T.Mode (List ProofFiles) (Σ mode, (protocol mode).Outcome) Verdict Report honest.verdictOf :=
  honest.drafter.linking
    (fun randomness number => RandomizedOracleAlgorithm.withValues unasked do
      let fresh ← later.draw
      let (_, files) ← ((honest.afterLink later number fresh).release honest.first honest.blank randomness).asExperimentStep
      pure (files, number, fresh))
    fun (number, fresh) => (honest.afterLink later number fresh).drafter.draft

/-- **The compiler's simulator with links**: as Honest.simulator, over this core. -/
def Honest.linkingSimulator (table : Table) :
    LinkingSimulator (proofsOnly T.Mode (List ProofFiles) Report) (List ProofFiles) (List Bool × List ℕ) (List Report) :=
  let core slots := (honest.linkingDrafter later).simulator table slots
  { core (protocol honest.first).slots with
    batch := fun state mode requests (passes, seats) => (core (protocol mode).slots).batch state mode requests
      (passes, seats.filterMap fun slot => if inside : slot < (protocol mode).slots then some ⟨slot, inside⟩ else none) }

/-- hidingError after b turns, links and refused ones too. The setup and each link count as a release; an overload after a link is paid twice. -/
def hidingErrorWithLinks (bounds : HidingBounds) (sizes : ProverSizes) (copies : ℕ) (budget : LinkBudget) (b q : ℕ) : ℝ≥0∞ :=
  let releases : ℝ≥0∞ := budget.links + 1
  let all : ℝ≥0∞ := q + releases * (2 * sizes.start + sizes.states + copies + 8) + b * (sizes.batch + 8 * sizes.slots + 4)
  let each : ℝ≥0∞ := 3 * (sizes.oracles + 1) * (sizes.start + sizes.batch + 8 * sizes.slots)
  2 * ((b + releases) * bounds.abort + (2 * budget.links + 1) * overload copies bounds.serves (min b budget.batches) +
    all * ((b + 5 + 8 * budget.links) * (sizes.states + sizes.oracles + 3 * sizes.slots + 2) + (4 + 10 * budget.links) * (copies + 2)) / 2 ^ 256 +
    (b + 4 * releases) * each * (all + each) * (bounds.guess + 1 / 2 ^ 512) + (b + 2 * releases) * sizes.states / 2 ^ 369)

end FlashProve.Compiler
