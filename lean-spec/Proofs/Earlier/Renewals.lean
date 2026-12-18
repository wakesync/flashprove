-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Renewals
import Proofs.Earlier.HonestService
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Turns with renewals.** A service with interface $I$ (`Interface`) can proceed in _turns_. A turn asks either for a batch, by giving its mode, or for a _renewal_, by giving no mode. Its proof string is the string of a batch, or what a renewal publishes, or nothing if the turn is refused. Then a client's package is missing too. -/
abbrev Interface.withRenewals (I : Interface) : Interface :=
  { I with
    Mode := Option I.Mode
    BatchString := Option (I.BatchString ⊕ I.Published)
    Package := Option I.Package }

/-! **Kinds of turns.** A turn ends as a served batch, as a renewal, or refused. -/
inductive Turn
  | batch | renewal | refused

/-! **What a proof bound allows.** After given turns, a proof bound _allows_

- a renewal if fewer renewals were made than the proof bound's number;
- a batch if fewer batches were served since the last renewal, or since the start if there was none, than the proof bound's number. -/
def ChosenProofBound.Allows {Mode : Type} (bound : ChosenProofBound)
    (turns : List Turn) : Option Mode → Prop
  | none => turns.count .renewal < bound.links
  | some _ =>
      (turns.rtakeWhile (· ≠ .renewal)).count .batch < bound.batches

/-! **The number of a turn's batch.** If a turn served a batch, the number of that batch is the number of batches served before it. -/
def batchAt (turns : List Turn) (turn : ℕ) : Option ℕ :=
  if turns[turn]? = some .batch then
    some ((turns.take turn).count .batch)
  else none

/-! **A service within a proof bound.** Let $Z$ be a service (`Service`) and let a procedure be given that makes a renewal from a state of $Z$. The _service $Z$ with renewals within a proof bound_ proceeds in turns (`Interface.withRenewals`) and remembers how they ended. If the proof bound allows the next turn (`ChosenProofBound.Allows`), it serves the batch as $Z$ does or makes the renewal, and otherwise it refuses the turn. An ask about a turn is answered by $Z$ for the turn's batch, and by nothing if the turn served none. -/
def Service.withRenewals {I : Interface} (service : Service I)
    (renew : service.State →
      RandomizedAlgorithm (I.Published × service.State))
    (bound : ChosenProofBound) : Service I.withRenewals where
  State := List Turn × service.State
  start := do
    let (commitment, published, state) ← service.start
    pure (commitment, published, [], state)
  batch := fun (turns, state) move requests =>
    if bound.Allows turns move then
      match move with
      | none => do
        let (published, state) ← renew state
        pure (some (.inr published), fun _ => none,
          turns ++ [.renewal], state)
      | some mode => do
        let (proofString, package, state) ← service.batch state mode requests
        pure (some (.inl proofString), fun i => some (package i),
          turns ++ [.batch], state)
    else pure (none, fun _ => none, turns ++ [.refused], state)
  ask := fun (turns, state) turn what =>
    match batchAt turns turn with
    | none => pure (none, turns, state)
    | some batch => do
      let (answer, state) ← service.ask state batch what
      pure (answer, turns, state)

/-! **The honest service that shows its envelopes.** The honest service (`HonestProvers.service`) can _show its envelopes_. It then puts the three envelopes of every slot (`HolographicProtocol.proveBatch`), which take $96$ bytes, in front of the proof string that it shows for a batch. It finds them from the openings, as the check does (`HolographicProtocol.readOpening`). -/
def HonestProvers.serviceWithEnvelopes {P : HolographicProtocol}
    (H : HonestProvers P) (secrets : P.Secrets) : Service P.interface :=
  { H.service secrets with
    batch := fun state p requests => do
      let ((key, proofString), package, (state : H.State)) ←
        (H.service secrets).batch state p requests
      let opened := state.openings.getLast?.elim [] (·.2)
      let envelopes ← withWorkFallback <| opened.mapM fun own => do
        pure ((own.drop 4).take 64 ++ (← hash (tagged 24
          ((own.drop 68).take (32 + P.maskLength p)))))
      pure ((key, envelopes.flatten ++ proofString), package, state) }

/-! **The honest service with renewals.** The honest service that shows its envelopes (`HonestProvers.serviceWithEnvelopes`) can _renew_ its copies within a proof bound (`Service.withRenewals`). A renewal draws a tape $\rho'$ and new salts for the copies, and publishes links (`HonestProvers.commitOutputs`). -/
def HonestProvers.renewingService {P : HolographicProtocol} (H : HonestProvers P)
    (bound : ChosenProofBound) (secrets : P.Secrets) :
    Service P.interface.withRenewals :=
  (H.serviceWithEnvelopes secrets).withRenewals (fun state => do
    let ρ' := some (← H.sampleLinkTape)
    let fresh ← drawSalts 32
    let releases ←
      withWorkFallback (H.commitOutputs secrets state.ρ ρ' state.salts fresh)
    let published := publishedStrings (some state.published) releases
    pure (published, { state with ρ', releases, published })) bound

/-! **How the turns of a view ended.** The proof string of a turn in a view shows whether the turn served a batch, was a renewal, or was refused. -/
def ServiceView.turns {I : Interface}
    (view : ServiceView I.withRenewals) : List Turn :=
  view.batches.map fun
    | (_, some (.inl _), _) => .batch
    | (_, some (.inr _), _) => .renewal
    | (_, none, _) => .refused

/-! **A view without its renewals.** Without its renewals, a view keeps the turns that served a batch, with the packages that are not missing, and no asks. -/
def ServiceView.withoutRenewals {I : Interface}
    (view : ServiceView I.withRenewals) : ServiceView I :=
  { view with
    batches := view.batches.filterMap fun
      | (some mode, some (.inl proofString), packages) =>
          some (mode, proofString,
            packages.filterMap fun own => own.2.map (own.1, ·))
      | _ => none
    asks := [] }

/-! **The further error for keys.** With renewals and up to $t$ turns, randomness from keys adds the error $t^2 / 2^{195}$, which is $2^{-151}$ at $t = 2^{22}$. -/
def keyError (t : ℕ) : ℝ≥0∞ := t ^ 2 / 2 ^ 195

/-! **Limits with renewals.** With renewals, the limits of the service (`HonestProvers.limits`) allow a given number of turns, and a renewal is asked for without requests. -/
def HonestProvers.renewingLimits {P : HolographicProtocol}
    (H : HonestProvers P) (turns : ℕ) : Limits (Option P.BatchLayout) :=
  { H.limits with
    admits := fun mode requests =>
      mode.elim (requests = []) (P.Admitted · requests)
    batches := turns }

/-! **Scores, positions and bits with renewals.** A turn that asks for a batch, even a refused one, has the scores, positions and bits of this batch (`HonestProvers.leakWithBits`). A renewal has none. -/
def HonestProvers.renewingLeak {P : HolographicProtocol} (H : HonestProvers P)
    (secrets : P.Secrets) (batch : Batch (Option P.BatchLayout)) :
    PMF (List (Option ℕ × ℕ) × List ℕ) :=
  match batch.mode with
  | some p => H.leakWithBits secrets ⟨p, batch.members⟩
  | none => PMF.pure ([], [])

end Statements
