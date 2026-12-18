-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Corruptions
import Proofs.Earlier.Renewals
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The interface with bits.** In an interface (`Interface`) _with bits_, a package also holds an opening or none (`HolographicProtocol.readOpening`). An ask names a slot, and its answer is an opening. -/
abbrev Interface.withBits (I : Interface) : Interface :=
  { I with
    Package := I.Package × Option Bytes, Answer := Bytes, Ask := ℕ }

/-! **The service with bits.** Let $Z$ be a service (`Service`) whose answer about a batch lists the openings of its slots, and let a relation say which requests are _taken_ in which mode. The service _with bits_ acts as $Z$, and after each batch it asks $Z$ for this list, by a fixed ask, and keeps it, or the empty list if there is no answer. It adds opening $i$ to the package of request $i$ if this request is taken. An ask for a slot gets the opening of this slot alone. -/
def Service.withBits {I : Interface} (Z : Service I)
    (Taken : I.Mode → ClientRequest → Prop)
    (what : I.Ask := by exact ())
    (listed : I.Answer → List Bytes := by exact (·.2)) :
    Service I.withBits where
  State := Z.State × List (List Bytes)
  start := do
    let (commitment, published, state) ← Z.start
    pure (commitment, published, state, [])
  batch := fun (state, kept) mode requests => do
    let (proofString, package, state) ← Z.batch state mode requests
    let (answer, state) ← Z.ask state kept.length what
    let openings := answer.elim [] listed
    let own i := if ∃ r ∈ requests[i]?, Taken mode r
      then openings[i]? else none
    pure (proofString, fun i => (package i, own i), state,
      kept ++ [openings])
  ask := fun (state, kept) batch slot =>
    pure (kept[batch]?.bind (·[slot]?), state, kept)

/-! **The leak by slot.** Let a leak (`ServiceSimulator.world`) have the bits of all slots as its second part. The leak _by slot_ adds to its first part the bits at the position of each corrupted request that is taken. Its second part is the function from slots to bits, of which a simulator per ask (`ServiceSimulator.perAsk`) gets the value at the asked slot alone. -/
def leakBySlot {Mode Told : Type} (Taken : Mode → ClientRequest → Prop)
    (leak : Batch Mode → PMF (Told × List ℕ)) (B : Batch Mode) :
    PMF ((Told × List (Option ℕ)) × (ℕ → Option ℕ)) :=
  (leak B).map fun (told, bits) =>
    let own := (B.members.zipIdx.filter (·.1.2)).map fun ((r, _), i) =>
      if Taken B.mode r then bits[i]? else none
    ((told, own), fun slot => bits[slot]?)

/-! **Late simulators that get only what is asked.** A simulator for late corruptions (`LateSimulator`) acts _per ask_ in the same way (`ServiceSimulator.perAsk`). -/
def LateSimulator.perAsk {I : Interface} {AtBatch C : Type}
    (S : LateSimulator I AtBatch C) :
    LateSimulator I AtBatch (I.Ask → C) :=
  ⟨S.toServiceSimulator.perAsk, S.corrupt⟩

/-! **The further error for bits.** Opening slots one by one adds the error $t / 2^{166}$ over $t$ batches or turns. This is $2^{-151}$ at $t = 2^{15}$. It is for $2^{64}$ hash queries, and the errors of co-committed services and installations include it. -/
def bitsError (t : ℕ) : ℝ≥0∞ := t / 2 ^ 166

/-! **Requests that are taken.** In any mode, a protocol _takes_ the client requests that are well formed. These are the requests that get a proof (`HonestProvers.ServesClients`). -/
def HolographicProtocol.TakesIn (P : HolographicProtocol) {Mode : Type}
    (_ : Mode) (r : ClientRequest) : Prop :=
  P.WellFormed (0 :: r.prompt) r.output

/-! **A view without its bits.** Without its bits, a view (`ServiceView`) has neither the openings in the packages nor the asks. -/
def ServiceView.withoutBits {I : Interface}
    (view : ServiceView I.withBits) : ServiceView I :=
  { view with
    batches := view.batches.map fun (mode, proofString, packages) =>
      (mode, proofString, packages.map fun (r, own, _) => (r, own))
    asks := [] }

/-! **Serving the bits of a batch.** Let $h$ be a hash function, $C$ a commitment and $\pi$ a proof without a client's string, which names a commitment $C'$. Let client requests be given with proof strings and openings, and slots with the answers to asks. The _bits are served_ if the following holds under $h$, $C$ and $C'$.
A request that is taken (`HolographicProtocol.TakesIn`) has the strings of $\pi$ with its own, an opening and a score (`HonestProvers.score`). The opening passes the check without texts (`HolographicProtocol.checkWithoutMessages`) at the client's slot (`slotNumber`) with the safeguard's bits, and is the answer to each ask for this slot. If the batch layout allows the score and the temperature, all checks pass (`HolographicProtocol.checkAll`) for the request with this score and these bits. Any other request has no opening.
An ask for any slot of the batch has an opening, which passes the check without texts with some bits. -/
def HonestProvers.ServesBits {P : HolographicProtocol}
    (H : HonestProvers P) (secrets : P.Secrets) (hash : Hash)
    (C : Commitment) (π : P.Proof)
    (clients : Set (ClientRequest × ProofStrings × Option Bytes))
    (asks : Set (ℕ × Option Bytes)) : Prop :=
  let (p, key, shared) := π
  let C' := shared.safeguardCommitment
  (∀ r own handed, (r, own, handed) ∈ clients →
    if P.TakesIn p r then
      own = { shared with slotString := own.slotString } ∧
      ∃ opening ∈ handed, ∃ score ∈ H.score secrets.1 r,
        let x := score :: r.prompt
        let bits := P.bits p secrets.1 secrets.2 x r.output
        let slot := slotNumber own.slotString
        (decides (P.checkWithoutMessages C C' ⟨slot, bits, opening⟩
          π)).evaluate hash = true ∧
        (∀ answer, (slot, answer) ∈ asks → answer = handed) ∧
        (P.Allows p x → (decides (P.checkAll C C'
          ⟨r.prompt, r.output, score, bits⟩ (p, key, own)
          opening)).evaluate hash = true)
    else handed = none) ∧
  ∀ slot answer, (slot, answer) ∈ asks → slot < P.maxBatchSize p →
    ∃ opening ∈ answer, ∃ bits, (decides (P.checkWithoutMessages C C'
      ⟨slot, bits, opening⟩ π)).evaluate hash = true

/-! **Serving with bits.** A view $v$ with bits is _served_ if, without its bits, it serves the clients (`HonestProvers.ServesClients`), and the bits of each batch are served (`HonestProvers.ServesBits`) for the proof that consists of the published strings and the batch's. -/
def HonestProvers.Serves {P : HolographicProtocol} (H : HonestProvers P)
    (secrets : P.Secrets) (hash : Hash)
    (view : ServiceView P.interface.withBits) : Prop :=
  H.ServesClients secrets hash view.withoutBits ∧
  ∀ (n : ℕ) p key batch packages,
    view.batches[n]? = some (p, (key, batch), packages) →
    H.ServesBits secrets hash view.commitment
      (p, key, { view.published with batch })
      {own | own ∈ packages} {ask | (n, ask) ∈ view.asks}

/-! **Serving every turn.** Let $h$ be a hash function and $v$ a view with renewals and bits. _Every turn is served_ if the following conditions hold.

If the proof bound allows a turn after the turns before it (`ChosenProofBound.Allows`), the turn has a proof string, which is a batch's exactly if a batch was asked for, and each corrupted client of a batch has proof strings. Otherwise the turn has no proof string.
Without its bits and renewals, $v$ serves the clients (`HonestProvers.ServesClients`).
The bits of each served batch are served (`HonestProvers.ServesBits`) for the proof that consists of the last strings published before its turn and the batch's string, without the envelopes in front (`HonestProvers.serviceWithEnvelopes`). These strings name the first commitment to the safeguard. -/
def HonestProvers.ServesEveryTurn {P : HolographicProtocol}
    (H : HonestProvers P) (bound : ChosenProofBound) (secrets : P.Secrets)
    (hash : Hash)
    (view : ServiceView P.interface.withRenewals.withBits) : Prop :=
  (∀ turn mode proofString packages,
    view.batches[turn]? = some (mode, proofString, packages) →
    if bound.Allows (view.withoutBits.turns.take turn) mode then
      (∃ found ∈ proofString, found.isLeft = mode.isSome) ∧
        (mode.isSome → ∀ own ∈ packages, own.2.1.isSome)
    else proofString = none) ∧
  H.ServesClients secrets hash view.withoutBits.withoutRenewals ∧
  ∀ turn p key shown packages,
    view.batches[turn]? =
      some (some p, some (.inl (key, shown)), packages) →
    let published := ((view.batches.take turn).filterMap fun earlier =>
      earlier.2.1.bind (·.getRight?)).getLast?.getD view.published
    let batch := shown.drop (96 * P.maxBatchSize p)
    published.safeguardCommitment = view.published.safeguardCommitment ∧
    H.ServesBits secrets hash view.commitment
      (p, key, { published with batch })
      {(r, own, handed) | (r, some own, handed) ∈ packages}
      {ask | (turn, ask) ∈ view.asks}

end Statements
