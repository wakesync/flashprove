-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoomsInBatch.lean: one client in a shared batch over rooms, the form of KL/FinalInBatch's statement built on statement 6 for rooms (KL/FinalRoomsServe). -/
import KL.RoomsInBatchCore

/-! # One client in a shared batch, over rooms

The index is the weights; an instance is the client's prompt words, reply and number in the batch; the witness is the other requests of the batch (its company).
The honest prover proves the whole batch in the room and places that the seat (statement 6's premise) picks for the client's text, and hands out the client's files.

What a reader must know:
- Binding adds nothing beyond statement 6: the relation's language at weights w is statement 6's with V's first test,
  and the extractor's witness is a filler made from the instance. Nothing is said of the other requests, the number, or the room and places of an accepted proof.
- V first tests the number at the room and places that the seat picks for the client's text (Enters), then is statement 6's verifier, which takes proofs from any room.
  It compares neither the number nor room and places with the proof. The executable verifier reads no number, makes no such test and holds no seat.
- Relation, verifier and extractor take the seat, and binding and the language lemma use the premise seats; in statement 6 only the honest halves do.
- The other requests are hidden because room and places follow the client's text alone, never the company, the number or the secrets. A provider that picks room and places
  by the whole batch or the secrets (the service's Provider.pick, statements 4 and 5) is not covered, nor are members of a batch that the seat would send to another room.
- The company must be admitted in the client's room: with whole slots every request is valid under that room's terms, with shared slots it fits the layout (PublicFiles.Admitted).
  A company of another text is shown only with whole slots; with shared slots only the client alone at number 0 is shown.
- No bit checks, links or renewals on the honest side; each proof is of a fresh batch, and every request has nonce 0.
- The honest prover uses the staff's own fill of the batches' tables wherever it meets the rules, and else tables chosen by Classical.epsilon (Troupe.best; FinalRoomsServe.ownTables), as in statement 6 for rooms.
What is new is completeness for batch proofs and privacy of the weights and of the other requests. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

/-! ## The relation, the extractor's company and V's first test, over rooms -/

namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)

/-- **V's first test**, on the instance alone: KL/FinalInBatch's test Enters, at the room and places that the seat picks for the client's text
(the number is that of a slot there, and with shared slots the request has room there behind empty texts). -/
def Enters (seat : List Token × List Token → rooms.Places) (x : PlacedRequest) : Prop :=
  (rooms.setup (seat (x.prompt, x.output)).1).Enters (seat (x.prompt, x.output)).2 x
/-- **The relation.** An instance is the client's prompt words, reply and number in the batch; the witness is the other requests. Every request of the batch carries nonce 0.
The client's request is in statement 6's relation (rooms.ValidOutput), its number is within the batch, and the batch is admitted at the room and places that the seat picks
for the client's text. The other requests' replies need not be the model's. -/
def batchRelation (seat : List Token × List Token → rooms.Places) : IndexedRelation rooms.Weights PlacedRequest Company Unit where
  rel weights x others := rooms.ValidOutput weights x.prompt x.output ∧ x.slot ≤ others.length ∧
    (rooms.setup (seat (x.prompt, x.output)).1).Admitted (seat (x.prompt, x.output)).2 ((x.batch others).map fun text => (⟨0, text.1, text.2⟩ : ClientRequest))
  pp _ := ()
/-- The extractor's company, a filler that is a function of the instance alone: KL/FinalInBatch's filler at the room that the seat picks. So binding says nothing of the real company. -/
def filler (seat : List Token × List Token → rooms.Places) (x : PlacedRequest) : Company := (rooms.setup (seat (x.prompt, x.output)).1).filler x

/-! ## Lemmas -/

namespace Proof
variable {rooms}
/-- Where the seat seats the text, an instance that V lets in, with a request of statement 6's relation, is in the relation with the extractor's company. -/
theorem batchFilled {staff : rooms.Staff} {seat} (seats : staff.Seats seat) {w} {x : PlacedRequest} (yes : rooms.ValidOutput w x.prompt x.output) (enters : rooms.Enters seat x) :
    (rooms.batchRelation seat).rel w x (rooms.filler seat x) :=
  let ⟨⟨j, fit⟩, v⟩ := yes
  let ⟨_, fit', _⟩ := seats (x.prompt, x.output) j fit
  ⟨yes, Final.Proof.admitted_filler (rooms.setup (seat (x.prompt, x.output)).1).toPublicFiles (seat (x.prompt, x.output)).2 (Final.Proof.valid_of _ (v _ fit')) enters⟩
end Proof
end KL.Final.Rooms
