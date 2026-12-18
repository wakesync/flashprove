-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedInOrderRun.lean: the single theorem for rooms with first programs, for the prover with drawn tables, keys, fillers and a drawn slot. After KL/KeyedGRunServes and KeyedGRunSecure.
The limits at the heads of KL/KeyedGRunTop and KL/KeyedInOrderTop hold, but for those on first programs. Further: the bit follows neither the drawn tables nor the slot's draw; the other texts of the batch may decide a real try, so those that follow the draw must never flip it, which no program checks.
A dropped try leaves seeds, keys and notes as they were, and the fallback draws its slot and deals its batch anew. The service's own test isn't defined here. -/
import KL.KeyedInOrderRooms
import KL.KeyedGRunTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InOrder.AsRun
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128 CommitAndProve.Preprocessing
open Keyed.Rooms (Planner PublicParameters)
open Keyed.AsRun.Rooms (Run Seatings)
open InOrder.Rooms (Order Bit)
open Indexed.Rooms (Tagged place modes)
open Lifetime (turns)
variable [Lifetime]
/-- At each draw the batch holds the request at its slot, and beside the one-time tables of each rule some tables meet the room's rules on it. -/
def Deals {pp : PublicParameters} {passes : pp.Passes} {seating} (run : Run passes seating) (weights : pp.Weights) (safeguard : pp.Safeguard) (places : pp.Mode) (x : ClientRequest) : Prop := ∀ r ≤ seating.bound places x, let batch := run.dealer.batch weights safeguard places x r
  (∀ i, ((run.rules i ⟨weights⟩).routine weights safeguard).troupe.Fits (weights, safeguard) places batch) ∧ batch[seating.slot places x r]? = some x
variable (seatings : Seatings) (order : Order) (kept : Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: what it runs, and a try that is kept only where a first program has tables. -/
structure Provider where
  runs : Keyed.AsRun.Rooms.Runs seatings
  attempt : ∀ pp (passes : pp.Passes), Try ((Keyed.AsRun.Rooms.relation pp).showing (kept pp)) (Keyed.AsRun.Rooms.keyed (runs pp passes)).argument
  fits : ∀ pp (passes : pp.Passes) key weights safeguard request, (Keyed.AsRun.Rooms.relation pp).holds key weights safeguard request → (Keyed.AsRun.Rooms.relation pp).takes key request → kept pp key weights safeguard request →
    pp.first (order pp key.1).1 ∧ Deals (runs pp passes) weights safeguard (order pp key.1) (alone key.2 request)
variable {seatings}
def whereDealt (runs : Keyed.AsRun.Rooms.Runs seatings) : Bit := fun pp key weights safeguard request => ∃ passes : pp.Passes, pp.first (order pp key.1).1 ∧ Deals (runs pp passes) weights safeguard (order pp key.1) (alone key.2 request)
variable {order kept} (provider : Provider seatings order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes) : Named 256 pp.Key pp.Weights pp.Safeguard Request Bool := (Keyed.AsRun.Rooms.keyed (provider.runs pp passes)).inOrder (provider.attempt pp passes) (Prod.map (order pp) id)
def named (pp : PublicParameters) : Named 256 pp.Key pp.Weights pp.Safeguard Request Bool := .ifPasses (Rooms.Passes order pp) fun passes => keyed provider passes.once.toPasses
variable {pp : PublicParameters}
/-- **The simulator follows order and law of the slot alone.** -/
theorem oneSimulator (passes : pp.Passes) {kept'} (other : Provider seatings order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
/-- **Keys and verifier.** A verifier key holds two keys of the scheme without tries, and steps 5 and 7 are its steps at the key that the bit names; these are the single theorem's (AsRun.sameVerifier). -/
theorem acceptsAll_eq (passes : Rooms.Passes order pp) : let P := passes.once.toPasses; let own := keyed provider P; let A := own.linking.argument; let B := (Keyed.AsRun.Rooms.keyed (provider.runs pp P)).linking.argument
    named provider pp = own ∧ ∀ hash below, B.index.run hash = .pure (some below) → ∃ keys : A.Keys, A.index.run hash = .pure (some keys) ∧ ∀ asked (bit : Bool), let ran := if bit then (order pp asked.1, asked.2) else asked
      Function.eval bit (keys.2 asked).2.2 = (below.2 ran).2.2 ∧ ∀ model safeguard proofs request link proof, A.acceptsAll keys model safeguard (asked, proofs, request, .inr (link, bit, proof)) = B.acceptsAll below model safeguard (ran, proofs, request, .inr (link, proof)) :=
  ⟨dif_pos passes, fun _ _ made => (Named.inOrder_reads (provider.attempt pp passes.once.toPasses) _ made).imp fun _ => .imp_right fun k asked bit => k asked bit _ rfl⟩
omit provider in
/-- **Not empty.** Under a law that reaches each slot with room, some runs keep a try in each first room behind klr, at each class, for some weights and all safeguards. The check passes by InOrder.Rooms.notEmpty. -/
theorem notEmpty : ∃ (seatings : Seatings) (runs : Keyed.AsRun.Rooms.Runs seatings), ∀ pp : PublicParameters,
    (∀ (places : pp.Mode) batch slot x, (pp.room places.1).Admitted places.2 batch → batch[slot]? = some x → ∃ r ≤ (seatings pp).bound places x, (seatings pp).slot places x r = slot) ∧
    ∀ passes : pp.Passes, Rostered passes.toAreRooms → Nonempty pp.Weights → ∃ weights, ∀ safeguard room, pp.first room → ∀ scoreClass : Fin 42, ∃ asked request, let R := Keyed.AsRun.Rooms.relation pp
      ((itsFirst pp asked).1 = room ∧ request.bits.isSome ∧ R.holds (asked, scoreClass) weights safeguard request ∧ R.takes (asked, scoreClass) request) ∧ whereDealt itsFirst runs pp (asked, scoreClass) weights safeguard request := by
  obtain ⟨rule⟩ := Keyed.Rooms.rulesExist
  let All (pp : PublicParameters) (m : pp.Mode) := (pp.room m.1).Admitted m.2
  let dealer (pp : PublicParameters) := (Keyed.AsRun.Proof.reaching_deals (Admits := All pp) (fun m => (pp.room m.1).schedules.slots) pp.Weights pp.Safeguard).some
  refine ⟨_, fun pp passes => ⟨0, fun _ => rule pp passes, .sample _ (fun _ => []) fun _ => [], (dealer pp).batch, fun w s m x room r le => ((dealer pp).fits w s m x (fun y u => (room y u).imp fun _ => .imp_left And.right) r le).imp_left
    (⟨(room _ (.head _)).choose_spec.1.1, ·⟩)⟩, fun pp => ⟨Keyed.AsRun.Proof.reaching_all fun _ _ => Keyed.AsRun.Proof.short, fun passes klr some => ?_⟩⟩
  obtain ⟨w, quiet⟩ := Final.Rooms.Proof.quiet (passes.staff some)
  refine ⟨w, fun s i first c => ((klr.ordered passes).2 w s i first c).imp fun _ => .imp fun _ k => ⟨⟨k.1.1, k.1.2.1, k.1.2.2.1, Keyed.AsRun.Proof.hasRoom (Admits := pp.Admitted) k.1.2.2.2⟩, decide_eq_true ⟨passes, ?_⟩⟩⟩
  cases k.1.1
  exact ⟨first, fun r le => ((dealer pp).fits w s _ _ (Keyed.AsRun.Proof.hasRoom (Admits := All pp) k.2) r le).imp_left fun y _ => (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mp (Final.Rooms.Proof.fitted _ _ (w, s) _ (quiet _) y)⟩
end KL.Keyed.InOrder.AsRun
