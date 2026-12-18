-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGJoinedRun.lean: the single theorem for keys that share a commitment (KL/KeyedGJoinedTop) for the prover of KL/KeyedGRunKits: drawn tables, fillers and a drawn slot.
For listed keys that aren't linked. Completeness and hiding speak of a provider's own commitment under secret keys; for commitments under a published PRF key only the games on digests and their ties hold. The slot shows. No real run is an instance.
The limits at the heads of KL/KeyedGJoinedTop and KL/KeyedGRunKitsTop hold, but for those on a proof of one request with tables by a fixed rule. Further: all draws are fresh: there are no PRF keys here (KL/KeyedGRunKitsKeysJoined has them). One request of the verifier in a proof; no program is tied to this prover. The bit follows neither the drawn tables nor the slot's draw;
the other texts of the batch may decide a real try, so those that follow the draw must never flip it, which no program checks. A dropped try leaves the state as it was, and the fallback draws its slot and deals its batch anew. The service's own test isn't formalized here.
Verifier, extractor, ties and games are those of KL/KeyedGJoinedTop, by named_eq; the check passes by Joined.notEmpty. -/
import KL.KeyedGJoinedTop
import KL.KeyedGRunKitsTop
import KL.KeyedInOrderRun
import KL.KeyedGPinnedMore
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.Joined.AsRun
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open Keyed.OwnCounts (Planner PublicParameters)
open Keyed.AsRun.Kits (Seatings)
open InOrder (itsFirst Rostered)
open InOrder.OwnCounts (Order Bit)
variable [Lifetime] {copies : ℕ}
/-- What it runs, as a provider below. -/
def below {pp : PublicParameters} (passes : pp.Passes copies) {seating : Seating pp.Place} (run : Beside.Run passes.beside seating) : Below passes := ⟨run.provider, (Keyed.AsRun.Kits.keyed passes run).simulator⟩
variable (copies) (seatings : Seatings) (order : Order) (kept : Bit)
set_option genSizeOf false in
set_option genInjectivity false in
/-- **The provider**: what it runs, and a try that is kept only where a first program has tables. -/
structure Provider where
  runs : Keyed.AsRun.Kits.Runs copies seatings
  attempt : ∀ (pp : PublicParameters) (passes : pp.Passes copies), Try ((Keyed.AsRun.Kits.relation pp).showing (kept pp)) (below passes (runs pp passes)).own.argument
  fits : ∀ (pp : PublicParameters) (passes : pp.Passes copies) key weights safeguards request, (Keyed.AsRun.Kits.relation pp).holds key weights safeguards request → (Keyed.AsRun.Kits.relation pp).takes key request → kept pp key weights safeguards request →
    (pp.kit key.1.1).first (order pp key.1.1 key.1.2).1 ∧ (runs pp passes).Deals weights safeguards (order.key key).1 (alone key.2 request)
def claims : Claims := { Keyed.OwnCounts.claims with Shown := fun _ => Bool, relation := fun pp => (Keyed.AsRun.Kits.relation pp).showing (kept pp) }
variable {copies seatings}
def whereDealt (runs : Keyed.AsRun.Kits.Runs copies seatings) : Bit := fun pp key weights safeguards request =>
  ∃ passes : pp.Passes copies, (pp.kit key.1.1).first (order pp key.1.1 key.1.2).1 ∧ (runs pp passes).Deals weights safeguards (order.key key).1 (alone key.2 request)
variable {order kept} (provider : Provider copies seatings order kept)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := (below passes (provider.runs pp passes)).keyed order (provider.attempt pp passes)
def named (pp : PublicParameters) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Bool pp.Kit := .ifPasses (InOrder.OwnCounts.Passes copies order pp) fun passes => keyed provider passes.once
variable {pp : PublicParameters}
attribute [local irreducible] CommitAndProve.Preprocessing.ZeroKnowledge NamedByKey.Secure Beside.Run.provider in
theorem Proof.secure (passes : InOrder.OwnCounts.Passes copies order pp) : (keyed provider passes.once).Secure ((Keyed.AsRun.Kits.relation pp).showing (kept pp)) pp.kitOf (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0
    (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 := by
  have once := passes.once; let run := provider.runs pp once
  have fewer : once.beside.copies ≤ copies := once.few.2
  have k := Beside.Run.fitting_secure (J := once.beside) (ζ := (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155)
    run pp.key once.standIn once.rooms once.room once.formed (fun _ => ⟨le_rfl, le_rfl⟩) (fun kit => (once.each kit).requests.1) once.turns.2 (by unfold Final.Beside.keyedError; gcongr)
  have covers : Covers order (Keyed.AsRun.Kits.relation pp) (run.fitting pp.key) (kept pp) := ⟨rfl, fun key w s r right takes =>
    have plain {key} (v : pp.relation.holds key w s r) : (Beside.relation once.beside pp.key).holds key w s r := ⟨v.1.2, fun bits y => (v.2 bits y).2⟩
    ⟨(takes _ (.head _)).choose_spec.1.1, ⟨⟨plain right, List.forall_mem_singleton.2 (run.deals_ofRoom w s _ _ takes)⟩, trivial⟩, fun k => let fits := provider.fits pp once key w s r right takes k
      ⟨fits.1, ⟨plain ((passes.claims ..).mpr right), List.forall_mem_singleton.2 fits.2⟩, trivial⟩⟩⟩
  exact Below.secure passes (below once run) (provider.attempt pp once) covers ⟨k.1, k.2⟩
omit provider in
open Counted in
theorem Proof.short {passes : pp.Passes copies} (below : Below passes) : below.own.argument.index.QueryBound (2 ^ 54) := by
  let J := passes.beside; have formed := Beside.formedOnce passes.formed
  have plain := Once.Proof.plain_both (Beside.index_plain formed.2 (Beside.roomOf (J := J) pp.key)) (Beside.make_plain formed.1)
  have short : FewAlg _ (2 ^ 54) Any := (Once.Proof.few_both (Beside.index_few formed.1 (Beside.roomOf (J := J) pp.key) passes.rooms) (Beside.make_few formed.1 (Beside.fewKits passes.rooms))).mono (fun _ => id) (by norm_num)
  refine Once.Proof.Staged.unmapped _ _ _ (?_ : (Keyed.Kits.Outers.Own.linking (Beside.outers J) below.provider pp.key (index passes)).argument.index.QueryBound _)
  rw [Keyed.Kits.Outers.Own.Proof.index_eq, Indexed.reading]; erw [plain]
  exact CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ ((RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 short.queryBound)
open Keyed.Once (steadyErrorForKits) in
/-- **Binding and soundness in stages**, without links and with them, within the limits of KL/KeyedGPinnedMore. -/
theorem isStaged (passes : InOrder.OwnCounts.Passes copies order pp) : let own := keyed provider passes.once; let R := (Keyed.AsRun.Kits.relation pp).showing (kept pp); let ε t n := indexedError t + steadyErrorForKits t n
    IsStaged R own.extractor (⟨id, id⟩ : CommitmentNames own.argument (List Commitment)) steadyErrorForKits ε ∧
      IsStaged R.withLinks (own.linking.extractor pp.kitOf own.extractor) (⟨id, id⟩ : CommitmentNames _ (List Commitment)) steadyErrorForKits ε :=
  Once.Proof.Staged.stagedByKey (J := passes.once.beside) passes.once.common passes.once.few.1 (X := keyed provider passes.once) ⟨id, id⟩
    (CommitAndProve.Preprocessing.Proof.queryBound_map _ _ _ (Proof.short _)) (fun _ _ => rfl) (fun _ _ => rfl) (Proof.secure provider passes)
/-- Where the check passes, the steps are those over a provider below, so KL/KeyedGJoinedTop's statements on verifier and extractor hold of them. The claims are the kits', and a key takes all that it takes there. -/
theorem named_eq (passes : InOrder.OwnCounts.Passes copies order pp) : named provider pp = (below passes.once (provider.runs pp passes.once)).keyed order (provider.attempt pp passes.once) ∧
    (Keyed.AsRun.Kits.relation pp).holds = pp.relation.holds ∧ ∀ key request, pp.relation.takes key request → (Keyed.AsRun.Kits.relation pp).takes key request := ⟨dif_pos passes, Keyed.AsRun.Kits.sameRelation pp⟩
omit [Lifetime] in
theorem Proof.anyBelow {K : Keyed.Kits} {Y : K.Outers} {Key} (key : Key → Y.seals.Place × ℕ) (one other : Y.Made → K.Provider) (index model safeguards inner seating count) {tried R R'} :
    let of P := Keyed.Kits.Outers.Own.namedByKit Y P key index model safeguards ((Y.ahead P key index).simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit (Y.serving P) key index (Keyed.Kits.seatedByKit (Y.serving P) _ inner seating count)))
    ∀ (T : Try R _) (T' : Try R' _), let S := ((of one).inOrder T tried).simulator; let S' := ((of other).inOrder T' tried).simulator
      S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := fun _ _ => ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
attribute [local irreducible] Keyed.Kits.Outers.Own.namedByKit NamedByKey.inOrder in
/-- **The simulator follows order and law of the slot alone.** -/
theorem oneSimulator (passes : pp.Passes copies) {kept'} (other : Provider copies seatings order kept') : let S := (keyed provider passes).simulator; let S' := (keyed other passes).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Proof.anyBelow (Y := Beside.outers passes.beside) pp.key (provider.runs pp passes).provider (other.runs pp passes).provider (index passes) _ _ (Beside.slotsInner passes.standIn) _ Lifetime.turns (provider.attempt pp passes) (other.attempt pp passes)
include provider in
/-- At a key that tries no first room the bit is never set. -/
theorem noBitWithoutFirst (passes : pp.Passes copies) {key weights safeguards request} (right : (Keyed.AsRun.Kits.relation pp).holds key weights safeguards request) (taken : (Keyed.AsRun.Kits.relation pp).takes key request)
    (total : ¬(pp.kit key.1.1).first (order pp key.1.1 key.1.2).1) : kept pp key weights safeguards request = false := Bool.eq_false_iff.2 fun k => total (provider.fits pp passes _ _ _ _ right taken k).1
omit provider in
/-- **Not empty.** Under a law that reaches each slot with room, some runs keep a try in each first room behind klr, at each class, for some rule, quiet weights and all safeguards. -/
theorem notEmpty : ∃ (seatings : Seatings) (runs : Keyed.AsRun.Kits.Runs copies seatings), ∀ pp : PublicParameters, let order : Order := fun pp kit => itsFirst (pp.kit kit)
    (∀ (place : pp.Place) batch slot x, ((pp.kit place.1).room place.2.1).Admitted place.2.2 batch → batch[slot]? = some x → ∃ r ≤ (seatings pp).bound place x, (seatings pp).slot place x r = slot) ∧
    ∀ passes : pp.Passes copies, (∀ kit, Rostered (passes.each kit).toAreRooms) → ∃ weights, ∀ safeguards kit room, (pp.kit kit).first room → ∀ scoreClass : Fin 42, ∃ asked request, let key : pp.Key := (⟨kit, asked⟩, scoreClass)
      ((order pp kit asked).1 = room ∧ request.bits.isSome ∧ (Keyed.AsRun.Kits.relation pp).holds key weights safeguards request ∧ (Keyed.AsRun.Kits.relation pp).takes key request) ∧ whereDealt order runs pp key weights safeguards request := by
  obtain ⟨rule⟩ := Keyed.OwnCounts.Proof.rulesExist (copies := copies)
  let All (pp : PublicParameters) (m : pp.Place) := ((pp.kit m.1).room m.2.1).Admitted m.2.2
  let dealer (pp : PublicParameters) := (Keyed.AsRun.Proof.reaching_deals (Admits := All pp) (fun m => ((pp.kit m.1).room m.2.1).schedules.slots) pp.Model pp.Safeguards).some
  refine ⟨_, fun pp passes => ⟨0, fun _ => rule pp passes, (dealer pp).batch, fun w s m x room r le => ((dealer pp).fits w s m x (fun y u => (room y u).imp fun _ => .imp_left And.right) r le).imp_left
    (⟨(room _ (.head _)).choose_spec.1.1, ·⟩)⟩, fun pp => ⟨Keyed.AsRun.Proof.reaching_all fun _ _ => Keyed.AsRun.Proof.short, fun passes klr => ?_⟩⟩
  obtain ⟨w, quiet⟩ := Final.Beside.someQuiet passes.oneFrame
  refine ⟨w, fun s kit i first c => (((klr kit).ordered (passes.each kit)).2 (w.1 kit) (s.1 kit) i first c).imp fun _ => .imp fun _ k =>
    ⟨⟨k.1.1, k.1.2.1, k.1.2.2.1, (Keyed.AsRun.Kits.sameRelation pp).2 _ _ k.1.2.2.2⟩, decide_eq_true ⟨passes, ?_⟩⟩⟩
  cases k.1.1
  exact ⟨first, fun r le => ((dealer pp).fits w s _ _ (Keyed.AsRun.Proof.hasRoom (Admits := All pp) k.2) r le).imp_left fun y _ =>
    (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mp (Final.Rooms.Proof.fitted _ _ (w.1 kit, s.1 kit) _ (fun _ => quiet s.1 kit _ first) y)⟩
end KL.Keyed.Joined.AsRun
