-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchPickedTop.lean: the schemes of KL/ArchRequestScheme and KL/ArchScheme with inputs, model and constraints picked after queries. Completeness and zero knowledge, at the errors of the single theorem, in the notions of KL/PickedHides, PickedByKey and ArchPicked.
Limits. Those of KL/PickedOnce, PickedKits and ArchRequestTop. Digests in the files are fixed, not hashed by the oracle. -/
import KL.ArchPickedFrom
import KL.ArchRequestPicked
import KL.ArchRequestTop
import KL.ArchScheme
import KL.PickedKits
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
section
variable {Key M G Rq Sh Room Asked Group : Type} [Nonempty Asked] {X : Moves Key Rq Room Asked} {R : Relation Key M G Rq Sh} {R' : Relation Room M G Asked Sh} {l : Trace 256} {ζ : ℕ → ℝ≥0∞}
theorem Overlay.Through.hidesAt {K K' Rq' Sh' T : Type} {B : Argument 256 K M G Rq} {O : Overlay B K' Rq'} {X : O.Through} {R : Relation K M G Rq Sh} {R' : Relation K' M G Rq' Sh'} {budget budget'} {tag : _ → T} {tag'} (C : X.Carries R R' budget budget' tag tag') {S S'} (Y : X.Simulates R R' S S')
    (h : HidesAt l R B budget S ζ) : HidesAt l R' O.argument budget' S' ζ := fun m g t V Z fair bound => by
  rw [(ideal_eq (V := V) C fair Y).1]
  exact Picked.Under.map _ (fun f => (real_eq C fair f).1) (h m g t (X.watcher V Z) _ (fair_asker (V := V) C fair) fun _ => Drawing.down_bound _ _ _ _ _ _ (bound _))
/-- The simulator draws the place, and runs the one below. -/
def Named.movedFrom {N : Named 256 Key M G Rq Sh} (X : Moves Key Rq Room Asked) (P : RoomKeys N.argument X.room) (S : N.linking.Simulator Sh) : (N.moved X P).linking.Simulator Sh := ⟨X.simulator P S.toSimulator, S.renew⟩
def NamedByKey.movedFrom {N : NamedByKey 256 Key M G Rq Sh Group} (X : Moves Key Rq Room Asked) (P : RoomKeys N.argument X.room) (S : N.linking.Simulator Sh) : (N.moved X P).linking.Simulator Sh := ⟨X.simulator P S.toSimulator, S.renew⟩
theorem Named.moved_hidesAt {N : Named 256 Key M G Rq Sh} {P : RoomKeys N.argument X.room} (faithful : P.Faithful) (C : X.Carries R R') {S : N.linking.Simulator Sh} {requests links turns}
    (h : HidesAt l R.withLinks N.linking.argument (renewing links requests turns) S.linked ζ) : HidesAt l R'.withLinks (N.moved X P).linking.argument (renewing links requests turns) (Named.movedFrom X P S).linked ζ :=
  let ⟨any⟩ := ‹Nonempty Asked›; Overlay.Through.hidesAt (Moves.linkingCarries any faithful C Moves.tagged_renewing) (Moves.linkingSimulates any faithful C S) h
theorem NamedByKey.moved_hidesAt {N : NamedByKey 256 Key M G Rq Sh Group} {P : RoomKeys N.argument X.room} (faithful : P.Faithful) (C : X.Carries R R') {S : N.linking.Simulator Sh} {group : Room → Group} {requests links : Group → ℕ} {turns}
    (h : HidesAt l R.withLinks (N.linking.argument (group <| X.room ·)) (byGroup (group <| X.room ·) turns fun g => renewing (links g) (requests g) turns) (S.linked _) ζ) :
    HidesAt l R'.withLinks ((N.moved X P).linking.argument group) (byGroup group turns fun g => renewing (links g) (requests g) turns) ((NamedByKey.movedFrom X P S).linked group) ζ :=
  let ⟨any⟩ := ‹Nonempty Asked›; Overlay.Through.hidesAt (Moves.linkedCarries any faithful C Moves.tagged_byGroup) (Moves.linkedSimulates any faithful C S) h
end
end CommitAndProve.Preprocessing
namespace CommitAndProve.Architecture.FromKeyed
open Preprocessing (HashedScheme Moves RoomKeys)
/-- **Both steps, for any scheme**: keys by room, and the seven steps with a provider that counts. -/
theorem moved_isSecure {lam} {C : Preprocessing.Claims} {Y : HashedScheme lam C} {Room Asked : C.PublicParameters → Type} [∀ pp, Nonempty (Asked pp)] {R' : ∀ pp, Preprocessing.Relation (Room pp) (C.Model pp) (C.Safeguards pp) (Asked pp) (C.Shown pp)}
    {X : ∀ pp, Moves (C.Key pp) (C.Request pp) (Room pp) (Asked pp)} {P : ∀ pp d, RoomKeys (Y.argument pp d) (X pp).room} (faithful : ∀ pp d, (P pp d).Faithful) (carries : ∀ pp, (X pp).Carries (C.relation pp) (R' pp))
    {N most turns : C.PublicParameters → ℕ} {Admits : C.Spec → C.Par → Prop} (told : ∀ spec par, let pp := Y.derive spec par; N pp = Y.requests par ∧ most pp = Y.links par ∧ turns pp = Y.turns par) (some : ∀ spec par, Admits spec par → 0 < Y.turns par)
    {S E α β ε ζ} (secure : Y.IsSecure S Admits E α β ε ζ) :
    (hashed (Y.moved R' X P) N most turns (fun pp d => (X pp).extractor (P pp d) (E pp d)) fun pp d asked => ⟨(X pp).simulator (P pp d) (S pp d asked).toSimulator, (S pp d asked).renew⟩).IsSecure Admits α β ε ζ :=
  hashed_isSecure (X := Y.moved R' X P) told some (secure.moved Y R' X P faithful carries)
end CommitAndProve.Architecture.FromKeyed
namespace KL.Arch
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Given CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open CommitAndProve (Trace)
open KL.Arch.Proof
open Lifetime (turns)
variable [Lifetime] {copies : ℕ}

/-! ## The simulators, begun on given answers -/

def OneSetup.from (rules placings) (pp) (_ : Unit) (l : Trace 256) : (OneSetup.named rules placings pp).linking.Simulator Unit :=
  Named.simulatorIf fun passes : Keyed.Once.OneSetup.Passes pp => Named.movedFrom _ _ (Keyed.Once.OneSetup.simulatorFrom (rules pp passes.toPasses) l)
def Rooms.from (rule placings) (pp) (_ : Unit) (l : Trace 256) : (Rooms.named rule placings pp).linking.Simulator Unit :=
  Named.simulatorIf fun passes : Keyed.Once.Rooms.Passes pp => Named.movedFrom _ _ (Keyed.Once.Rooms.simulatorFrom passes.toPasses (rule pp passes.toPasses) l)
def Any.from (rule placings) (pp) (_ : Unit) (l : Trace 256) : (Any.named rule placings pp).linking.Simulator Unit :=
  Named.simulatorIf fun passes : Keyed.Once.Any.Passes pp => Named.movedFrom _ _ (Keyed.Once.Any.simulatorFrom passes.toPasses (rule pp passes.toPasses) l)
def Kits.from (rule : Keyed.SeveralKits.Rule copies) (placings) (pp) (_ : Unit) (l : Trace 256) : (Kits.named rule placings pp).linking.Simulator Unit :=
  Named.simulatorIf fun passes : Keyed.Once.Kits.Passes copies pp => Named.movedFrom _ _ (Keyed.Beside.onceFrom passes.toPasses.standIn pp.key (rule pp passes.toPasses) l)
def Shared.keyedFrom {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) {pp : Keyed.OwnCounts.PublicParameters} (passes : pp.Passes copies) (placing) (l : Trace 256) : (Shared.keyed provider passes placing).linking.Simulator Bool :=
  NamedByKey.movedFrom (N := Keyed.Joined.WithKeys.keyed provider passes) (placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows) ((Shared.roomKeys provider passes).tried (provider.attempt pp passes) order.key) (Keyed.Joined.WithKeys.simulatorFrom provider passes l)
def Shared.from {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) (placings) (pp) (_ : Unit) (l : Trace 256) : (Shared.named provider placings pp).linking.Simulator Bool :=
  NamedByKey.simulatorIf fun passes : Keyed.InOrder.OwnCounts.Passes copies order pp => Shared.keyedFrom provider passes.once (placings pp passes.once) l

/-! ## In the notion of KL/PickedHides and PickedByKey -/

namespace Top
/-- **One setup.** -/
theorem servesAndHides (planner rules placings) : (OneSetup.scheme planner rules placings).hashed.ServesAndHides (OneSetup.from rules placings) 0 fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Named.servesAndHides (C := OneSetup.claims OneSetup.alone) Keyed.Once.plainError_le fun _ _ passes => ⟨⟨(Keyed.Once.OneSetup.plain passes _).map _, passes.requests.2.2⟩, setupSecure (Keyed.Once.OneSetup.Proof.secure passes _),
    fun _ le => Named.moved_hidesAt (setupKeys _) (carriesAlike _ (fun _ _ _ _ => holds_iff) fun _ _ => And.right) (Keyed.Once.OneSetup.hidesAt passes _ le)⟩
/-- **Rooms.** -/
theorem servesAndHides_forRooms (planner rule placings) : (Rooms.scheme planner rule placings).hashed.ServesAndHides (Rooms.from rule placings) 0 fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Named.servesAndHides (C := Rooms.claims Rooms.alone) Keyed.Once.plainError_le fun _ _ passes => ⟨⟨(Keyed.Once.Rooms.plain passes _).map _, (le_min_iff.1 passes.requests.2).2⟩, roomsSecure (Keyed.Once.Rooms.Proof.secure passes _),
    fun _ le => Named.moved_hidesAt (roomsKeys _) (carriesAlike _ (fun _ _ _ _ => holds_iff) fun _ _ => And.right) (Keyed.Once.Rooms.hidesAt passes _ le)⟩
/-- **Any keys.** -/
theorem servesAndHides_forAnyKeys (planner rule placings) : (Any.scheme planner rule placings).hashed.ServesAndHides (Any.from rule placings) 0 fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Named.servesAndHides (C := Any.claims Any.alone) Keyed.Once.plainError_le fun _ _ passes => ⟨⟨(Keyed.Once.Any.plain passes _).map _, (le_min_iff.1 passes.requests.2).2⟩, anySecure (Keyed.Once.Any.Proof.secure passes _),
    fun _ le => Named.moved_hidesAt (anyKeys _) (carriesAlike _ (fun _ _ _ _ => holds_iff) fun _ _ => And.right) (Keyed.Once.Any.hidesAt passes _ le)⟩
/-- **Kits.** -/
theorem servesAndHides_forKits (planner) (rule : Keyed.SeveralKits.Rule copies) (placings) : (Kits.scheme planner rule placings).hashed.ServesAndHides (Kits.from rule placings) 0
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 :=
  Named.servesAndHides (C := Kits.claims) (n := 2 ^ 56) (Keyed.Beside.plainError_le.trans le_self_add) fun spec par passes => ⟨⟨(Keyed.Beside.plain (J := passes.beside) _ passes.rooms passes.formed).map _, passes.turns.1⟩, kitsSecure (Keyed.Once.Kits.secure passes _), fun l le => by
    have fewer : passes.beside.copies ≤ copies := le_of_eq_of_le (Fin.sum_const ((planner.derive spec par).last + 1) (par.links + 1)) passes.few.2
    refine Named.moved_hidesAt (R := (planner.derive spec par).relation) (kitsKeys _ _) (carriesAlike _ (fun _ _ _ _ => holds_iff) fun _ _ => And.right) ?_
    refine (congrArg (fun R : Relation _ _ _ _ _ => HidesAt l R.withLinks _ _ _ _) (Keyed.SeveralKits.Proof.relation_eq passes.toAreKits)).mpr ?_
    exact Keyed.Picked.HidesAt.within (Keyed.Beside.onceAt (J := passes.beside) passes.toPasses.standIn _ passes.rooms passes.room passes.formed (by omega) _ (fun _ => ⟨le_rfl, le_rfl⟩) passes.turns.2) (by unfold Keyed.Beside.plainError; gcongr)⟩
theorem Proof.sharedPlain {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) {pp : Keyed.OwnCounts.PublicParameters} (passes : pp.Passes copies) (placing) : Coinless (2 ^ 56) (Shared.keyed provider passes placing).argument.index :=
  (Keyed.Joined.WithKeys.plain provider passes).map _
attribute [local irreducible] HidesAt Keyed.Joined.WithKeys.simulatorFrom in
theorem Proof.sharedAt {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) {pp} (passes : Keyed.InOrder.OwnCounts.Passes copies order pp) {placing bit} (even : Placing.Even placing ((Shared.relation pp).showing bit) (kept pp)) {l} (le : l.length ≤ 2 ^ 66) :
    HidesAt l ((Shared.relation pp).showing bit).withLinks ((Shared.keyed provider passes.once placing).linking.argument (·.1)) (byGroup (·.1) pp.par.turns fun kit => renewing (pp.kit kit).par.links (pp.kit kit).par.requests pp.par.turns)
      ((Shared.keyedFrom provider passes.once placing l).linked (·.1)) fun t => if t ≤ 2 ^ 64 then Keyed.Beside.plainError passes.once.beside + Lifetime.square / 2 ^ 195 + 5 * stuckAt l else 1 :=
  have k := Keyed.Joined.WithKeys.hidesAt provider passes le
  NamedByKey.moved_hidesAt (N := Keyed.Joined.WithKeys.keyed provider passes.once) (group := fun ρ : Shared.Room pp => ρ.1) (tried (sharedKeys provider passes.once) _ _) (carries (R := (Keyed.AsRun.Kits.relation pp).showing (kept pp)) placing sharedHolds (fun _ _ => And.right) even) k
/-- **Kits that share a commitment.** -/
theorem servesAndHides_forSharedCommitments {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) (planner placings bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Shared.relation pp).showing (bit pp)) (kept pp)) : (Shared.scheme provider planner placings bit).hashed.ServesAndHides (Shared.from provider placings) 0
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1 := by
  refine HashedByKey.servesAndHides (n := 2 ^ 56) (c := 5) (fun _ => trivial) (le_of_eq_of_le (add_right_comm ..) (add_le_add (Keyed.Beside.plainError_le.trans le_self_add) le_rfl)) fun spec par _ => ⟨?_, ?_, fun l le => ?_⟩
  · exact NamedByKey.ifPasses_cases (keyed := fun p => Shared.keyed provider p.once (placings _ p.once)) (S := fun p => (Shared.keyed provider p.once (placings _ p.once)).simulator) (fun X _ => Coinless (2 ^ 56) X.argument.index) (fun p => Proof.sharedPlain provider p.once _) ⟨trivial, fun _ => ⟨_, rfl⟩⟩
  · exact have k := ((isPreprocessingArgument_forSharedCommitments provider planner placings bit even).1 spec par).1; ⟨k.core.completeness, k.linked.completeness⟩
  refine NamedByKey.ifPasses_cases (fun X S => HidesAt l _ (X.linking.argument _) _ (S.linked _) _) (fun p => Keyed.Picked.HidesAt.within (Proof.sharedAt provider p (even _ p.once) (l := l) (by omega)) ?_) (HidesAt.refused rfl (PMF.pure_map ..))
  have fewer : p.once.beside.copies ≤ copies := p.once.few.2
  unfold Keyed.Beside.plainError; gcongr
end Top

/-! ## In the notion of KL/ArchPicked. The steps are those of KL/ArchScheme. -/

namespace Steps
open CommitAndProve.Architecture.FromKeyed (hashed hashedByKey hashed_servesAndHides hashedByKey_servesAndHides)
/-- The same steps, without links and with them. -/
def Same {C} (Y : CommitAndProve.Architecture.Hashed 256 C) (X : CommitAndProve.Architecture.Named 256 C) : Prop :=
  Y.derive = X.derive ∧ ∀ pp d, Y.argument pp d = X.argument pp ∧ (Y.links pp d).argument (Y.group pp) = (X.links pp).argument (X.group pp)
theorem servesAndHides (planner rules placings) : let Y := hashed (OneSetup.scheme planner rules placings).hashed (·.par.requests) (·.par.links) (fun _ => turns) (fun pp _ => (OneSetup.named rules placings pp).extractor) (OneSetup.from rules placings)
    Same Y (forASetup planner rules placings) ∧ Y.ServesAndHides 0 fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  ⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, hashed_servesAndHides (fun _ _ => ⟨rfl, rfl, rfl⟩) (Top.servesAndHides planner rules placings)⟩
theorem servesAndHides_forRooms (planner rule placings) : let Y := hashed (Rooms.scheme planner rule placings).hashed (·.par.requests) (·.par.links) (fun _ => turns) (fun pp _ => (Rooms.named rule placings pp).extractor) (Rooms.from rule placings)
    Same Y (forRooms planner rule placings) ∧ Y.ServesAndHides 0 fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  ⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, hashed_servesAndHides (fun _ _ => ⟨rfl, rfl, rfl⟩) (Top.servesAndHides_forRooms planner rule placings)⟩
theorem servesAndHides_forAnyKeys (planner rule placings) : let Y := hashed (Any.scheme planner rule placings).hashed (·.par.requests) (·.par.links) (fun _ => turns) (fun pp _ => (Any.named rule placings pp).extractor) (Any.from rule placings)
    Same Y (forAnyKeys planner rule placings) ∧ Y.ServesAndHides 0 fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  ⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, hashed_servesAndHides (fun _ _ => ⟨rfl, rfl, rfl⟩) (Top.servesAndHides_forAnyKeys planner rule placings)⟩
theorem servesAndHides_forKits (planner) (rule : Keyed.SeveralKits.Rule copies) (placings) : let Y := hashed (Kits.scheme planner rule placings).hashed (·.par.requests) (·.par.links) (·.par.turns) (fun pp _ => (Kits.named rule placings pp).extractor) (Kits.from rule placings)
    Same Y (forKits planner rule placings) ∧ Y.ServesAndHides 0 fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 :=
  ⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, hashed_servesAndHides (fun _ _ => ⟨rfl, rfl, rfl⟩) (Top.servesAndHides_forKits planner rule placings)⟩
theorem servesAndHides_forSharedCommitments {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) (planner placings bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Shared.relation pp).showing (bit pp)) (kept pp)) :
    let Y := hashedByKey (Shared.scheme provider planner placings bit).hashed (·.par.turns) (fun pp _ => (Shared.named provider placings pp).extractor) (Shared.from provider placings)
    Same Y (forSharedCommitments provider planner placings bit) ∧ Y.ServesAndHides 0
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1 :=
  ⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩, hashedByKey_servesAndHides (fun _ _ => rfl) (Top.servesAndHides_forSharedCommitments provider planner placings bit even)⟩
end Steps
end KL.Arch
