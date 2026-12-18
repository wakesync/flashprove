-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Adding
import Proofs.Sites.Main
import Proofs.Under.Main

open scoped Proofs.Conditions

/-! One site with a framing is the node of its staff under other names. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Framing
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open Proofs.Witnesses (src)
open Proofs.Plans (tapesOf)
open FlashProve.Compiler (Kits.outset)

section troupe
open Batch
variable {I : Type} {C : KL.Troupe p128 I} {x : C.Secrets} {P : HolographicProtocol} {HP : HonestProvers P} {secrets : P.Secrets} (z : KL.Names C.Mode) (front front' : I → ℕ)
  (y : KL.Names ((C.named z).tagged front).Mode)
local notation "TWICE" => KL.Troupe.named (KL.Troupe.tagged (KL.Troupe.named C z) front) y

def twice (x : C.Secrets) : (TWICE).Secrets := byKernel% x

theorem matched_twice {tape link reel L} {μ : P.BatchLayout → (C.tagged front').Mode} {Good} (some : Nonempty P.BatchLayout) (first blank V)
    (same : ∀ m, P.Matches m ⟨(TWICE).firstAt (μ m), ((TWICE).later L first blank V (2 ^ 26)).links (μ m)⟩) (toils : ∀ i second, (C.room i).toils second 32) :
    let u : KL.Names C.S.Mode := ⟨y.bound, y.guardBound, y.frame, y.guardFrame, C.S.describe⟩
    Hands HP secrets (KL.Spun.named C.S u) C.H (C.W.named u) x (2 ^ 26) tape reel → LinkHands HP secrets (KL.Spun.named C.S u) C.H (C.W.named u) x (2 ^ 26) tape link L →
    (∀ drawn, TroupeBatches HP secrets (C.tagged front') x reel μ Good (tape drawn) none drawn) →
    (∀ drawn fresh, TroupeBatches HP secrets (C.tagged front') x reel μ Good (tape drawn) (.some (link fresh)) (C.S.renewBoth C.H drawn fresh)) →
    ∀ h (a : HP.Tape × Salts) (r : C.S.Both C.H × Salts), a.1 = tape r.1 → Writer.Near (2 ^ 26) a.2 r.2 → let side := ((TWICE).dressed first blank V (2 ^ 26)).toStrategies
    Serving (T := (TWICE).dressedTypes) HP secrets μ Good (twice z front y x) side h a.1 none ((HP.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h)) r ∧
      Renewing (T := (TWICE).dressedTypes) HP secrets μ Good (twice z front y x) side ((TWICE).later L first blank V (2 ^ 26)) h a.1 a.2 r := fun hands more runs runs' h a r drawn near =>
  troupe_matched (C := TWICE) (x := twice z front y x) (tape := tape) (link := link) (reel := reel) some same (fun i s => KL.Pair.toils_named y.bound y.guardBound (KL.Pair.toils_named z.bound z.guardBound (toils i s)))
    (byKernel% hands) (byKernel% more) (fun a => byKernel% (runs a)) (fun a b => byKernel% (runs' a b)) first blank V h a r drawn near

theorem starts_twice {L first first' blank blank' trees b h N write} {ν : Bool → FlashProve.Compiler.Kits.Master (KL.Slot p128 N)} {X : HP.Tape × Salts → C.S.Both C.H × Salts → Prop}
    (k : Coupled (fun a r => X (write a) (C.written N ν r)) (salted HP.sampleTape 32 h) ((C.node L first' blank' trees b).honest.sample.run (ruledHash h))) :
    let A := (TWICE).node L first blank trees b
    Coupled (fun a b => ∃ u r, X u r ∧ a = started HP secrets h u ∧ b = srcStarted A (twice z front y x) (ruledHash h) r)
      ((HP.startWith secrets write).run h) ((Kits.outset A (twice z front y x) ((TWICE).written N ν)).run (ruledHash h)) :=
  byKernel% (startWith_coupled (H := HP) (A := (TWICE).node L first blank trees b) (X := X) (f := write) (write := (TWICE).written N ν) (h := h) (secrets := secrets) (x := twice z front y x) (byKernel% k))
end troupe

open Batch Witnesses in
set_option maxHeartbeats 1000000 in
/-- Batch.staff_batches, where the tables are chosen before the tags are added. -/
theorem best_batches {files : ParsedVerifierDescription} [files.Faithful] {T : Tables files} {batches} {staff : files.rooms.Staff} (of : OfStaff staff.plans T batches staff)
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts)) (alone classes secrets)
    (ρ : Bool → RandomTape) (ρ' : Option (Bool → RandomTape)) (drawn)
    (c : ∀ s, Copies files.format (T.matrix secrets) (ρ'.getD ρ) s ((files.rooms.setup 0).kernel.at s) (staff.planned 0)
      (src secrets).1.1 (staff.tables.load s (src secrets)).2.1 drawn) :
    TroupeBatches (T.provers staff.plans alone classes).held secrets (staff.troupe.best.tagged files.rooms.fronts) (src secrets) Top.tapeOf (taggedPlaces files)
      (batches secrets ·.1) ρ ρ' drawn := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  rintro ⟨p, tag⟩ texts good t
  obtain ⟨requests, rfl⟩ := texts_onto texts
  have adm := admitted _ _ _ good
  have own := of.met secrets p requests good
  have met := met_tagged (C := staff.troupe.best) (fun i => (KL.Final.Keyed.Proof.roomsFree files.roomsFormed staff i).1) (KL.Final.Keyed.Proof.roomPlansFree staff)
    files.rooms.fronts tag (KL.Troupe.Fits.met (C := staff.troupe) ⟨_, own⟩)
  have accepted := accepted_of_rooms (files := files) staff.accepted
  obtain ⟨D, steers, -, ruled⟩ := tagged_facts accepted p.1 p.2 (R := staff.troupe.best.room p.1) (KL.Final.Rooms.Proof.room_eq files.rooms p.1)
    (m := files.placeEquiv p.1 p.2) .rfl (H := staff.troupe.best.plan p.1) (accepted.fit p.1) (Plans.ruled_of_meets staff.meets false) (files.rooms.fronts p.1) tag
  refine runs_troupe (C := staff.troupe.best.tagged files.rooms.fronts) (m := taggedPlaces files (p, tag)) (Φ := pointed (files.parameters p.1) (tag.1.drop 32)) (p := p.2) (x := src secrets)
    (Valid := files.iop.ValidOutput secrets.1) (verdictAt := files.iop.bitsAt p secrets.1 secrets.2 (KL.System.texts requests))
    (tables := T.batch p secrets (KL.System.texts requests)) D rfl steers
    (ready_of_steady (KL.Final.Seat.steadyBoth (C := staff.troupe.best) files.rooms.fronts (fun i => (KL.Final.Keyed.Proof.roomsFree files.roomsFormed staff i).1)
      (fun i => (KL.Final.Keyed.Proof.roomsFree files.roomsFormed staff i).2) (KL.Final.Rooms.Proof.steady staff).1).1 (by rw [one_div, ENNReal.inv_lt_one]; norm_num) p.1) requests (of.once secrets).branch ruled met t
    (fun text m => ?_) (not_valid_nil _ _) (fun slot lt => ?_) drawn c fun s => ?_
  · exact (valid_iff O adm _ text m).trans (KL.Final.Rooms.Proof.relation_iff staff _ p.1 _ _ _).symm
  · exact V.verdictAt (files.fillerFits (.inr staff.accepted)) p secrets.1 secrets.2 _ _ rfl rfl _ (files.placeEquiv_same p.1 p.2) _ adm.1 slot lt
  · erw [own.own s]
    refine .trans ?_ (congrArg₂ (Function.update · KL.guardWts ·) (of.batch p secrets _ s) ((of.once secrets).rows s)).symm
    exact (Function.update_eq_self_iff.2 (of.settled secrets p _ good s).rows.symm).symm

variable {S : CoService} {T : Tables S.verifierDescription} (s : Staffed S T) (v : Under.Variant S.verifierDescription) (classes : ClientRequest → List ℕ) (secrets : S.verifierDescription.iop.Secrets)
local notation "FILES" => CoService.verifierDescription S

abbrev framedSeat : KL.Final.Seat := .sealed (srcSite S s.staff) v.b

abbrev framedTroupe (b : (FILES).rooms.Seal) := ((s.staff.troupe.best.named ((FILES).rooms.names v.b)).tagged fun i => (v.b.batch i).length).named ((FILES).rooms.namesTagged b)

abbrev framedNode (b : (FILES).rooms.Seal) : FlashProve.Compiler.Star.Node ℕ := (framedTroupe s v b).node s.staff.links s.staff.someTagged s.staff.blank (2 ^ 26) (srcBudget S.bound)

abbrev framedAdder (b made) := roomsAdder v (A := framedNode s v b) (FILES).rooms.named b made

theorem framed_told : ((framedSeat s v).node s.tables).tells (src secrets) = s.told secrets := Proofs.Joint.told_named (C := s.staff.troupe.best) ..

theorem site_stands (b made) : Stands (v.provers (proversOf S T classes)) S.bound secrets
    (fun p l => S.proverDescription.Fits secrets p ((proversOf S T classes).scored secrets.1 l)) (S.proverDescription.Fits secrets) (src secrets) (framedAdder s v b made) (s.told secrets) :=
  have k := s.stands classes secrets v s.staff.blank b made
  ⟨rfl, fun _ _ _ => rfl, k.masked, k.widest, fun _ _ _ p l a => s.suits classes secrets v p l a, k.leak⟩

theorem framed_linked (b) (m : s.staff.tagged.Mode) : let C := framedTroupe s v b
    @Eq (FlashProve.Compiler.LinkedProtocol (FILES).rooms.Weights (FILES).rooms.Safeguard ℕ)
      ⟨C.firstAt m, (C.later s.staff.links s.staff.someTagged s.staff.blank (fun _ => True) (2 ^ 26)).links m⟩ (((FILES).rooms.modesUnder b).linked ((FILES).rooms.named m)) := by
  intro C
  let R := (FILES).rooms
  have k {S S' : KL.Spun p128} (e : S = S') {n z z' x x'} (v : z ≍ z') (u : x ≍ x') : KL.Spun.named (KL.Guarded.tagged (S.named z) n) x = KL.Spun.named (KL.Guarded.tagged (S'.named z') n) x' := by
    cases e; cases v; cases u; rfl
  let N : KL.Names ((R.setup m.1).Places × KL.Tag) := ⟨b.oneTime, b.safeguardOneTime, b.frame, b.safeguardFrame, (R.roomUnder b m.1).describe⟩
  have room : C.room m.1 = R.roomUnder b m.1 := k (KL.Final.Rooms.Proof.own s.staff m.1) (n := (v.b.batch m.1).length) (z := (R.setup m.1).names (v.b.at m.1)) (z' := (R.setup m.1).names (v.b.at m.1)) (x := N) (x' := N) .rfl .rfl
  have e := KL.Guarded.batch_congr room (m := m.2) (m' := m.2) .rfl
  exact (show _ = KL.Final.Rooms.Proof.linkedBy C.S ((C.room m.1).strings.batch m.2) ((C.room m.1).spun.batch m.2) from rfl).trans (congrArg₂ (KL.Final.Rooms.Proof.linkedBy _) e.1 e.2)

open Batch Witnesses in
theorem site_matched (h) {a} {r : s.staff.troupe.S.Both s.staff.troupe.H × Salts} (k : Drawn a r) :
    Matched (v.provers (proversOf S T classes)) secrets (S.proverDescription.Fits secrets) (src secrets) (framedAdder s v (v.bytes h) (v.made h)) h a r := by
  let y := (FILES).rooms.namesTagged (v.bytes h); let C := framedTroupe s v (v.bytes h)
  have under := KL.Final.Seat.named (C := s.staff.troupe.best) ((FILES).rooms.names v.b) (fun i => (v.b.batch i).length) (KL.Final.Keyed.Proof.roomsFree (FILES).roomsFormed s.staff)
  have steady := under.1 (KL.Final.Rooms.Proof.steady s.staff).1
  have accepted := accepted_of_rooms (files := FILES) s.staff.accepted
  have same (m : (v.direct h).held.BatchLayout) := (congrArg ((v.direct h).held.Matches m) (framed_linked s v (v.bytes h) (taggedPlaces (FILES) m))).mpr ((v.seals h m.1).held m.2)
  have A := (Under.staff_parts v (FILES).full_outputsAgree (FILES).full_verdictsAgree s.of S.proverDescription.admitted secrets s.staff.blank h).1
  have plans := s.of.plans
  have of : OfStaff s.staff.plans T S.proverDescription.Fits s.staff := plans ▸ s.of
  have c := copies_first accepted s.staff.meets of.once secrets
  unfold proversOf
  rw [← plans]
  have toils i u : (s.staff.troupe.best.room i).toils u 32 := by
    rw [show s.staff.troupe.best.room i = _ from KL.Final.Rooms.Proof.room_eq (FILES).rooms i]
    exact room_toils accepted i u
  have pts := v.points h (y := ⟨y.bound, y.guardBound, y.frame, y.guardFrame, ((FILES).rooms.setup 0).kernel.describe⟩) ⟨rfl, rfl⟩
  let H := ((v.provers (T.provers s.staff.plans S.alone classes)).direct (v.keys h)).held
  have runs (ρ ρ' drawn c) : TroupeBatches H secrets (s.staff.troupe.best.tagged (FILES).rooms.fronts) (src secrets) Top.tapeOf (taggedPlaces (FILES)) (S.proverDescription.Fits secrets ·.1) ρ ρ' drawn :=
    byKernel% (best_batches of S.proverDescription.admitted S.alone classes secrets ρ ρ' drawn c)
  have held := (matched_twice (C := s.staff.troupe.best) (x := src secrets) (secrets := secrets) (HP := H) (μ := taggedPlaces (FILES)) (Good := (S.proverDescription.Fits secrets ·.1)) (L := s.staff.links) (tape := tapesOf) (link := tapesOf) (reel := Top.tapeOf) ((FILES).rooms.names v.b) (fun i => (v.b.batch i).length) (FILES).rooms.fronts y
    ⟨((FILES).placementEquiv.symm s.staff.somePlaces, KL.someTag)⟩ s.staff.someTagged s.staff.blank (fun _ => True) same toils
    (have k := (hands accepted s.staff.meets of.once (enough_page _) S.alone classes secrets pts).held;
      ⟨byKernel% k.1, k.2, k.3, fun a s => have c := k.4 a s; ⟨byKernel% c.1, byKernel% c.2, byKernel% c.3, byKernel% c.4⟩, fun a s => have c := k.5 a s; ⟨byKernel% c.1, byKernel% c.2, byKernel% c.3, byKernel% c.4⟩⟩)
    (have k := (linkHands accepted s.staff.meets of.once (s.staff.accepted.2 0).1 (enough_page _) S.alone classes secrets pts).held;
      ⟨byKernel% k.1, k.2, fun a b s => have c := k.3 a b s; ⟨byKernel% c.1, byKernel% c.2, byKernel% c.3, byKernel% c.4⟩, fun a b s => have c := k.4 a b s; ⟨byKernel% c.1, byKernel% c.2, byKernel% c.3, byKernel% c.4⟩⟩)
    (fun drawn => runs _ none drawn (c drawn)) (fun drawn fresh => runs (tapesOf drawn) (some (tapesOf fresh)) _ fun u => (c fresh u).renew drawn) h a r k.1 k.2.1)
  let x := twice (C := s.staff.troupe.best) ((FILES).rooms.names v.b) (fun i => (v.b.batch i).length) y (src secrets)
  have met (m : (v.direct h).held.BatchLayout) t (g : S.proverDescription.Fits secrets m.1 t) := (under.2 (i := (taggedPlaces (FILES) m).1) (m := (taggedPlaces (FILES) m).2.1) (tag := m.2) (KL.Final.Keyed.Proof.roomPlansFree s.staff)
    (KL.Troupe.Fits.met (C := s.staff.troupe) ⟨_, of.met secrets m.1 (Serves.requestsFor t) (by rwa [Serves.texts_requestsFor])⟩))
  let blank := twice (C := s.staff.troupe.best) ((FILES).rooms.names v.b) (fun i => (v.b.batch i).length) y s.staff.blank
  let first : C.Mode := s.staff.someTagged
  let named : C.Mode ≃ (FILES).rooms.Places × KL.Tag := (FILES).rooms.named
  let r' : C.S.Both C.H × Salts := byKernel% r
  have met' (m : (v.direct h).held.BatchLayout) t (g : S.proverDescription.Fits secrets m.1 t) : C.Met x (Keyed.heldModes (T := C.dressedTypes) (P := v.direct h) named (FILES).placementEquiv m) (Serves.requestsFor t) :=
    have e := (KL.Troupe.same_named (C := (s.staff.troupe.best.named ((FILES).rooms.names v.b)).tagged fun i => (v.b.batch i).length) y).1
    byKernel% ((congrArg (fun f => f x (Keyed.heldModes (T := C.dressedTypes) (P := v.direct h) named (FILES).placementEquiv m) (Serves.requestsFor t)) (show C.Met = byKernel% ((s.staff.troupe.best.named ((FILES).rooms.names v.b)).tagged fun i => (v.b.batch i).length).Met from byKernel% e)).mpr
      (byKernel% (met m t g)))
  have agrees : Serves.Agrees (P := (v.direct h).held) (T := C.dressedTypes) secrets (Keyed.heldModes named (FILES).placementEquiv) (fun m => S.proverDescription.Fits secrets m.1)
      (C.dressed first blank (fun _ => True) (2 ^ 26)) (C.later s.staff.links first blank (fun _ => True) (2 ^ 26)) x (C.right x) (C.Met x) :=
    ⟨byKernel% same, A.some, byKernel% A.few, met', byKernel% A.valid⟩
  have full : FlashProve.Compiler.Salts.Full a.2 32 := k.salts ▸ k.2.2.1
  have one := steady.1.named y
  have two := steady.2.namedLink y
  have z := troupe_keyed (P := v.iop) (HP := v.provers (T.provers s.staff.plans S.alone classes)) (secrets := secrets) (C := C) (x := x) (Good := S.proverDescription.Fits secrets) (named := named)
    (X := (FILES).rooms.sealingUnder (v.bytes h)) (N := (FILES).rooms.indexingUnder (v.bytes h)) (μ := (FILES).placementEquiv)
    (L := s.staff.links) (first := first) (blank := blank) (budget := srcBudget S.bound) (h := h) (K := fun room => (s.staff.plans room).links ((FILES).rooms.files room).schedules.pair) (w := 2 ^ 24) (b := 2 ^ 51) (k := 2 ^ 24) (g := 1 / 2 ^ 381) (ε := 1 / 2 ^ 180) (v.pasting_rooms h) (byKernel% (v.sealed_rooms h accepted)) (byKernel% (And.intro one two)) (byKernel% agrees) (a := a) (r := r') full (byKernel% (k.mem (ruledHash h))) (byKernel% held)
  exact byKernel% z

/-- Staffed.starts, for this node. -/
theorem site_starts (b h) {N shared} {ν : Bool → FlashProve.Compiler.Kits.Master (KL.Slot p128 N)}
    (k : ∀ g, Shares (S.verifierDescription.format g).symbols (shared g) (ν g)) : let H := v.provers (proversOf S T classes)
    Coupled (fun a y => ∃ d, ∃ r : s.staff.troupe.S.Both s.staff.troupe.H × Salts, Drawn d r ∧ a = started H secrets h d ∧ y = srcStarted (framedNode s v b) (src secrets) (ruledHash h) r)
      ((H.startWith secrets (withShared S.offline S.verifierDescription.format shared)).run h)
      ((Kits.outset (framedNode s v b) (src secrets) ((framedTroupe s v b).written N ν)).run (ruledHash h)) := by
  have sizes := sized S s.of.plans
  have drawn : Coupled (fun a (r : s.staff.troupe.S.Both s.staff.troupe.H × Salts) => Drawn a r) (salted (proversOf S T classes).sampleTape 32 h)
      ((s.staff.troupe.best.node s.staff.links s.staff.somePlaces s.staff.blank (2 ^ 26) (srcBudget S.bound)).honest.sample.run (ruledHash h)) := by
    unfold proversOf
    rw [← s.of.plans]
    exact drawn_of (Writer.salted_near (R := fun ρ r => ρ = tapesOf r) (tape' := FlashProve.Compiler.CodeToy.uniform _)
      (.of_map_left tapesOf ((Plans.run_sampleTape T _ S.alone classes h).trans (congrArg _ (Plans.run_uniform _ _).symm)) fun _ _ => rfl) le_rfl 32)
  exact byKernel% (starts_twice (C := s.staff.troupe.best) (x := src secrets) (secrets := secrets) (HP := v.provers (proversOf S T classes)) (first := s.staff.someTagged) (blank := s.staff.blank) (first' := s.staff.somePlaces) (blank' := s.staff.blank)
    ((FILES).rooms.names v.b) (fun i => (v.b.batch i).length) ((FILES).rooms.namesTagged b) (X := fun d r => Drawn d r) (write := withShared S.offline S.verifierDescription.format shared)
    (drawn.mono fun _ _ _ _ d => d.written (C := s.staff.troupe.best) ⟨sizes.1, sizes.2, sizes.3⟩ k))

end Proofs.Framing
