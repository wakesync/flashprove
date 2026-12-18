-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Joint.Behind
import Proofs.Joint.Switch
import Proofs.JointSource.Court
import Proofs.Judges.Asks
import Proofs.Under.Names

/-! What seats, halls and courts add to their files. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover
open KL.Final (Chair HallBy HallsBy FloorBy)
open VerifiableInference (Recast leakOfAll)
open FlashProve.Compiler.Joint (who Who courtFace anyFace)

variable {Mode' B M B' : Type}

theorem Fine.mono {X : Adds Mode' B M B'} {a b} (k : Fine X a) (le : a ≤ b) : Fine X b :=
  ⟨k.plain, ⟨fun _ _ => VerifiableInference.ManyProofsKit.qb_mono le (k.asks.1 ..), k.asks.2⟩, k.blind⟩

theorem Fine.all {n} {T U : Fin n → Type} {X : ∀ i, Adds (T i) B (U i) B'} {a} (k : ∀ i, Fine (X i) a) :
    Fine (Recast.all (I := FlashProve.Compiler.Joint.ownFace Unit B ℕ) X newPart) (n * a) :=
  ⟨⟨rfl, fun z m => (k m.1).plain.packages (z _) m.2, fun z m => (k m.1).plain.idle (z _) m.2⟩,
    Recast.Asks.all (I := FlashProve.Compiler.Joint.ownFace Unit B ℕ) fun i => (k i).asks, fun z m => (k m.1).blind (z _) m.2⟩

theorem Fine.beside {X : Adds Mode' B M B'} {a} (k : Fine X a) (Y) : Fine (X.beside Y) a :=
  ⟨⟨k.plain.part, k.plain.packages, k.plain.idle⟩, ⟨fun c p => k.asks.1 c p.1, k.asks.2⟩, k.blind⟩

theorem Fine.showing {X : Adds Mode' B M B'} {a} (k : Fine X a) {C C'} (read : C → B) (write : B' → C') : Fine (X.showing read write) a :=
  ⟨⟨k.plain.part, k.plain.packages, k.plain.idle⟩, ⟨fun c _ => k.asks.1 c _, k.asks.2⟩, k.blind⟩

theorem Fine.chosen {ι : Type} [DecidableEq ι] {T U P : ι → Type} {X : ∀ i, Adds (T i) (P i) (U i) (P i)} {a} (k : ∀ i, Fine (X i) a) (other) :
    Fine (Recast.chosen (I := FlashProve.Compiler.Ride.Linked Unit ℕ) X other newPart) a :=
  ⟨⟨rfl, fun z m => (k m.1).plain.packages (z _) m.2, fun z m => (k m.1).plain.idle (z _) m.2⟩,
    Recast.Asks.chosen (I := FlashProve.Compiler.Ride.Linked Unit ℕ) fun i => (k i).asks, fun z m => (k m.1).blind (z _) m.2⟩

theorem plain_sealing {Mode T W G V : Type} {modes : FlashProve.Compiler.Modes (Mode × KL.Tag) W G V} (X : KL.Paths.Sealing modes) (N named) :
    Plain (Mode' := Option T) (B := List SrcFiles) ((X.recast N named ℕ).withLinks (List SrcFiles)) := by
  refine ⟨funext fun | none | some (.inl _) | some (.inr _) => rfl, ?_, fun | _, none, _ | _, some _, _ => rfl⟩
  rintro k (_ | m) (_ | f | f) h <;> try rfl
  simp only [Recast.withLinks, KL.Paths.Sealing.recast, Src.evaluate_bind, Src.evaluate_pure]
  exact funext fun | none | some _ => rfl

set_option maxHeartbeats 1000000 in
/-- What a seat adds to its batches, under the tags of its one-time indexes. -/
def seatAdds : (s : Chair) → KL.Stamps → type_of% s.adding
  | .sealed s b, made => (s.rooms.addingUnder (s.rooms.stamped b made)).withLinks _
  | .judge j _ _ _ y, made => let x := y.stamped j made; let n := y.batch.length
    (((j.kernel.sealingAt x n y.indexFrame).recast (j.kernel.indexingAt x n y.indexFrame ()) KL.Final.Seat.judgeNamed ℕ).withLinks _).renamed
      (Option.map fun _ => ()) (Option.map fun _ => ⟨(), ()⟩) fun | none | some _ => rfl

/-- The program that adds the openings to a seat's first proofs. -/
def seatMore : Chair → KL.Stamps → Keyed.More
  | .sealed s b => Under.roomsMore s.rooms b
  | .judge j _ _ _ y => Keyed.pasting (y.outer j) j.kernel.hasIndex

theorem seat_back (s : Chair) (made) : (seatAdds s made).back = Option.map fun m => ⟨m.1, m.2.1⟩ := by cases s <;> exact funext fun | none | some _ => rfl

theorem seat_shows (s : Chair) (made p k) : (seatAdds s made).shows p k = p := by cases s <;> rfl

theorem seat_mode (s : Chair) (made k) (m : s.Places) : ∃ tag, (seatAdds s made).mode k (some m) = some ⟨m.1, m.2, tag⟩ ∧ (seatAdds s made).mode k none = none := by
  cases s <;> exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem more_few {s : Chair} (formed : s.FormedOnce) (made c f) : (seatMore s made c f).asExperimentStep.QueryBound (2 ^ 49) := by
  obtain ⟨s, y⟩ | ⟨j, P, b, r, y⟩ := s <;> refine FlashProve.Compiler.Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ?_
  exacts [(KL.Final.Rooms.cheapUnder formed _).2 .., have c := KL.Says.Judging.checked j.accepted; (KL.Spun.cheapOnce (y.names j) y.batch.length y.indexFrame y.onceFrame formed.2.1 c.1.passes c.2.1).2 ..]

set_option maxHeartbeats 1000000 in
open KL.Final in
theorem seat_fine {s : Chair} (formed : s.FormedOnce) (made) : Fine (Mode' := Option s.Tagged) (B := List SrcFiles) (seatAdds s made) (2 ^ 53) := by
  have more {I M P F} {R : Recast I M P F} {a b} (k : R.Asks a b) (le : a ≤ 2 ^ 53) : R.Asks (2 ^ 53) b := ⟨fun c p => VerifiableInference.ManyProofsKit.qb_mono le (k.1 c p), k.2⟩
  obtain ⟨s, y⟩ | ⟨j, P, b, r, y⟩ := s
  · exact ⟨plain_sealing .., (more (Rooms.Keyed.Proof.addsAll _ formed.1) (by norm_num)).withLinks _, (Keyed.Proof.blindRoomsUnder formed.1 _).withLinks _⟩
  let x := y.stamped j made; let n := y.batch.length
  let R := (j.kernel.sealingAt x n y.indexFrame).recast (j.kernel.indexingAt x n y.indexFrame ()) Seat.judgeNamed ℕ
  have c := Judges.Framed.few formed x n y.indexFrame
  have k : R.Asks (2 ^ 53) (5 * 2 ^ 47 + 4) := ⟨c.1, fun z m => c.2 z _⟩
  have u : Keyed.Proof.Blind R := fun _ _ _ => Keyed.Proof.blind_then (Keyed.Proof.blind_then (Judges.Framed.pasteAsks formed ..))
  have p := plain_sealing (j.kernel.sealingAt x n y.indexFrame) (j.kernel.indexingAt x n y.indexFrame ()) Seat.judgeNamed
  exact ⟨⟨p.part, p.packages, p.idle⟩, ⟨(k.withLinks _).1, (k.withLinks _).2⟩, u.withLinks _⟩

/-- What a seat tells doesn't depend on the tag. -/
theorem seat_tags (s : KL.Final.Seat) (T x) (b : VerifiableInference.Batch (Option s.Tagged)) :
    (s.taggedNode T).tells x b = (s.node T).tells x ⟨b.mode.map fun m => ⟨m.1, m.2.1⟩, b.members⟩ := by
  obtain ⟨_ | m, l⟩ := b; · rfl
  cases s <;> rfl

theorem told_named {I : Type} {C : KL.Troupe HashCore.F128.p128 I} (N) (L first blank trees budget x) : ((C.named N).node L first blank trees budget).tells x = (C.node L first blank trees budget).tells x := by
  have k (C : KL.Troupe HashCore.F128.p128 I) (first a x u) : PMF.pure ((C.node L first a trees budget).tells x u) = VerifiableInference.leakWithLinks (C.tells x) u :=
    (congrFun (FlashProve.Compiler.Star.Node.leak_eq ..) u).symm
  funext b
  have e := (k (C.named N) first blank x b).trans ((congrArg (fun t => VerifiableInference.leakWithLinks (t x) b) (KL.Troupe.same_named N).2).trans (k C first blank x b).symm)
  exact (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)

/-- Nor on the tags of the one-time indexes. -/
theorem stamped_tells (s : Chair) (T made x) : (s.stampedNode T made).tells (s.hold T made x) = (s.taggedNode T).tells x := told_named ..

theorem seat_keeps (s : Chair) (T x made) : Keeps (Mode' := Option s.Tagged) (B := List SrcFiles) (seatAdds s made) (s.takes T x) ((s.node T).tells x) (s.takesTagged T x) ((s.taggedNode T).tells x) := by
  refine ⟨fun k => fun | none => fun l y => ?_ | some m => fun l y => ?_, fun k ⟨m, l⟩ => (seat_tags s.seat ..).trans ?_⟩
  · exact (congrArg (Option.elim · (l = []) _) (seat_mode s made k s.first).choose_spec.2).mpr y
  · exact (congrArg (Option.elim · (l = []) _) (seat_mode s made k m).choose_spec.1).mpr y
  · cases m
    exacts [by rw [(seat_mode s made k s.first).choose_spec.2]; rfl, by rw [(seat_mode s made k _).choose_spec.1]; rfl]

section court
variable {n : ℕ} {A O : Fin n → Type} {F : Type} [Inhabited F] (X : Adds Mode' F M F)
  (R : ∀ j, Adds (Option (A j)) (List SrcFiles) (Option (O j)) (List SrcFiles)) (Note : Type)

def memberAdds : ∀ w : Who n, Adds (w.Turn Mode' Note A) (F ⊕ List SrcFiles) (w.Turn M Note O) (F ⊕ List SrcFiles)
  | .first => X.showing (Sum.elim id default) .inl
  | .board => ⟨Unit, fun _ _ => pure (), fun p _ => p, fun _ => id, id, fun _ _ => rfl, fun _ _ _ => pure (none, id), newPart⟩
  | .other j => (R j).showing (Sum.elim default id) .inr

def courtAdds (r : ℕ) : Adds (courtFace Mode' Note A F ℕ r).Mode (courtFace Mode' Note A F ℕ r).Published
    (courtFace M Note O F ℕ r).Mode (courtFace M Note O F ℕ r).Published :=
  (Recast.all (I := anyFace F ℕ) (fun i => memberAdds X R Note (who i)) newPart).beside _

variable {X R}
theorem Fine.court {a} (k : Fine X a) (k' : ∀ j, Fine (R j) a) (r) : Fine (courtAdds X R Note r) ((n + 2) * a) :=
  have each : ∀ w, Fine (memberAdds X R Note w) a := fun
    | .first => k.showing .. | .other j => (k' j).showing ..
    | .board => ⟨⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩, fun _ _ _ => trivial⟩
  (Fine.all fun i => each (who i)).beside _

theorem Keeps.court {t u t' u'} (k : Keeps X t u t' u') {v w v' w'} (k' : ∀ j, Keeps (R j) (v j) (w j) (v' j) (w' j)) (r) :
    Keeps (courtAdds X R Note r) (fun m => (who m.1).admits t v m.2) (leakOfAll fun i => (who i).told u (none, none) w)
      (fun m => (who m.1).admits t' v' m.2) (leakOfAll fun i => (who i).told u' (none, none) w') :=
  have each : ∀ y : Who n, Keeps (memberAdds X R Note y) (y.admits t v) (y.told u (none, none) w) (y.admits t' v') (y.told u' (none, none) w') := fun
    | .first => ⟨k.takes, k.tells⟩ | .other j => ⟨(k' j).takes, (k' j).tells⟩ | .board => ⟨fun _ _ _ => id, fun _ _ => rfl⟩
  ⟨fun z m => (each _).takes (z _) m.2, fun z b => (each _).tells (z _) ⟨b.mode.2, b.members⟩⟩
end court

section hall
variable {G : FloorBy} (J : HallBy G)

abbrev Places : Type := Σ i, Option (J.seat i).Places

def hallAdds : Adds J.seated.Mode J.seated.Published (Places J) J.seated.Published :=
  (Recast.all (I := FlashProve.Compiler.Ride.Linked Unit ℕ) (fun i => seatAdds (J.seat i) (J.marks i)) newPart).beside _

theorem hall_fine (formed : ∀ i, (J.seat i).FormedOnce) (few : J.n ≤ 16) : Fine (hallAdds J) (2 ^ 57) :=
  ((Fine.all fun i => seat_fine (formed i) _).beside _).mono (by omega)

theorem hall_back : (hallAdds J).back = fun m => ⟨m.1, m.2.map fun z => ⟨z.1, z.2.1⟩⟩ := funext fun m => congrArg (Sigma.mk m.1) (congrFun (seat_back ..) m.2)

theorem hall_shows (p k) : (hallAdds J).shows p k = p := Prod.ext (funext fun i => Prod.ext rfl (seat_shows ..)) rfl

variable {J} (x : J.Secrets)
abbrev plainTakes (m : Places J) := (J.seat m.1).takes (J.tables _) (x.own _) m.2
abbrev plainTells : VerifiableInference.Batch (Places J) → Told := leakOfAll fun i => ((J.seat i).node (J.tables i)).tells (x.own i)

abbrev taggedTells : VerifiableInference.Batch J.seated.Mode → Told := leakOfAll fun i => ((J.seat i).taggedNode (J.tables i)).tells (x.own i)

theorem hall_tells : HallBy.tells x = taggedTells x := congrArg leakOfAll (funext fun _ => stamped_tells ..)

theorem hall_keeps : Keeps (hallAdds J) (plainTakes x) (plainTells x) (HallBy.takes x) (taggedTells x) :=
  ⟨fun z m => (seat_keeps ..).takes (z _) m.2, fun z b => (seat_keeps ..).tells (z _) ⟨b.mode.2, b.members⟩⟩
end hall

end Proofs.Joint
