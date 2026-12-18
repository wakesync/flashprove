-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsRoom.lean: one kit's provider at its one-time indexes: releases, coins, first slot and service. After KL/OnceSchemeRooms. -/
import KL.KeyedOnceKitsBeside
import KL.OnceSchemeRooms
import KL.KeyedKitsTaggedServes
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
theorem names_eq {kinds} (rooms : Final.Rooms kinds) (made : Stamps) : rooms.namesTagged (rooms.stamped rooms.own made) = rooms.namesAt made := by
  have own (files : PublicFiles) (a b c d m) : (files.kernel.under (files.names { files.own with frame := a, safeguardFrame := b, oneTime := c, safeguardOneTime := d }) files.schedules.describe.length).describe m = files.taggedKernel.describe m := by
    obtain ⟨_, _, _ | _⟩ := files <;> rfl
  unfold Final.Rooms.namesTagged Final.Rooms.namesAt
  congr 1
  exact funext fun m => own (rooms.setup m.1) ..
variable {J : Final.Beside} (rule : Rule J) (kit : Fin (J.last + 1))
theorem namedReleased (N w s r h) : let staff := (J.site kit).provider.toStaff
    let made := ((Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) N).release staff.someTagged (w.1 kit, s.1 kit) r).evaluate h; let one := made.2.headD CodeToy.Argument.noFiles
    (made.1, one.weights) = ((rule.namedAt kit N).releaseModel w r).evaluate h ∧ (one.safeguardCommitment, one.safeguardWeights) = ((rule.namedAt kit N).releaseSafeguard w s r).evaluate h :=
  let staff := (J.site kit).provider.toStaff; let C := staff.tagged.named N
  released_ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (first := staff.someTagged)
    (honest := fun w s => Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) N) (secrets := fun w (s : Safeguards J) => (w.1 kit, s.1 kit)) (model := fun w => Once.modelProver C.S C.H { rule.model w kit with } (w.1 kit))
    (part := (C.firstAt staff.someTagged).safeguard.get rfl) (has := rfl) (later := fun w s => Cards.Rooms.renewalsUnder (rule.routines w s kit).tagged staff.links staff.someTagged (w.1 kit, s.1 kit) N)
    (sample := withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) Nat.one_pos (fun w s r => (congrArg (fun t : Witness ((J.sets kit).setup 0).kernel.model => Once.modelProver C.S C.H { t with } (w.1 kit) r) (rule.weightsAlone w s kit) :)) w s r h
theorem namedCoins (N w s r h) : let staff := (J.site kit).provider.toStaff; let P := (staff.tagged.named N).firstAt staff.someTagged; let own := rule.namedAt kit N
    ((own.releaseModel w r).evaluate h).1 = (P.model.commit P.randomString (w.1 kit) (own.modelCoins w r)).evaluate h ∧
    ((own.releaseSafeguard w s r).evaluate h).1 = ((P.safeguard.get rfl).commit P.randomString (s.1 kit) (own.safeguardCoins w s r)).evaluate h :=
  let staff := (J.site kit).provider.toStaff; let C := staff.tagged.named N
  Proof.committed (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (first := staff.someTagged)
    (honest := fun w s => Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) N) (secrets := fun w (s : Safeguards J) => (w.1 kit, s.1 kit)) (model := fun w => Once.modelProver C.S C.H { rule.model w kit with } (w.1 kit))
    (part := (C.firstAt staff.someTagged).safeguard.get rfl) (has := rfl) (later := fun w s => Cards.Rooms.renewalsUnder (rule.routines w s kit).tagged staff.links staff.someTagged (w.1 kit, s.1 kit) N)
    (sample := withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) w s r h
theorem namedFirst (N) : FirstSlot (rule.namedAt kit N) := 
  let staff := (J.site kit).provider.toStaff; let C := staff.tagged.named N
  firstSlot_ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (first := staff.someTagged)
    (honest := fun w s => Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) N) (secrets := fun w (s : Safeguards J) => (w.1 kit, s.1 kit)) (model := fun w => Once.modelProver C.S C.H { rule.model w kit with } (w.1 kit))
    (part := (C.firstAt staff.someTagged).safeguard.get rfl) (has := rfl) (later := fun w s => Cards.Rooms.renewalsUnder (rule.routines w s kit).tagged staff.links staff.someTagged (w.1 kit, s.1 kit) N)
    (sample := withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) fun _ _ _ _ => rfl
variable (made : Stamps)
theorem onceAt_eq : rule.onceAt kit made = rule.namedAt kit ((J.sets kit).namesAt made) := congrArg (rule.namedAt kit) (names_eq _ made)
set_option maxHeartbeats 1600000 in
/-- The coins open the digests. -/
theorem onceCoins (w s r h) : let own := rule.onceAt kit made; let M := Indexed.Rooms.modes (J.sets kit)
    ((own.releaseModel w r).evaluate h).1 = (M.model.commit M.randomString (w.1 kit) (own.modelCoins w r)).evaluate h ∧
    ((own.releaseSafeguard w s r).evaluate h).1 = (((J.sets kit).setup 0).safeguardPart.commit M.randomString (s.1 kit) (own.safeguardCoins w s r)).evaluate h := by
  revert r; rw [onceAt_eq]; intro r
  let rooms := J.sets kit; let S := (rooms.setup 0).kernel; let P := rule.namedAt kit (rooms.namesAt made); let M := S.modesAt (rooms.stampedNames made) (rooms.fronts 0)
  have k : ((P.releaseModel w r).evaluate h).1 = (M.model.commit M.randomString (w.1 kit) (P.modelCoins w r)).evaluate h ∧
      ((P.releaseSafeguard w s r).evaluate h).1 = ((Once.partAt S (rooms.stampedNames made) (rooms.fronts 0)).commit M.randomString (s.1 kit) (P.safeguardCoins w s r)).evaluate h := namedCoins rule kit _ w s r h
  have e := Once.Proof.heldParts (x := S.ownNames) (n := rooms.fronts 0) made
  exact ⟨k.1.trans (congrArg _ (Once.Proof.commit_eq e.1 (HEq.refl (P.modelCoins w r)))), k.2.trans (congrArg _ (Once.Proof.commit_eq e.2 (HEq.refl (P.safeguardCoins w s r))))⟩
theorem onceFirst : FirstSlot (rule.onceAt kit made) := namedFirst rule kit _
/-- With a budget it is the service of the adopting staff. -/
theorem onceWithin (w s budget) : ((rule.onceAt kit made).service w s).within budget = (Final.Rooms.Proof.adopting (rule.routines w s kit)).bareAt budget made (w.1 kit, s.1 kit) := by
  rw [onceAt_eq]; exact Eq.trans (by rfl) (Final.Rooms.Once.At.adopted (rule.routines w s kit) made)
/-- All are served where the one-time indexes are held. -/
theorem onceServes [Lifetime] (formed : (J.sets kit).FormedOnce) (w s budget count) : let rooms := J.sets kit; let D := rooms.outer.direct made
    HoldsInEveryRun ((((rule.onceAt kit made).service w s).within budget).underRule endRule) (limits ((Final.Rooms.Proof.adopting (rule.routines w s kit)).tagged.Fits (w.1 kit, s.1 kit)) count) fun hash =>
      Serves (Paths.held (Indexed.Rooms.modes rooms) D) (Paths.Direct.part (D true) (rooms.setup 0).safeguardPart) (fun m w => (rooms.setup m.1).ValidOutput (w.at m.1))
        (fun m w s => (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) budget (w.1 kit) (s.1 kit) (endRule.on hash) := by
  intro rooms D; rw [onceWithin]
  exact Once.Rooms.Proof.serves formed made _ count (fun _ _ _ v => v) fun _ _ _ _ v => v
end KL.Keyed.Beside
