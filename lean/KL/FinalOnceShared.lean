-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceShared.lean: rooms share their one-time programs, and so their keys. -/
import KL.FinalKeyed
import KL.FinalOnceSystem
import KL.OnceShare
noncomputable section
namespace KL.Final.Rooms.Once.Proof
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.FormedOnce)
theorem shared (i j b y) : ((rooms.setup i).kernel.halfAt b y).SameOnce ((rooms.setup j).kernel.halfAt b y) := by
  have a := (rooms.alike i).programs; have a' := (rooms.alike j).programs; have k := (rooms.alike i).matrices; have k' := (rooms.alike j).matrices
  have s : Guarded.Shares (rooms.setup i).kernel (rooms.setup j).kernel := Papers.shares ⟨a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm, a.2.2.trans a'.2.2.symm⟩ ⟨k.1.trans k'.1.symm, k.2.trans k'.2.symm⟩
    (Rooms.Proof.kernel_is _) (Rooms.Proof.kernel_is _) rfl fun g l _ => by cases g <;> cases l <;> rfl
  have unfed j : CommitKey.Unfed (rooms.files j).schedules := fun x m => List.lookup_eq_none_iff.2 fun q u => by
    simpa using fun e : x = q.1 => grants_unfed _ (Final.Keyed.Proof.granting _ (rooms.accepted j)) x m (e ▸ List.mem_map_of_mem u)
  have h : Tie.halfAt (rooms.files i).schedules b = Tie.halfAt (rooms.files j).schedules b := by cases b; exacts [a.1.trans a'.1.symm, a.2.1.trans a'.2.1.symm]
  have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) h; have texts := congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) h
  have draws l y : Draws (rooms.setup i).kernel.toGround (rooms.setup j).kernel.toGround (((Tie.halfAt (rooms.files i).schedules b).tries l).at y).moves := by
    have := s.draws b l y; rw [h]; cases b <;> cases l <;> exact fun {_ _ _ _} a => this.1 a
  cases b
  · exact ⟨sizes, texts, Eq.refl Word.point, congrArg (fun h : Half => h.data.leaves h.part) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
  · exact ⟨sizes, texts, Eq.refl Word.point, Final.Proof.unfed_eq (unfed _) (unfed _) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
include formed
theorem batch_eq (cs) (π : rooms.KeyedProof) : rooms.outer.batch cs π = (rooms.setup π.1.1.1).outer.batch cs ((π.1.1.2, π.1.2), π.2) := by
  let A := rooms.setup π.1.1.1; let S := A.kernel.tagged (rooms.files π.1.1.1).schedules.describe.length; let m : S.Mode := (π.1.1.2, π.1.2); let K := A.sealing.key m (π.2.1.take A.kernel.ownLength)
  have e := Guarded.packed_same (Final.Proof.checked (rooms.accepted 0)).1 (Final.Proof.checked (rooms.accepted π.1.1.1)).1 (formed.2 0).1.2.1 (formed.2 π.1.1.1).1.2.1 (shared rooms 0 π.1.1.1) A.kernel.ownLength (rooms.setup 0).onceFrame
  have := Rooms.Proof.once rooms (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch m) (O.layout fun _ => S.spun.batch m) ()
    (Paths.resolve P.toProtocol P.links (A.kernel.onceAtPacked A.kernel.ownLength π.2.1) cs π.2.2.1 π.2.2.2 >>= fun q => Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs q.1 q.2 : Check (Bytes × System.Outcome p128))) π.1.1.1
  simp only [Paths.Outer.batch, Paths.Outer.front, bind_assoc, Rooms.outer]
  erw [e.1, e.2, ← (formed.2 π.1.1.1).2]
  exact congrArg (fun x => _ >>= fun _ => _ >>= fun _ => x) this.symm
theorem sameOnce (i j b) : let A := (rooms.setup i).kernel.stack b; let B := (rooms.setup j).kernel.stack b; A.once.near = B.once.near ∧ A.bound = B.bound ∧ (A.once.near.isSome → A.onceRows = B.onceRows) :=
  (Guarded.keys_same (Final.Proof.checked (rooms.accepted i)).1 (Final.Proof.checked (rooms.accepted j)).1 (formed.2 i).1.2.1 (formed.2 j).1.2.1 (shared rooms i j) b).1
end KL.Final.Rooms.Once.Proof
