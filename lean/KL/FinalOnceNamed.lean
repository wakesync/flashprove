-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceNamed.lean: KL/FinalKeyedNamed under keys for batch and one-time files. -/
import KL.OnceNamed
import KL.FinalKeyedNamed
import KL.FinalOnce
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.ByName FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
def PublicFiles.onceNaming (files : PublicFiles) : ByName.Naming files.onceBitCheck := files.outer.naming.underRule endRule
def Rooms.onceNaming {kinds} (rooms : Rooms kinds) : ByName.Naming rooms.onceBitCheck := rooms.outer.naming.underRule endRule
theorem Rooms.Once.Proof.ended_eq {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (cs) (π : rooms.KeyedProof) : rooms.outer.ended cs π = (rooms.setup π.1.1.1).outer.ended cs ((π.1.1.2, π.1.2), π.2) := by
  let A := rooms.setup π.1.1.1; let S := A.kernel.tagged (rooms.files π.1.1.1).schedules.describe.length; let m : S.Mode := (π.1.1.2, π.1.2); let K := A.sealing.key m (π.2.1.take A.kernel.ownLength)
  have e := Guarded.packed_same (Final.Proof.checked (rooms.accepted 0)).1 (Final.Proof.checked (rooms.accepted π.1.1.1)).1 (formed.2 0).1.2.1 (formed.2 π.1.1.1).1.2.1 (shared rooms 0 π.1.1.1) A.kernel.ownLength (rooms.setup 0).onceFrame
  have := Rooms.Proof.once rooms (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch m) (O.layout fun _ => S.spun.batch m) ()
    (Paths.resolve P.toProtocol P.links (A.kernel.onceAtPacked A.kernel.ownLength π.2.1) cs π.2.2.1 π.2.2.2 >>= fun q => Paths.Key.ended (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs q.1 q.2 : Check ((Bytes × System.Outcome p128) × Transcript))) π.1.1.1
  simp only [Paths.Outer.ended, Paths.Outer.front, bind_assoc, Rooms.outer]
  erw [e.1, e.2, ← (formed.2 π.1.1.1).2]
  exact congrArg (fun x => _ >>= fun _ => _ >>= fun _ => x) this.symm
theorem Once.Proof.name_at {J : Type} {f : J → Setup} (kin : Once.Proof.Kin f) {wide} (h) (π : Keyed.Proof.Brought f) : let X := (f π.1).outer
    let m := Guarded.underAll (fun m : Keyed.Proof.Seat f => (f m.1).kernel) (·.2) wide (f π.1).schedules.describe.length (fun m => (f m.1).indexFrame) (fun m => (f m.1).onceFrame) (Once.Proof.seat f π)
    (∀ c p o, Check.at h (m.client c p o π.2.2.2) = Check.at h (X.check false c p o π.2)) ∧ ∀ c, (m.name c π.2.2.2).evaluate h = (X.name c π.2).evaluate h ∧
      ∀ y slot, (m.unveil c π.2.2.2 y).evaluate h slot = (Check.at h (X.read c π.2 y)).bind (·.lookup slot) :=
  let ⟨_, K⟩ := kin.seats
  Guarded.underAll_name (S := fun m : Keyed.Proof.Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (f π.1).kernel.bareKinds id (fun m => kin.formed m.1) K h ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1 π.2.2.2.1 π.2.2.2.2
attribute [local irreducible] PublicFiles.outer Rooms.outer
namespace Once.Proof
open Keyed.Proof (Seat Brought Tested tested wider)
theorem ruled {Mode Tag W S V : Type} {modes : Modes (Mode × Tag) W S V} (X : Paths.Outer modes) {h} (k : endRule.on h = h) : let A := (X.bitCheck false).underRule endRule; let N := X.naming.underRule endRule
    (∀ c p o π, (A.check (c, N.brought π) p o π).evaluate h = (Check.at h (X.check false c p o π)).isSome) ∧ ∀ c π, (N.name c π).evaluate h = (X.name c π).evaluate h ∧
      ∀ y slot, (A.read c π y).evaluate h slot = ((Check.at h (X.read c π y)).bind (·.lookup slot)).map (π.1.1, ·) :=
  ⟨fun _ _ _ _ => (evaluate_underRule ..).trans (by rw [k]; exact (evaluate_bind ..).trans (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl)))),
    fun _ _ => ⟨(evaluate_underRule ..).trans (by rw [k]; rfl), fun _ slot => congrFun ((evaluate_underRule ..).trans ((congrArg (DeterministicOracleAlgorithm.evaluate · _) k).trans (evaluate_bind ..))) slot⟩⟩
theorem summedByName {q n : ℕ} : q * up (1 / 2 ^ 128) + n * ((0 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError +
    collisionErrorAt (10 + 1) (q + n * (0 + (asked + (1 + (42 * 35 + 2 ^ 32 * 34))))) + 1 / 2 ^ 250 ≤ keyedErrorForMany q n := by
  rw [Nat.cast_zero, zero_mul, zero_add]; exact (add_le_add_left (summed (by norm_num)) _).trans wider
end Once.Proof

namespace Rooms.Once
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.FormedOnce)
include formed
/-- Check, name and reading are those of the room that the proof names. -/
theorem Proof.inRoom {h} (k : endRule.on h = h) (π : rooms.KeyedProof) : let X := (rooms.setup π.1.1.1).outer; let own : X.Proof := ((π.1.1.2, π.1.2), π.2)
    (∀ c p o, (rooms.onceBitCheck.check (c, π.2.2.1.safeguardCommitment) p o π).evaluate h = (Check.at h (X.check false c p o own)).isSome ∧ (rooms.onceVerify c p o π).evaluate h = (Check.at h (X.check false c p o own)).isSome) ∧
    ∀ c, (rooms.onceNaming.name c π).evaluate h = (X.name c own).evaluate h ∧ ∀ y slot, (rooms.onceBitCheck.read c π y).evaluate h slot = ((Check.at h (X.read c own y)).bind (·.lookup slot)).map (π.1.1, ·) :=
  have r := Final.Once.Proof.ruled rooms.outer k
  have check c p o : Check.at h (rooms.outer.check false c p o π) = _ := congrArg (Check.at h <| · >>= _) (batch_eq rooms formed ..)
  ⟨fun c p o => ⟨(r.1 ..).trans (congrArg _ (check ..)), (evaluate_underRule ..).trans (by rw [k]; exact (evaluate_bind ..).trans (congrArg _ (check ..)))⟩,
    fun c => ⟨(r.2 ..).1.trans (congrArg (fun x : Check _ => (x.run >>= _).evaluate h) (ended_eq rooms formed ..)), fun y slot => ((r.2 ..).2 y slot).trans (congrArg (fun x => Option.map _ ((Check.at h (x >>= _)).bind _)) (batch_eq rooms formed ..))⟩⟩
end Rooms.Once
end KL.Final
