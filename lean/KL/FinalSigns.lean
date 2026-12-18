-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSigns.lean: every routine serves with any lasting signs, which are witness of each batch. -/
import KL.FinalOwn
import KL.FinalOwnJudge
import KL.FinalOwnKitsRoutine
import KL.AnyKeysServe
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
theorem _root_.KL.Spun.MeetsAt.signed {p} [Big p] {S : Spun p} {H admits x} {W : S.Witnesses} (k : S.MeetsAt H admits W x) {leaves} (free : ∀ i ∈ leaves, i ∉ H.names S.toPair) (signs) : S.MeetsAt H admits (W.signed leaves signs) x :=
  ⟨k.1, fun string mode requests a => (k.2 string mode requests a).congr rfl rfl fun i n => if_neg (free i · n)⟩
/-- **One setup.** The new routine differs from the old at the signs' leaves of its batches alone. -/
theorem Routine.anySigns {setup : Setup} {plans safeguard weights} (routine : Routine setup plans safeguard weights) (signs) :
    ∃ other : Routine setup plans safeguard weights, other.tables = routine.tables.signed (plans.signs setup.schedules.pair) signs :=
  ⟨⟨_, routine.meets.signed (fun _ => Scrolls.signs_free) signs, routine.verdicts⟩, rfl⟩
/-- **A judge.** -/
theorem Judge.Routine.anySigns {judge : Judge} {plans safeguard weights} (routine : Judge.Routine judge plans safeguard weights) (signs) :
    ∃ other : Judge.Routine judge plans safeguard weights, other.tables = routine.tables.signed (plans.signs judge.schedules.pair) signs :=
  ⟨⟨_, routine.meets.signed (fun _ => Scrolls.signs_free) signs, routine.verdicts⟩, rfl⟩
namespace Rooms.Routine
variable {kinds} {rooms : Rooms kinds} {staff : rooms.Staff} {safeguard weights} (routine : Routine staff safeguard weights) (signs : List Bytes → rooms.Places → (rooms.setup 0).kernel.Secrets → Leaves (ZMod p128))
/-- The routine with these signs in the batches of each room. -/
noncomputable def signed : Routine staff safeguard weights := { routine with
  fill string places secrets texts := laySigns ((staff.plans places.1).signs (rooms.files places.1).schedules.pair) (signs string places secrets) (routine.troupe.best.tables string places secrets texts) }
/-- **Rooms.** The same batches fit, and each is proved with these signs. -/
theorem anySigns (secrets places requests) : ((routine.signed signs).troupe.Fits secrets places requests ↔ routine.troupe.Fits secrets places requests) ∧ (routine.troupe.Fits secrets places requests →
    ∀ string, (routine.signed signs).troupe.best.tables string places secrets (System.texts requests) = (routine.signed signs).fill string places secrets (System.texts requests)) :=
  ⟨.rfl, routine.troupe.signed (leaves := fun room => (staff.plans room).signs (rooms.files room).schedules.pair) (fun j _ m => (congrArg (·.toPair) (Proof.own staff j)).symm ▸ Scrolls.signs_free m) signs secrets places requests⟩
end Rooms.Routine
namespace Keys.Routine
variable {Name} {keys : Keys Name} {staff : keys.Staff} {safeguard weights} (routine : Routine staff safeguard weights) (signs : List Bytes → keys.Places → (keys.setup keys.base).kernel.Secrets → Leaves (ZMod p128))
noncomputable def signed : Routine staff safeguard weights := { routine with
  fill string places secrets texts := laySigns ((staff.plans places.1).signs (keys.files places.1).schedules.pair) (signs string places secrets) (routine.troupe.best.tables string places secrets texts) }
/-- **Keys**, as rooms. -/
theorem anySigns (secrets places requests) : ((routine.signed signs).troupe.Fits secrets places requests ↔ routine.troupe.Fits secrets places requests) ∧ (routine.troupe.Fits secrets places requests →
    ∀ string, (routine.signed signs).troupe.best.tables string places secrets (System.texts requests) = (routine.signed signs).fill string places secrets (System.texts requests)) :=
  ⟨.rfl, routine.troupe.signed (leaves := fun key => (staff.plans key).signs (keys.files key).schedules.pair) (fun j _ m => (congrArg (·.toPair) (Proof.own staff j)).symm ▸ Scrolls.signs_free m) signs secrets places requests⟩
end Keys.Routine
/-- **Kits.** Their signs may be equal or not. -/
theorem Beside.Routines.anySigns {J : Beside} {x : J.Secrets} (routines : Beside.Routines x) (fit : routines.Fit) (signs : ∀ _, _) : Beside.Routines.Fit (x := x) fun kit => (routines kit).signed (signs kit) := fit
end KL.Final
