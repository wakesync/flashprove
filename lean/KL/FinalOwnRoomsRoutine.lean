-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnRoomsRoutine.lean: definitions and steps under 4 to 6 over rooms where each model has its own routine to fill the tables. -/
import KL.FinalOwnRooms
import KL.FinalRoomsInBatch
import KL.FinalRoomsCount
import KL.FinalToldPick
import KL.FinalWholeSeeded
import KL.GlueAdopt
noncomputable section
namespace KL.Final.Rooms
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve HashCore.F128
open scoped ENNReal Classical
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
/-- **A routine** for one safeguard and one model. Its one-time tables and index meet the rules there (the index as room 0's empty batch asks), and it owes nothing elsewhere. Batches are filled as by a staff. -/
structure Routine (staff : rooms.Staff) (safeguard : rooms.Safeguard) (weights : rooms.Weights) where
  tables : (rooms.setup 0).kernel.Witnesses
  meets : (rooms.setup 0).kernel.MeetsAt (staff.planned 0) (fun _ _ => False) tables (weights, safeguard)
  fill : List Bytes → rooms.Places → (rooms.setup 0).kernel.Secrets → Texts → Leaves (ZMod p128)
namespace Routine
variable {staff : rooms.Staff} {safeguard weights} (routine : Routine staff safeguard weights) (seat : List Token × List Token → rooms.Places) (budget : LinkBudget)
def troupe : Troupe p128 rooms.Room := { staff.troupe with W := routine.tables, tables := routine.fill }
end Routine
namespace Provider
variable (provider : rooms.Provider) {safeguard weights}
/-- The picked rooms fit at the routine's tables. -/
def PicksBy (routine : Routine provider.toStaff safeguard weights) : Prop := ∀ asked requests, provider.Admitted asked requests → let picked := provider.pick weights safeguard asked requests
  picked = asked ∨ routine.troupe.Fits (weights, safeguard) picked (requests.map fun member => withClass ((provider.score weights picked.1 member).getD 0) member)
def unruledBy (routine : Routine provider.toStaff safeguard weights) (budget : LinkBudget) : Service rooms.interface := routed (I := rooms.interfaceAsRun) (provider.route safeguard weights)
  ((Cards.Rooms.unruled routine.troupe provider.links provider.somePlaces (weights, safeguard) budget (weights, safeguard)).grading (Cards.Rooms.scores provider.troupe provider.firstClass weights))
/-- **The service with a routine**, and the one that first draws its routine. -/
def serviceBy (routine : Routine provider.toStaff safeguard weights) (budget : LinkBudget) : Service rooms.interface := (provider.unruledBy routine budget).underRule endRule
end Provider
namespace Proof
variable {staff : rooms.Staff} {s w} (routine : Routine staff s w)
theorem oneBranch (staff : rooms.Staff) : (rooms.setup 0).kernel.model.batch.rules.length = 1 := (List.length_map _).trans (parts ((sizes staff.accepted).2 0).2).1
def adopting : rooms.Staff := { staff with tables := routine.tables.adopt staff.tables (w, s), meets := Spun.adopt_meets (oneBranch staff) routine.meets staff.meets, fill := routine.fill }
theorem adopted : type_of% (staff.troupe.adopted (w, s) staff.links staff.somePlaces (2 ^ 26) routine.tables staff.tables routine.fill (w, s) (adopting routine).blank) := Troupe.adopted ..
theorem fits_adopting (y) : (adopting routine).troupe.Fits y = (if y = (w, s) then routine.troupe.Fits y else staff.troupe.Fits y) := by
  refine (Troupe.fits_eq (C := staff.troupe) (t := routine.fill) (v := staff.troupe.verdict) (Spun.adopt_load _ _ _ · y) (Spun.adopt_branch (oneBranch staff) routine.meets staff.meets y) _).trans ?_
  by_cases e : y = (w, s) <;> [erw [if_pos e, if_pos e]; erw [if_neg e, if_neg e]] <;> rfl
end Proof
section
variable (provider : rooms.Provider) {safeguard weights}
/-- **A routine serves as tables that meet the rules everywhere**, so all statements on this service hold of it; and a provider's own rule is a routine. -/
theorem routine_isTables (budget) : (∀ routine : Routine provider.toStaff safeguard weights, provider.PicksBy routine → ∃ tables : provider.Tables,
      provider.unruledBy routine budget = (provider.taking tables).unruled budget safeguard weights ∧ provider.serviceBy routine budget = (provider.taking tables).service budget safeguard weights) ∧
    ∃ routine : Routine provider.toStaff safeguard weights, provider.PicksBy routine ∧ provider.serviceBy routine budget = provider.service budget safeguard weights := by
  refine ⟨fun routine picks => ?_, ⟨provider.tables, (provider.meets.at _).less nofun, provider.fill⟩, fun i l h => (provider.picks _ _ i l h).2, ?_⟩; swap
  · have blind {I} (C : Troupe p128 I) (J first a b x) : Cards.Rooms.unruled C J first a budget x = Cards.Rooms.unruled C J first b budget x := rfl
    rw [service_eq, Provider.unruled, blind provider.troupe _ _ _ (weights, safeguard)]; rfl
  let T : provider.Tables := ⟨((Proof.adopting routine).tables, routine.fill), (Proof.adopting routine).meets, fun w s i l h => by
    have := Proof.fits_adopting routine (w, s); by_cases e : (w, s) = (weights, safeguard) <;> [erw [if_pos e] at this; erw [if_neg e] at this]
    · cases e; exact (picks i l h).imp_right (congrFun₂ this ..).mpr
    · exact (provider.picks w s i l h).2.imp_right (congrFun₂ this ..).mpr⟩
  have e : provider.unruledBy routine budget = (provider.taking T).unruled budget safeguard weights :=
    (congrArg (fun u : LinkingService _ _ => routed (I := rooms.interfaceAsRun) (provider.route safeguard weights) ((u.within budget).grading (Cards.Rooms.scores provider.troupe provider.firstClass weights))) (Proof.adopted routine).1 :)
  exact ⟨T, e, (congrArg (Service.underRule endRule) e).trans (service_eq ..).symm⟩
end
end KL.Final.Rooms
