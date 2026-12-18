-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootWholeRooms.lean: statement 6 for rooms under a root. One twin serves all rooms. -/
import KL.FinalRootWhole
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Counted
open scoped ENNReal Classical
namespace Final.Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} {staff : rooms.Staff} (tie : rooms.Tied (staff.plans 0) false)
def Tied.only {base} (tie : rooms.Tied base false) : ∀ guard, Option (rooms.Tied base guard) | false => some tie | true => none
/-- What serves one index: a safeguard, a routine, the root's rows and the twin's tables. -/
structure Holding (weights : rooms.Weights) where
  safeguard : rooms.Safeguard
  routine : Routine staff safeguard weights
  hand : (staff.joined tie).bound.Hand (routine.tables, weights, safeguard)
variable {tie} (room : rooms.Room) (seat : List Token × List Token → rooms.Places) (budget : LinkBudget)
namespace Holding
variable {weights} (own : Holding tie weights)
def rider (_ : {g // g ∈ staff.ties tie.only}) : Ride.Rider ℕ staff.troupe.Secrets (staff.troupe.S.Both staff.troupe.H × Salts) := ((staff.joined tie).bound.wide.pull fun _ => ⟨_, own.hand⟩).rider
end Holding
variable (holdings : ∀ weights, Holding tie weights)
variable (tie)
namespace Twinned
open _root_.KL.Final.Rooms.Proof
variable {tie room seat budget} {weights} (own : Holding tie weights)
def held : ((adopting own.routine).joined tie).bound.Hand ((adopting own.routine).tables, weights, own.safeguard) := { own.hand with index := nofun }
variable (seats : staff.Seats seat)
theorem sameUnder {root} (all : ListsAll (rooms.setup room) root) {rows} {w w' : rooms.Weights} (a : OfTheRoot (rooms.setup room) root rows (w.at room)) (b : OfTheRoot (rooms.setup room) root rows (w'.at room)) : rooms.ValidOutput w = rooms.ValidOutput w' := by
  have k j : (rooms.setup j).ValidOutput (w.at j) = (rooms.setup j).ValidOutput (w'.at j) := Final.Twinned.sameValid <|
    (congrArg (fun L : Layout => L.branch w.1 = L.branch w'.1 ∧ L.at .weight w.1 w.1 = L.at .weight w'.1 w'.1) ((rooms.alike room).layout.trans (rooms.alike j).layout.symm)).mp (Final.Twinned.tensorsOfRoot all a b)
  unfold ValidOutput; simp only [k]
end Twinned
/-- Any safeguard and routine have a holding. -/
theorem holding_exists {weights safeguard} (routine : Routine staff safeguard weights) : ∃ own : Holding tie weights, (⟨_, own.routine⟩ : Σ safeguard, Routine staff safeguard weights) = ⟨_, routine⟩ :=
  let own := ((Proof.adopting routine).joined tie).hand (weights, safeguard); ⟨⟨safeguard, routine, { own with index := nofun }⟩, rfl⟩
end Final.Rooms
end KL
