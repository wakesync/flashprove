-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Ahead
import Proofs.JointSource.Slots
/-! The simulators of halls and courts can open slot by slot, as in KL/FinalBitsHalls and KL/FinalBitsCourtLater. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Cards HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference
open Compiler.Joint (Who who ownFace)

namespace HallBy
variable {G : FloorBy} {J : HallBy G} (standIn : J.Secrets)

theorem fewer_slots (s : Chair) (T made room) : ((s.stampedTroupe T made).room room).slots ≤ 2 ^ 24 := ((s.steady T).1.1.one.small.2 room).1.1.2
theorem lives_few : ∀ e m, (((J.fleet.sites standIn.held).life e).Q m).slots ≤ 2 ^ 24 :=
  Bits.Proof.fleetSlots _ _ fun i : Fin J.n => fewer_slots (J.seat i) (J.tables i) _

def seatsLaid : Bits.InTurns (seatsProgram standIn) (2 ^ 24) := Bits.joint _ (lives_few standIn) _ _
theorem seats_fit : Fits (seatsGood standIn).Ahead (tabled (seatsLaid standIn).opens) := by
  unfold seatsGood Afterwards.fleet seatsLaid
  exact .begun (.joint _)
theorem seats_both : LateSlots (seatsSimulator standIn) fun m _ c => m.2.map fun _ => (c, List.range c.length) :=
  LateSlots.kept ⟨_, seatsGood standIn, (seatsLaid standIn).sealed (Bits.joint_start ..), .sealed (seats_fit standIn)⟩

variable {n r} (K : Fin r → Star.Stock) (other : Fin n → Chair) (T : ∀ j, (other j).Tables) (u : Fin n → Stamps)

theorem nodes_few (j m) : (((other j).stampedNode (T j) (u j)).protocol m).slots ≤ 2 ^ 24 := fewer_slots _ (T j) (u j) m.1

theorem member_fits : ∀ w, ∃ g : Later.Good (memberOpening standIn other T u w) (passes J other w), Later.Apart g ∧
    Fits g.Ahead (tabled (Bits.member Unit (seatsLaid standIn) (nodes_few other T u) w).opens)
  | .first => ⟨.begun (seatsGood standIn), fun l σ τ r => ⟨r.1.2.2, fun _ => ⟨⟨r.1.1, r.1.2.1, rfl⟩, r.2⟩, fun y n => congrArg (List.findSome? · _) (funext fun e => (r.2.2 e).1.at' (List.forall_mem_map.2 fun m a b => n m a (Later.only_in b)))⟩,
      seats_fit standIn⟩
  | .board => ⟨.begun Later.board_good, fun _ _ _ r => by cases r; exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ _ _ _ => .none⟩
  | .other j => ⟨.begun (Later.program_good _ (Afterwards.both ((other j).stampedNode (T j) (u j)) fun r m =>
      ⟨Afterwards.seated _ (by exact fun _ => trivial) (few_slots _ (T j) (u j) m.1) _ r, fun _ => Afterwards.seated _ (by exact fun _ => trivial) (few_slots _ (T j) (u j) m.1) _ _⟩)),
    fun _ _ _ r => ⟨r.1, fun _ => ⟨rfl, r.2⟩, fun _ => r.2.1.at'⟩, .begun (Fits.program _ (small := nodes_few other T u j))⟩

theorem court_both : LateSlots (courtSimulator Unit K standIn other T u) fun m => passes J other (who m.1) m.2 := by
  choose each apart fits using member_fits standIn other T u
  exact LateSlots.kept ⟨courtOpening standIn K other T u, .begun (.all (fun i => each (who i)) fun i => apart (who i)),
    (Bits.court Unit (seatsLaid standIn) K (nodes_few other T u)).sealed (Bits.court_starts _ _ _ _ (Bits.joint_start ..)),
    .sealed (.begun (Fits.all (I := Compiler.Joint.anyFace J.seated.Published ℕ) fun i => fits (who i)))⟩

def wholeLaid : Bits.InTurns (wholeProgram standIn Unit K) (2 ^ 24) := Bits.court _ (seatsLaid standIn) K finZeroElim
theorem wholeLaid_starts (ω) : (programOn standIn Unit K ω).Always fun y => (wholeLaid standIn K).Ahead ∅ ∅ ∅ y.2.2 y.2.2 :=
  Bits.courtFrom_starts _ (seatsLaid standIn) K finZeroElim (Bits.jointFrom_starts _ (lives_few standIn) (J.fleet.firsts standIn.held) (J.star.files standIn.hands)) ω
end HallBy

namespace HallsBy
variable {G : FloorBy} {r} {J : HallsBy G r}
def pickedSlots (B : Shelf r) (u) (standIn : J.Secrets) : BySlot (M := (J.face Unit).Mode) (P := (J.face Unit).Published) (simulator Unit B u standIn) :=
  let g d := HallBy.wholeLaid (standIn d) (B.at (u d))
  have s := Bits.picked_starts g (draw := Compiler.Joint.firstDraw B.base G.draw) (ids := ids standIn B.base fun j => (B.base j).blank) (pick := J.pick)
    (a := fun d => HallBy.programOn (standIn d) Unit (B.at (u d))) fun d => HallBy.wholeLaid_starts (standIn d) (B.at (u d))
  (((Bits.chosen g _).sealed s).kept :)
def aheadSlots {ι} (N at' tags) (B : Shelf r) (standIn : J.Secrets) : BySlot (aheadSimulator (ι := ι) N at' tags B standIn) :=
  .ahead (I := J.face Unit) fun _ => pickedSlots B _ _
end HallsBy
end KL.Final
