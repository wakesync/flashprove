-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.Site
import Proofs.Joint.JudgeSeat

open scoped Proofs.Conditions

/-! Every server is a seat: a sealed kit or a judge. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy)
open VerifiableInference (RandomizedOracleAlgorithm)
open Proofs.Witnesses (src)

variable {n : ℕ} (V : Installation n) (c : Fin (V.coServices.last + 1))

section
variable (k : Fin V.coServices.count) (s : Staffed (V.coServices.member k) (V.coServices.tables c k))

set_option maxHeartbeats 2000000 in
theorem site_tieable : Tieable V c k (.sealed (srcSite _ s.staff) (Under.Variant.framed (files := (V.coServices.member k).verifierDescription) (V.labelling k)).b) (ownTables s) fun y => src (y.coServices.own k) := fun E σ κ => by
  let v := Under.Variant.framed (files := (V.coServices.member k).verifierDescription) (V.labelling k); let R := (V.coServices.member k).verifierDescription.rooms
  let u : Chair := .sealed (srcSite _ s.staff) v.b
  have G : Masters.Grounded ((V.coServices.member k).proverDescription.contents 0) ((srcSite _ s.staff).member.footing (ownTables s)) (V.coServices.tables c k) src :=
    ⟨rfl, congrFun s.of.plans 0, fun _ => rfl, fun _ => rfl, fun y => (s.of.once y).branch, fun y => (s.of.once y).rows, CoService.faithful _⟩
  let t : u.TieBy (ownTables s) false := .mk _ _ _ false (G.tie E σ κ)
  refine ⟨t, src, G, rfl, fun _ => rfl, ⟨rfl, fun made c f h => ?_⟩, fun y h marks made marked d r drawn m => ?_⟩
  · simp only [seatMore, Under.roomsMore, Keyed.pasting, Src.evaluate_bind, Src.evaluate_pure]
    exact ⟨by computes, by computes⟩
  have sides := troupe_sides (u.stampedTroupe s.tables marks) s.staff.links u.someTagged (byKernel% s.staff.blank) (2 ^ 26) (srcBudget (V.coServices.member k).bound) (byKernel% (src (y.coServices.own k))) (byKernel% r) (ruledHash h)
  refine ⟨drawn.1, byKernel% sides.1, ?_, (seat_shown u s.tables (V.coServices.member k).verifierDescription.roomsFormed marks (src (y.coServices.own k)) _ r m false).imp fun _ => .imp_left (t.shares marks)⟩
  have lies := staff_lies s.of (V.coServices.member k).proverDescription.admitted v (V.coServices.member k).alone (y.coServices.scoresToTry k) (y.coServices.own k) h d r drawn
  rw [← show R.stamped v.b marks = v.bytes h from (same_bytes _ _ marked.2).trans (congrArg _ marked.1)] at lies
  have via {a half x y z} (k : Masters.Lies a x half) (e : y = z) (e' : z = x) : Masters.Lies a y half := e ▸ e' ▸ k
  exact byKernel% (via lies (sides.2 false) (by computes))

set_option maxHeartbeats 1000000 in
def sealedSeated :
    Seated V c (.inl k) (.sealed (srcSite _ s.staff) (Under.Variant.framed (files := (V.coServices.member k).verifierDescription) (V.labelling k)).b) (ownTables s) :=
  let v := Under.Variant.framed (files := (V.coServices.member k).verifierDescription) (V.labelling k); let R := (V.coServices.member k).verifierDescription.rooms
  {
  μ := (V.coServices.member k).verifierDescription.placementEquiv
  adder marks made := Proofs.Framing.framedAdder s v (R.stamped v.b marks) made
  more _ _ := rfl
  formed := (V.coServices.member k).verifierDescription.roomsFormedOnce
  index := variant_named v
  x y := src (y.coServices.own k)
  Good y := (V.coServices.member k).proverDescription.Fits (y.coServices.own k)
  stands y marks made := by
    erw [Proofs.Framing.framed_told s v]; exact Proofs.Framing.site_stands s v (y.coServices.scoresToTry k) (y.coServices.own k) _ made
  fit y p l := staff_fits_scored s.of (V.coServices.provers y.coServices c k) _ p l
  papers := rfl
  plans := congrFun s.of.plans 0
  budget := rfl
  frame g := by cases g <;> rfl
  small g := by have k := symbols_le (V.coServices.member k).verifierDescription g; cases g <;> exact k
  size := cells_le V (.inl k) (sized _ s.of.plans)
  renews := Sites.renews s.of.plans
  apart _ k room := k _ ⟨room, Nat.le_of_lt_succ room.2, rfl⟩
  rows y g string := by have k := s.rows (y.coServices.own k) g string; cases g <;> exact k
  quiet y hushed := (Sites.quiet s.first _).2 ((quiet_each _).1 hushed k)
  start y h marks made marked N shared ν shares := (Proofs.Framing.site_starts s v (y.coServices.scoresToTry k) (y.coServices.own k) (R.stamped v.b marks) h (shared := shared) (ν := ν)
      fun g => by have k := shares g; cases g <;> exact k).mono
    fun _ _ _ _ ⟨d, r, drawn, e⟩ => ⟨d, r, by
      have all b m (e : m = v.made h ∧ b = v.bytes h) : Matched (v.provers (proversOf _ (V.coServices.tables c k) (y.coServices.scoresToTry k))) (y.coServices.own k) ((V.coServices.member k).proverDescription.Fits (y.coServices.own k)) (src (y.coServices.own k))
          (Proofs.Framing.framedAdder s v b m) h d r := by obtain ⟨rfl, rfl⟩ := e; exact Proofs.Framing.site_matched s v _ _ h drawn
      exact byKernel% (all (R.stamped v.b marks) made ⟨marked.1, (same_bytes _ _ marked.2).trans (congrArg _ marked.1)⟩), ⟨d, .rfl, drawn⟩, byKernel% e⟩
  ties := by rintro _ ⟨⟩; exact site_tieable V c k s }
end

theorem seated_exists [V.Total] (i) (some : V.Secrets) : ∃ s T, Nonempty (Seated V c i s T) := by
  obtain k | j := i
  · obtain ⟨s⟩ := staffed _ _ (V.coServices.areWitnesses c k) ⟨(some.coServices.own k).1⟩
    exact ⟨_, _, ⟨sealedSeated V c k s⟩⟩
  · exact (judge_seated V c j).imp fun _ => .imp fun _ => And.left

end Proofs.Joint
