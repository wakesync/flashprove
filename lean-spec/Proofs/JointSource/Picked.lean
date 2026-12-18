-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.JointSource.Court
/-! Halls picked after the IDs that they name. The proofs follow KL/FinalJointPicked. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts
open Compiler.Joint hiding Seat court
namespace HallBy
variable {G : FloorBy} {H : HallBy G} (x standIn : H.Secrets) (Note : Type) {r} (K : Fin r → Star.Stock)
def wholeProgram := courtProgram Note K (seatsProgram x) noNode
def programOn : Drawn K G → type_of% (wholeProgram x Note K).start := courtProgramFrom Note K (seatsProgram x) _ (Compiler.Joint.programFrom (H.fleet.sites x.held) (H.fleet.firsts x.held) (H.star.files x.hands))
variable {K}
theorem starts_eq (stock : ∀ j, Alone (K j)) (lines h) : (whole x Note K lines).start.run h = ((firstDraw K G.draw).bind (wholeFrom x Note K lines)).run h ∧
    (wholeProgram x Note K).start.run h = ((firstDraw K G.draw).bind (programOn x Note K)).run h :=
  ⟨court_from stock _ (seats_start x) _, courtProgram_from (P := seatsProgram x) stock _ (masters x.held ▸ program_from (H.fleet.sites x.held) ..)⟩
theorem id_turned (stock : ∀ j, Alone (K j)) (lines ω) {σ h h'} (t : Turned σ h h') : ∀ i, (HallBy.id x K lines ω i).evaluate h' = σ ((HallBy.id x K lines ω i).evaluate h)
  | .inl _ => Stamp.id_turned _ _ t .. | .inr j => t.stockId (stock j) ..
end HallBy
namespace HallsBy
open HallBy hiding Secrets HasRoom id tells takes
variable {G : FloorBy} {r} {J : HallsBy G r} (x : J.Secrets) (Note : Type) {K : Fin r → Star.Stock}
theorem ids_eq (lines drawn h) : (ids x K lines drawn).evaluate h = fun i => (HallBy.id (x J.usual) K lines drawn (J.named i)).evaluate h := funext fun i => by simp [ids, evaluate_mapM]
variable {x}
set_option maxHeartbeats 1600000 in
attribute [local irreducible] Stamp.id Star.Stock.id in
theorem shown {B : Shelf r} {t} (kept : ∀ j y ω, (B.at t j).id y ω = (B.base j).id y ω) (k : SameHeld x) {d h ω} {lines lines' : ∀ j, (B.base j).Root} (same : ∀ i j, J.named i = .inr j → lines j = lines' j) {Z u b y} (m : y ∈ ((Compiler.Joint.startFrom (Z := Z) (B.at t) u b lines ω).run h).support)
    (named : ∀ a ∈ ((u ω.1).run h).support, (J.hall d).fleet.Named (fun j => ((J.hall d).fleet.id (x d).held ω.1 j).evaluate h) (Prod.fst a.2.1)) : HallBy.shownId (Note := Note) (J := J.hall d) y.2.1 ∘ J.named = (ids x B.base lines' ω).evaluate h := funext fun i => by
  obtain ⟨⟨a, v, e, -⟩, posts⟩ := mem_from m
  have t := (k d).2 i; have s := same i
  rw [ids_eq]; dsimp only [Function.comp]; revert t s; obtain j | j := J.named i <;> intro t s; swap; · exact (posts j).trans (by rw [kept, s j rfl, HallBy.id])
  have n := named a v ((J.hall d).owner j).1; have o : (J.hall d).fleet.base _ _ = j := ((J.hall d).owns j).1
  refine Eq.trans (b := ((J.hall d).fleet.id (x d).held ω.1 j).evaluate h) ?_ ((Halls.Proof.last ..).trans ((congrArg _ (HallBy.id_eq ..)).trans (congrArg (fun y => (Stamp.id y.2.1 y.1 y.2.2.1 y.2.2.2 (ω.1 j)).evaluate h) (t j rfl))))
  simp only [HallBy.shownId, e]; revert o; cases ((J.hall d).owner j).2 <;> intro o
  exacts [n.1.trans (by rw [o]), (congrArg (List.headD · default) n.2).trans (by rw [o]; rfl)]

/-- **The named IDs that a hall publishes are those that were computed first.** -/
theorem shows {B : Shelf r} {t} (kept : ∀ j y ω, (B.at t j).id y ω = (B.base j).id y ω) (k : SameHeld x) {lines} (same : SameLines (J := J) B.base lines) (d h ω) : ∀ y ∈ ((wholeFrom (x d) Note (B.at t) (lines d) ω).run h).support,
    HallBy.shownId (J := J.hall d) y.2.1 ∘ J.named = (ids x B.base (lines J.usual) ω).evaluate h := fun _ v =>
  shown Note kept (d := d) (h := h) (ω := ω) (Z := fun w => (member Note (seats (x d)) (fun j => (noNode j).service j.elim0) w).State) (u := seatsFrom (x d)) (b := ()) k (same d) v (seats_named (k d).1 h ω.1)

end HallsBy
end KL.Final
