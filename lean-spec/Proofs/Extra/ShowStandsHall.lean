-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Slots
import Proofs.Extra.LiftDrafts

/-! The programs of halls and courts make packages late. -/

set_option linter.ambiguousOpen false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.At
open VerifiableInference FlashProve FlashProve.Compiler Ride Prob Function
open FlashProve.Compiler.Star (Program Node Points)
open Later
local notation "RA" => RandomizedOracleAlgorithm
variable {I : Interface} {A B D Y C : Type} {ask : I.Ask} {piece : I.Part → ℕ → Option Y} {bit : B → ℕ → C} {most : ℕ}

/-- Drafts come from a program and two salts, and values are set beside the table. -/
def Drafted {St M F Pk Mark : Type} (draft : St × Table → M → Unit → PMF (F × (ℕ → ClientRequest × D → PMF (Pk × Mark)) × St × Table)) (lay : St × Table → Mark → St × Table) : Prop :=
  (∃ d : St → M → RA (F × (ℕ → ClientRequest × D → Bytes × Bytes → Pk × Mark) × St), ∀ σ T m, draft (σ, T) m () = (OwnSlot.lazily (d σ m) T).map fun z => (z.1.1, fun i u => salts.map (z.1.2.1 i u), z.1.2.2, z.2)) ∧
    ∃ l : St → Mark → St, lay = fun σ m => (l σ.1 m, σ.2)

theorem Shower.ofDrafted {G : Program I A B} {join : I.Mode → Unit → List D → A} (o : Opener ask piece bit most G) {O : Opening G.simulator Unit D} (g : Good O join) (apart : Apart g) (drawn : Drafted O.draft O.lay)
    (fits : Fits g.Ahead (tabled o.opens)) : Nonempty (Shower ask piece bit most G (join · ())) := by
  obtain ⟨Mark, draft, lay⟩ := O
  dsimp only at drawn
  obtain ⟨⟨d, same⟩, l, rfl⟩ := drawn
  exact ⟨.ofTable o ⟨Mark, d, l⟩ g apart same fits⟩

theorem Drafted.node {Report : Type} (N : Node Report) : Drafted (program N).draft (program N).lay := ⟨⟨(nodeDrafts N).draft, fun σ T m => by
  simp only [program, linked, nodeDrafts, OwnSlot.lazily]
  split; swap; · simp only [no_salt (none, [])]; exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
  cases m <;> simp only [Option.elim, answeredBy_map', PMF.map_comp, no_salt (none, []), seat] <;> rfl⟩, (nodeDrafts N).lay, rfl⟩

theorem Drafted.sites {Report Tail : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail) : Drafted (Later.sites S).draft (Later.sites S).lay := ⟨⟨(sitesDrafts S).draft, fun σ T m => by
  simp only [Later.sites, sitesDrafts, OwnSlot.lazily]
  obtain u | no := S.turns.pass σ.1 m
  · simp only [Sum.elim_inl, life_same, OwnSlot.lazily, answeredBy_map', PMF.map_comp, comp_def]
    exact (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun x => congrArg (fun f => (x.1.1, f, _)) (funext₂ fun _ _ => PMF.map_comp ..)))
  · simp only [Sum.elim_inr, no_salt (no.2, (0 : ℕ), ([] : Points))]; exact Eq.symm (PMF.pure_map ..)⟩, (sitesDrafts S).lay, rfl⟩

theorem Drafted.board {Report Note : Type} : let O := Later.board (Report := Report) (A := A) (B := B) (N := Unit) (C := D) Note; Drafted O.draft O.lay :=
  ⟨⟨fun σ _ => .done (none, fun _ _ _ => (none, ()), σ), fun _ _ _ => by simp only [Later.board, no_salt (none, ())]; exact Eq.symm (PMF.pure_map ..)⟩, fun σ _ => σ, rfl⟩

section
variable {n : ℕ} {M : Fin n → Type} {P : ∀ i, Program (I.moded (M i)) A B} {Q : ∀ i, Opening (P i).simulator Unit D}
theorem Drafted.all (k : ∀ i, Drafted (Q i).draft (Q i).lay) : Drafted (Later.all Q).draft (Later.all Q).lay := by
  choose d same using fun i => (k i).1
  choose l e using fun i => (k i).2
  refine ⟨⟨fun σ m => (d m.1 (σ.1 m.1) m.2).bind fun z => .done (z.1, fun i u s => (z.2.1 i u s).map id (⟨m.1, ·⟩), update σ.1 m.1 z.2.2, σ.2 ++ [m.1]), fun σ T m => ?_⟩,
    fun σ m => (update σ.1 m.1 (l m.1 (σ.1 m.1) m.2), σ.2), by simp only [Later.all, e]; rfl⟩
  refine (congrArg (PMF.map _) (same ..)).trans ((PMF.map_comp ..).trans (Eq.symm ((congrArg (PMF.map _) (answeredBy_map' ..)).trans ((PMF.map_comp ..).trans ?_))))
  exact congrArg (PMF.map · _) (funext fun x => congrArg (fun f => (x.1.1, f, _)) (funext₂ fun _ _ => Eq.symm (PMF.map_comp ..)))
theorem apart_all {join : ∀ i, M i → Unit → List D → A} (g : ∀ i, Good (Q i) (join i)) (apart : ∀ i, Apart (g i)) : Apart (Good.all g apart) := fun l σ τ r =>
  ⟨r.2.1, fun T => ⟨r.1, rfl, fun i => (apart _ _ _ _ (r.2.2 i)).2.1 T⟩, fun y u => congrArg (List.findSome? · _) (funext fun i => (apart _ _ _ _ (r.2.2 i)).2.2 y fun m a => u _ (mem_own.1 a))⟩
end
end Proofs.Core.At

namespace KL.Final.HallBy
open FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference Proofs.Core.At
open Compiler.Joint (who)
variable {G : FloorBy} {J : HallBy G} (standIn : J.Secrets)

theorem seats_show : Nonempty (Shower () openingAt bitsInTurn (2 ^ 24) (seatsProgram standIn) fun m c => m.2.map fun _ => (c, List.range c.length)) :=
  Shower.ofDrafted (.ofLaid (seatsLaid standIn) (Bits.joint_start ..)) (seatsGood standIn)
    (fun l σ τ r => ⟨r.1.2.2, fun _ => ⟨⟨r.1.1, r.1.2.1, rfl⟩, r.2⟩, fun y n => congrArg (List.findSome? · _) (funext fun e => (r.2.2 e).1.at' (List.forall_mem_map.2 fun m a b => n m a (Later.only_in b)))⟩)
    (Drafted.sites (J.fleet.sites standIn.held) :) (seats_fit standIn)

variable {n r} (K : Fin r → Star.Stock) (other : Fin n → Chair) (T : ∀ j, (other j).Tables) (u : Fin n → Stamps)
theorem member_drawn : ∀ w, Drafted (memberOpening standIn other T u w).draft (memberOpening standIn other T u w).lay
  | .first => (Drafted.sites (J.fleet.sites standIn.held) :)
  | .board => Drafted.board (A := Option (List Bool × List ℕ)) (B := Option (List ℕ)) (Report := ℕ) (Note := Unit)
  | .other j => (Drafted.node ((other j).stampedNode (T j) (u j)) :)

theorem court_show : Nonempty (Shower () openingAt bitsInTurn (2 ^ 24) (Compiler.Joint.courtProgram Unit K (seatsProgram standIn) fun j => (other j).stampedNode (T j) (u j))
    fun m => passes J other (who m.1) m.2 ()) := by
  choose each apart fits using member_fits standIn other T u
  exact Shower.ofDrafted (G := Compiler.Joint.courtProgram Unit K (seatsProgram standIn) fun j => (other j).stampedNode (T j) (u j)) (join := fun m : Σ _, _ => passes J other (who m.1) m.2) (.ofLaid (Bits.court Unit (seatsLaid standIn) K (nodes_few other T u)) (Bits.court_starts _ _ _ _ (Bits.joint_start ..)))
    (O := courtOpening standIn K other T u) (.begun (.all (fun i => each (who i)) fun i => apart (who i))) (apart_all (fun i => each (who i)) (fun i => apart (who i)) :)
    (Drafted.all (I := Compiler.Joint.anyFace J.seated.Published ℕ) fun i => member_drawn standIn other T u (who i)) (.begun (Fits.all (I := Compiler.Joint.anyFace J.seated.Published ℕ) fun i => fits (who i)))
end KL.Final.HallBy
