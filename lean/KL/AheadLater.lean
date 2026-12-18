-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AheadLater.lean: the simulator of KL/Ahead makes a client's file when it is shown. After KL/LaterMore. -/
import KL.AheadOnce
import KL.LaterMore
noncomputable section
namespace FlashProve.Compiler.Later
open Function VerifiableInference Ride KL
open scoped Classical
variable {I : Interface} {X A B N C : Type} {join : I.Mode → N → List C → A}
section
variable {law : PMF X} {S : X → ServiceSimulator I A B} (Q : ∀ x, Opening (S x) N C)
def mixed : Opening (ServiceSimulator.mixed law S) N C :=
  ⟨Σ c, (Q c).Mark, fun σ m k => ((Q _).draft σ.2 m k).map fun z => (z.1, fun i u => (z.2.1 i u).map (Prod.map id (⟨σ.1, ·⟩)), ⟨σ.1, z.2.2⟩), fun σ m => if h : m.1 = σ.1 then ⟨σ.1, (Q _).lay σ.2 (h ▸ m.2)⟩ else σ⟩
variable {Q}
def Good.mixed (g : ∀ x, Good (Q x) join) : Good (mixed (law := law) Q) join where
  inputs m := (g _).inputs m.2
  Ahead l σ τ := ∃ c l' σ' τ', l = l'.map (⟨c, ·⟩) ∧ σ = ⟨c, σ'⟩ ∧ τ = ⟨c, τ'⟩ ∧ (g _).Ahead l' σ' τ'
  start σ := ⟨_, [], _, _, rfl, rfl, rfl, (g _).start _⟩
  sealed := by rintro _ _ _ ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩; exact List.forall_mem_map.2 ((g _).sealed _ _ _ r)
  query := by rintro _ _ _ y ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩ u; exact ((g _).query _ _ _ y r fun m a => u _ (List.mem_map_of_mem a)).map fun _ _ k => ⟨k.1, c, l, _, _, rfl, rfl, rfl, k.2⟩
  part := by rintro _ _ _ k a t ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩; exact ((g _).part _ _ _ k a t r).map fun _ _ k => ⟨k.1, c, l, _, _, rfl, rfl, rfl, k.2⟩
  batch := by
    rintro _ _ _ m k x ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩
    refine .of (.map (g := fun b => ((b.1.1, fun i u => (b.1.2.1 i u).map (Prod.map id (⟨c, ·⟩)), ⟨c, b.1.2.2⟩), b.2.map (Prod.map id (⟨c, ·⟩)))) ((g _).batch l σ τ m k x r)
      fun a b k => ⟨k.1, k.2.1.trans (by simp), c, _, _, _, by simp, rfl, rfl, k.2.2⟩) rfl ?_
    simp only [whole, Later.mixed, PMF.bind_map, PMF.map_bind, comp_def, draws_seats, PMF.map_comp]
  lay := by
    rintro _ _ _ _ _ ⟨c, l, σ, τ, e, rfl, rfl, r⟩ u
    obtain ⟨a, b, rfl, rfl, e'⟩ := List.map_eq_append_iff.1 e.symm
    obtain ⟨m, b, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e'
    exact ⟨c, a ++ b, _, _, List.map_append.symm, rfl, dif_pos rfl, (g _).lay _ _ _ _ _ r fun m a => u _ (List.mem_map_of_mem a)⟩
  rare τ m n z u i x := let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ .map ((g _).rare _ _ _ y v _ _)
end
variable [Inhabited I.Package] {W D : Type} {jobs : D → List (Ahead.Job W)} {made : D → List (W × Ahead.Mark) → X} {read : I.Published → D} {n} {S : Ahead.Labels → ServiceSimulator I A B} (Q : ∀ L, Opening (S L) N C)
def ahead : Opening (Ahead.simulator jobs made read n S) N C := kept (mixed fun L => extend (Q L) (Ahead.laying L jobs made read) fun σ f => .done (f, id, σ))
variable {Q}
def Good.ahead (g : ∀ L, Good (Q L) join) : Good (ahead (jobs := jobs) (made := made) (read := read) (n := n) Q) join :=
  Good.kept (I := I.also X) (.mixed fun L => (g L).extend (e := Ahead.laying L jobs made read) (first := fun σ f => .done (f, id, σ)) (fun es y => by simp only [Ahead.laying]; cases List.lookup y es; exacts [⟨rfl, fun _ => trivial⟩, trivial]) (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    fun _ shown => ⟨fun w j => shown.2.2[j]?.elim default (w.2.1 ·.2), rfl, fun _ i y u => by dsimp only; rw [show shown.2.2[i]? = _ from u]; rfl⟩)
end FlashProve.Compiler.Later
