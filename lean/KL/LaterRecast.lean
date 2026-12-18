-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LaterRecast.lean: a simulator that writes files anew makes a client's file late, if the one below does and its programs ask for no client's seal. After KL/LaterWrap. -/
import KL.LaterWrap
import KL.Recast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Later
open VerifiableInference Prob Function Star
local notation "RA" => RandomizedOracleAlgorithm
variable {A B N C : Type} {I J : Interface} {S : ServiceSimulator I A B} (O : Opening S N C) {join} (g : Good O join)
section
variable (e : Extension I J) (first : e.State → I.Mode → I.BatchFile → RA (J.BatchFile × (I.Package → J.Package) × e.State))
def extendAt : Opening (S.extend e) N C :=
  ⟨O.Mark, fun σ m n => (O.draft σ.2 (e.mode m) n).bind fun z => ((first σ.1 (e.mode m) z.1).answeredBy S.query z.2.2).map fun w => (w.1.1, fun i u => (z.2.1 i u).map (Prod.map w.1.2.1 id), w.1.2.2, w.2), fun σ m => (σ.1, O.lay σ.2 m)⟩
variable {O e first}
def Good.extendAt (query : ∀ σ y, (e.query σ y).AsksOnly (· = y)) (part : ∀ σ k a p, (e.part σ k a p).AsksOnly (¬ HasUse [6, 23] ·)) (blind : ∀ σ m f, (first σ m f).AsksOnly (¬ HasUse [6, 23] ·))
    (batch : ∀ σ shown, ∃ f : _ → ℕ → J.Package, e.batch σ shown = ((first σ shown.1 shown.2.1).bind fun w => .done (w.1, f w, w.2.2)) ∧ ∀ w i, ∀ y ∈ shown.2.2[i]?, f w i = w.2.1 y.2) : Good (extendAt O e first) fun m => join (e.mode m) :=
  have off {α l σ τ} {a : RA α} (u : a.AsksOnly (¬ HasUse [6, 23] ·)) := answered (fun σ τ y r n => g.query l σ τ y r fun m a b => n (g.sealed _ _ _ r m a y b)) a σ τ u
  { inputs := g.inputs
    Ahead l σ τ := σ.1 = τ.1 ∧ g.Ahead l σ.2 τ.2
    start σ := ⟨rfl, g.start _⟩
    sealed l σ τ r := g.sealed _ _ _ r.2
    query := by
      rintro l ⟨s, σ⟩ ⟨_, τ⟩ y ⟨⟨⟩, r⟩ n
      refine (answered (ok := (· = y)) (fun σ τ z r u => g.query l σ τ z r (u ▸ n)) _ _ _ (query s y) r).bind fun _ _ k => .pure ?_
      exact ⟨(congrArg Prod.fst k.1 :), (congrArg Prod.snd k.1 :), k.2⟩
    part := by
      rintro l ⟨s, σ⟩ ⟨_, τ⟩ k a t ⟨⟨⟩, r⟩
      refine Over.bind (R := fun a b : Option I.Part × S.State => a.1 = b.1 ∧ g.Ahead l a.2 b.2) ?_ ?_
      · dsimp only; cases e.asks s k a; exacts [.pure ⟨rfl, r⟩, g.part _ _ _ _ _ _ r]
      rintro ⟨p, _⟩ ⟨_, _⟩ ⟨⟨⟩, r⟩
      refine (off (part s k a p) r).bind fun _ _ k => .pure ?_
      exact ⟨(congrArg Prod.fst k.1 :), (congrArg Prod.snd k.1 :), k.2⟩
    batch := by
      rintro l ⟨s, σ⟩ ⟨_, τ⟩ m n x ⟨⟨⟩, r⟩
      refine .of (Over.bind (k' := fun b => ((first s (e.mode m) b.1.1).answeredBy S.query b.1.2.2).map fun w => ((w.1.1, fun i u => (b.1.2.1 i u).map (Prod.map w.1.2.1 id), w.1.2.2, w.2), b.2.map (Prod.map w.1.2.1 id))) (g.batch l σ τ _ n x r) ?_) rfl ?_
      · rintro ⟨f, p, σ⟩ ⟨⟨_, _, τ⟩, d⟩ ⟨⟨⟩, u, r⟩
        obtain ⟨k, v, w⟩ := batch s (e.mode m, f, (x.map (·.1)).zipIdx.map fun request => (request.1, p request.2))
        dsimp only at u ⊢
        erw [v, answeredBy_map']
        refine .of ((off (blind s _ f) r).bind ?_) (PMF.bind_map ..) rfl
        rintro ⟨y, _⟩ ⟨_, _⟩ ⟨⟨⟩, r⟩
        refine .pure ⟨rfl, ?_, rfl, by dsimp only; erw [List.map_map]; exact r⟩
        refine Eq.trans (List.map_congr_left fun i lt => w y i (x[i]'(List.mem_range.1 lt) |>.1, p i) (by simp [List.mem_range.1 lt])) ((List.map_map ..).symm.trans ((congrArg _ u).trans (by simp only [List.map_map]; rfl)))
      · simp only [whole, Later.extendAt, PMF.bind_bind, PMF.bind_map, comp_def, draws_seats, PMF.map_comp]
        exact congrArg _ (funext fun z => PMF.bind_comm ..)
    lay l m l' σ τ r u := ⟨r.1, g.lay _ _ _ _ _ r.2 u⟩
    rare τ m n z u i x := let ⟨y, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u; let ⟨_, _, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ .map (g.rare _ _ _ y v _ _) }
end
theorem fewer {α : Type} : ∀ {a : RA α}, a.AsksOnly (¬ HasUse [6, 23, 24, 26] ·) → a.AsksOnly (¬ HasUse [6, 23] ·)
  | .done _, _ => trivial
  | .query .., k => ⟨fun ⟨u, m, e⟩ => k.1 ⟨u, List.mem_append_left [24, 26] m, e⟩, fun d => fewer (k.2 d)⟩
  | .sample .., k => fun d => fewer (k d)
variable {M P F : Type} (R : Recast I M P F) [Inhabited I.Package]
def opened : Opening (S.extend R.extension.remembering) N C :=
  extendAt O R.extension.remembering fun σ m f => (R.file σ.2.1 m f).asExperimentStep.bind fun z => .done (z.1, z.2, σ.1, σ.2.1, σ.2.2 ++ [z.1])
def recast : Opening (R.simulator S) N C := let U := opened O R
  ⟨U.Mark, fun σ m n => (U.draft σ.2 (R.mode σ.1 m) n).map fun z => (z.1, z.2.1, σ.1, z.2.2), fun σ m => (σ.1, U.lay σ.2 m)⟩
variable {O R} (blind : ∀ k m f, (R.file k m f).asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·))
def Good.opened : Good (opened O R) join := g.extendAt (fun ⟨log, _⟩ y => by simp only [Extension.remembering]; cases log.lookup y; exacts [⟨rfl, fun _ => trivial⟩, trivial]) (fun _ _ _ _ => trivial)
  (fun _ _ _ => asks_map _ (fewer (blind ..))) fun σ shown => ⟨fun w j => w.2.1 (shown.2.2[j]?.elim default (·.2)), by simp only [Extension.remembering, Recast.extension, Ride.assoc]; rfl, fun _ i y u => by dsimp only; rw [show shown.2.2[i]? = _ from u]; rfl⟩
def Good.recast {join'} (same : ∀ k m, join (R.mode k m) = join' m) : Good (recast O R) join' := let u := g.opened blind
  { inputs := u.inputs
    Ahead l σ τ := σ.1 = τ.1 ∧ u.Ahead l σ.2 τ.2
    start σ := ⟨rfl, u.start _⟩
    sealed l σ τ r := u.sealed _ _ _ r.2
    query := by rintro l ⟨s, σ⟩ ⟨_, τ⟩ y ⟨⟨⟩, r⟩ n; exact (u.query l σ τ y r n).map fun _ _ k => ⟨k.1, rfl, k.2⟩
    part := by rintro l ⟨s, σ⟩ ⟨_, τ⟩ k a t ⟨⟨⟩, r⟩; exact (u.part l σ τ k a t r).map fun _ _ k => ⟨k.1, rfl, k.2⟩
    batch := by
      rintro l ⟨s, σ⟩ ⟨_, τ⟩ m n x ⟨⟨⟩, r⟩
      refine .of (Over.map (f := fun y => (y.1, y.2.1, s, y.2.2)) (g := fun b => ((b.1.1, b.1.2.1, s, b.1.2.2), b.2)) (u.batch l σ τ (R.mode s m) n x r) fun a b k => ?_) (by rw [← same s m]; rfl) ?_
      · exact ⟨k.1, k.2.1, rfl, k.2.2⟩
      simp only [whole, Later.recast, PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl
    lay l m l' σ τ r v := ⟨r.1, u.lay _ _ _ _ _ r.2 v⟩
    rare τ m n z v i x := let ⟨y, w, e⟩ := (PMF.mem_support_map_iff ..).1 v; e ▸ u.rare _ _ _ y w _ _ }
end FlashProve.Compiler.Later
