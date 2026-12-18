-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LaterWrap.lean: simulators built on one that makes a client's file late do so too. -/
import KL.LaterSeat
import KL.Drawn
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Later
open VerifiableInference Prob Function Star
local notation "RA" => RandomizedOracleAlgorithm
section
variable {A B N C : Type} {I J : Interface} {S : ServiceSimulator I A B} (O : Opening S N C) {join} (g : Good O join)
theorem draws_seats {α β γ : Type} (f : α → β) (l : List γ) (p : γ → PMF α) : draws (l.map fun u => (p u).map f) = (draws (l.map p)).map (List.map f) := by rw [← draws_map, List.map_map]; rfl

/-! ## Other modes, requests and files -/
section
variable {F P A' N' C' : Type} (start) (batch) (mode : I.Mode → N' → I.Mode × N) (one : ClientRequest × C' → ClientRequest × C) (file : N' → I.BatchFile → F)
def via : Opening (I := { I with BatchFile := F, Published := P }) (A := A') ⟨S.State, start, S.query, batch, S.part⟩ N' C' :=
  ⟨O.Mark, fun σ m n => (O.draft σ (mode m n).1 (mode m n).2).map fun z => (file n z.1, fun i u => z.2.1 i (one u), z.2.2), O.lay⟩
variable {O start batch mode one file}
def Good.via {join'} (same : ∀ σ m n (x : List (ClientRequest × C')), batch σ m (x.map (·.1)) (join' m n (x.map (·.2))) =
    (S.batch σ (mode m n).1 ((x.map one).map (·.1)) (join (mode m n).1 (mode m n).2 ((x.map one).map (·.2)))).map fun y => (file n y.1, y.2)) : Good (via (P := P) (A' := A') O start batch mode one file) join' :=
  { g with
    batch l σ τ m n x r := by
      refine .of ((g.batch l σ τ _ (mode m n).2 (x.map one) r).map (g := fun b => ((file n b.1.1, fun i u => b.1.2.1 i (one u), b.1.2.2), b.2)) fun a b k => ?_) (same ..) ?_
      · exact ⟨congrArg _ k.1, List.length_map one ▸ k.2.1, k.2.2⟩
      · simp only [whole, Later.via, PMF.bind_map, PMF.map_bind, PMF.map_comp, List.zipIdx_map, List.map_map]; rfl
    rare τ m n z u i x := let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ g.rare _ _ _ y v _ _ }
end

/-! ## Extensions that write each package from the one below -/
section
variable (e : Extension I J) (first : e.State → I.BatchFile → RA (J.BatchFile × (I.Package → J.Package) × e.State))
def extend : Opening (S.extend e) N C :=
  ⟨O.Mark, fun σ m n => (O.draft σ.2 (e.mode m) n).bind fun z => ((first σ.1 z.1).answeredBy S.query z.2.2).map fun w => (w.1.1, fun i u => (z.2.1 i u).map (Prod.map w.1.2.1 id), w.1.2.2, w.2), fun σ m => (σ.1, O.lay σ.2 m)⟩
variable {O e first}
def Good.extend (query : ∀ σ y, (e.query σ y).AsksOnly (· = y)) (part : ∀ σ k a p, (e.part σ k a p).AsksOnly (¬ HasUse [6, 23] ·)) (blind : ∀ σ f, (first σ f).AsksOnly (¬ HasUse [6, 23] ·))
    (batch : ∀ σ shown, ∃ f : _ → ℕ → J.Package, e.batch σ shown = ((first σ shown.2.1).bind fun w => .done (w.1, f w, w.2.2)) ∧ ∀ w i, ∀ y ∈ shown.2.2[i]?, f w i = w.2.1 y.2) : Good (extend O e first) fun m => join (e.mode m) :=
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
      refine .of (Over.bind (k' := fun b => ((first s b.1.1).answeredBy S.query b.1.2.2).map fun w => ((w.1.1, fun i u => (b.1.2.1 i u).map (Prod.map w.1.2.1 id), w.1.2.2, w.2), b.2.map (Prod.map w.1.2.1 id))) (g.batch l σ τ _ n x r) ?_) rfl ?_
      · rintro ⟨f, p, σ⟩ ⟨⟨_, _, τ⟩, d⟩ ⟨⟨⟩, u, r⟩
        obtain ⟨k, v, w⟩ := batch s (e.mode m, f, (x.map (·.1)).zipIdx.map fun request => (request.1, p request.2))
        dsimp only at u ⊢
        erw [v, answeredBy_map']
        refine .of ((off (blind s f) r).bind ?_) (PMF.bind_map ..) rfl
        rintro ⟨y, _⟩ ⟨_, _⟩ ⟨⟨⟩, r⟩
        refine .pure ⟨rfl, ?_, rfl, by dsimp only; erw [List.map_map]; exact r⟩
        refine Eq.trans (List.map_congr_left fun i lt => w y i (x[i]'(List.mem_range.1 lt) |>.1, p i) (by simp [List.mem_range.1 lt])) ((List.map_map ..).symm.trans ((congrArg _ u).trans (by simp only [List.map_map]; rfl)))
      · simp only [whole, Later.extend, PMF.bind_bind, PMF.bind_map, comp_def, draws_seats, PMF.map_comp]
        exact congrArg _ (funext fun z => PMF.bind_comm ..)
    lay l m l' σ τ r u := ⟨r.1, g.lay _ _ _ _ _ r.2 u⟩
    rare τ m n z u i x := let ⟨y, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u; let ⟨_, _, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ .map (g.rare _ _ _ y v _ _) }
end
def kept [Inhabited I.Package] := extend O (same I).remembering fun σ f => .done (f, id, σ)
variable {O}
def Good.kept [Inhabited I.Package] : Good (kept O) join := g.extend (fun ⟨log, _⟩ y => by simp only [Extension.remembering]; cases log.lookup y; exacts [⟨rfl, fun _ => trivial⟩, trivial]) (fun _ _ _ _ => trivial) (fun _ _ => trivial)
  fun σ shown => ⟨fun w j => shown.2.2[j]?.elim default (w.2.1 ·.2), rfl, fun _ i y u => by dsimp only; rw [show shown.2.2[i]? = _ from u]; rfl⟩
end
end FlashProve.Compiler.Later
