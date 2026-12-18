-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftLayer
import Proofs.Tied.Carry

/-! Making servers, masters, ties and searches when they are first needed gives the same views as making all at the start and showing them late. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Lift
open Statements Proofs.Core.At Proofs.Tied Function
local notation "RA" => RandomizedAlgorithm

inductive Move {ι : Type} (Y : ι → Type) (ties searches : ℕ) | start (i : ι) | serve (i : ι) (y : Y i) | tie (e : Fin ties) | search (k : Fin searches)

variable {ι : Type} [DecidableEq ι] {Y : ι → Type} {ties searches : ℕ} {Keys K X T Pub Ans Out : Type}

/-- The public side: how turns are read, and how answers are made of what is published below. -/
structure Showing (K X T Pub Ans Out : Type) (Y : ι → Type) (ties searches : ℕ) where
  move : T → Move Y ties searches
  below : ∀ i, Y i → X
  see : K → (ι → Pub) × (Fin ties → Out) × (Fin searches → Out)
  shown : Pub → Out
  served : Pub → Ans → Out

namespace Showing
variable (G : Showing K X T Pub Ans Out Y ties searches)
def pass (t : T) : Option X := match G.move t with | .serve i y => some (G.below i y) | _ => none
def answer (μ : (ι → Pub) × (Fin ties → Out) × (Fin searches → Out)) (t : T) (π : Option Ans) : Out := match G.move t with
  | .start i => G.shown (μ.1 i) | .serve i _ => π.elim (G.shown (μ.1 i)) (G.served (μ.1 i)) | .tie e => μ.2.1 e | .search k => μ.2.2 k
variable (Keys) in
abbrev layer : Layer Keys K X Ans Unit T Out := ⟨_, fun _ c => ((), G.see c), fun _ => G.pass, fun μ t π => (G.answer μ t π, μ)⟩
/-- The turns above and below come from one list of turns, with the answers below. -/
def Inv (c : K) (μ : (ι → Pub) × (Fin ties → Out) × (Fin searches → Out)) (l' : List (T × Out)) (l : List (X × Ans)) : Prop := μ = G.see c ∧ ∃ all : List (T × Option Ans),
  l' = all.map (fun a => (a.1, G.answer μ a.1 a.2)) ∧ l = all.filterMap (fun a => (G.pass a.1).bind fun x => a.2.map (x, ·)) ∧ ∀ a ∈ all, a.2.isSome = (G.pass a.1).isSome
theorem Inv.passed {c μ l' l} (k : G.Inv c μ l' l) : l.map (·.1) = (l'.map (·.1)).filterMap G.pass := by
  obtain ⟨-, all, rfl, rfl, k⟩ := k
  simp only [List.map_filterMap, List.filterMap_map]
  refine List.filterMap_congr fun ⟨t, π⟩ m => ?_
  have := k _ m; simp only [comp]; revert this; cases G.pass t <;> cases π <;> simp
theorem fair {W W' : Type} (ω : W' → W) {keys : Keys} {Ok' Ok} {k' k : ℕ} (le : k' ≤ k) (ok : ∀ l t u x, Ok' l t u → G.pass t = some x → Ok (l.filterMap G.pass) x (ω u)) :
    (G.layer Keys).Fair (fun _ _ u => some (ω u)) keys Ok' Ok k' k G.Inv where
  first _ := ⟨rfl, [], rfl, rfl, nofun⟩
  skip := by
    rintro c _ _ _ t u ⟨rfl, all, rfl, rfl, k⟩ - - (e : G.pass t = none)
    exact ⟨rfl, all ++ [(t, none)], by simp, by simp [e], List.forall_mem_append.2 ⟨k, by simp [e]⟩⟩
  pass c μ l' l t u x i a b fine (e : G.pass t = some x) := ⟨by omega, ⟨_, rfl, i.passed ▸ ok _ _ _ _ fine e⟩, fun π => by
    obtain ⟨rfl, all, rfl, rfl, k⟩ := i
    exact ⟨rfl, all ++ [(t, some π)], by simp, by simp [e], List.forall_mem_append.2 ⟨k, by simp [e]⟩⟩⟩
end Showing

/-- The secret side, at given secrets and keys. -/
structure Making (W Pub Ans Out : Type) (Y : ι → Type) (ties searches : ℕ) where
  (Shared Master : Type)
  Memory : ι → Type
  masters : ℕ
  batchProverOf : Fin ties → ι
  masterOf : Fin ties → Fin masters
  draw : RA Shared
  first : Shared → ∀ i, RA (Pub × Memory i)
  release : Fin masters → RA Master
  tie : ∀ e, Pub × Memory (batchProverOf e) → Master → RA Out
  search : Fin searches → RA Out
  serve : ∀ i, Memory i → Y i → W → RA (Ans × Memory i)

namespace Making
variable {W : Type} (C : Making W Pub Ans Out Y ties searches) (G : Showing K X T Pub Ans Out Y ties searches)
abbrev Lazy : Type := C.Shared × (∀ i, Option (Pub × C.Memory i)) × (∀ i, Option (C.Memory i)) × (Fin C.masters → Option C.Master)
/-- A turn of the prover that makes what is needed. -/
def turn : C.Lazy → Move Y ties searches → W → RA (Out × C.Lazy)
  | (a, b, latest, r), .start i, _ => (b i).elim (C.first a i) pure >>= fun y => pure (G.shown y.1, a, update b i y, latest, r)
  | (a, b, latest, r), .serve i t, u => (b i).elim (C.first a i) pure >>= fun y => C.serve i ((latest i).getD y.2) t u >>= fun z => pure (G.served y.1 z.1, a, update b i y, update latest i z.2, r)
  | (a, b, latest, r), .tie e, _ => (b _).elim (C.first a (C.batchProverOf e)) pure >>= fun y => (r (C.masterOf e)).elim (C.release (C.masterOf e)) pure >>= fun x => C.tie e y x >>= fun z =>
      pure (z, a, update b _ (some y), latest, update r (C.masterOf e) x)
  | s, .search k, _ => C.search k >>= fun z => pure (z, s)
/-- The start that makes all, from a way to start all servers. -/
def eager (all : C.Shared → RA (∀ i, Pub × C.Memory i)) : RA (((ι → Pub) × (Fin ties → Out) × (Fin searches → Out)) × ∀ i, C.Memory i) :=
  C.draw >>= fun a => all a >>= fun g => inOrder C.release >>= fun m => (inOrder fun e => C.tie e (g _) (m (C.masterOf e))) >>= fun p => inOrder C.search >>= fun s => pure (((g · |>.1), p, s), (g · |>.2))

variable (h : Hash) (D : PMF (∀ i, Pub × C.Memory i)) {γ : Type}
def fill (b : ∀ i, Option (Pub × C.Memory i)) (r : Fin C.masters → Option C.Master) (p : Fin ties → Option Out) (s : Fin searches → Option Out) (k : (∀ i, Pub × C.Memory i) → (Fin ties → Out) → (Fin searches → Out) → PMF γ) : PMF γ :=
  D.bind fun g => ((inOrder C.release).run h).bind fun m => ((inOrder fun e => C.tie e (merge b g _) (merge r m (C.masterOf e))).run h).bind fun x => ((inOrder C.search).run h).bind fun y => k (merge b g) (merge p x) (merge s y)
variable {C h D} {b r p s} {k : (∀ i, Pub × C.Memory i) → (Fin ties → Out) → (Fin searches → Out) → PMF γ}
theorem fill_bind {δ : Type} (f : γ → PMF δ) : (C.fill h D b r p s k).bind f = C.fill h D b r p s fun g x y => (k g x y).bind f := by simp only [fill, PMF.bind_bind]
theorem fill_comm {δ : Type} (x : PMF δ) (k : δ → _ → _ → _ → PMF γ) : (x.bind fun y => C.fill h D b r p s (k y)) = C.fill h D b r p s fun g m p => x.bind fun y => k y g m p :=
  (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => PMF.bind_comm ..))))))
theorem fill_congr {k'} (e : ∀ g x y, k (merge b g) (merge p x) (merge s y) = k' (merge b g) (merge p x) (merge s y)) : C.fill h D b r p s k = C.fill h D b r p s k' := by simp only [fill, e]
theorem fill_server {a} (F : Firsts D fun i => (C.first a i).run h) (i) : C.fill h D b r p s k = (((b i).elim (C.first a i) pure).run h).bind fun y => C.fill h D (update b i (some y)) r p s k :=
  F.first b i fun g => ((inOrder C.release).run h).bind fun m => ((inOrder fun e => C.tie e (g _) (merge r m (C.masterOf e))).run h).bind fun x => ((inOrder C.search).run h).bind fun y => k g (merge p x) (merge s y)
theorem fill_master (j) : C.fill h D b r p s k = (((r j).elim (C.release j) pure).run h).bind fun y => C.fill h D b (update r j (some y)) p s k :=
  Eq.trans (congrArg D.bind (funext fun g => (firsts_inOrder C.release h).first r j fun m =>
    ((inOrder fun e => C.tie e (merge b g _) (m (C.masterOf e))).run h).bind fun x => ((inOrder C.search).run h).bind fun y => k (merge b g) (merge p x) (merge s y))) (PMF.bind_comm ..)
theorem fill_tie (e y x) (new : p e = none) : let b := update b (C.batchProverOf e) (some y); let r := update r (C.masterOf e) (some x)
    C.fill h D b r p s k = ((C.tie e y x).run h).bind fun z => C.fill h D b r (update p e (some z)) s k := by
  intro b' r'
  refine Eq.trans (congrArg D.bind (funext fun g => Eq.trans (congrArg (PMF.bind _) (funext fun m => ?_)) (PMF.bind_comm ..))) (PMF.bind_comm ..)
  refine ((firsts_inOrder _ h).first p e fun x => ((inOrder C.search).run h).bind fun y => k (merge b' g) x (merge s y)).trans ?_
  simp only [b', r', merge_self, new, Option.elim_none]
theorem fill_search (j) (new : s j = none) : C.fill h D b r p s k = ((C.search j).run h).bind fun z => C.fill h D b r p (update s j (some z)) k := by
  refine Eq.trans (congrArg D.bind (funext fun g => Eq.trans (congrArg (PMF.bind _) (funext fun m => Eq.trans (congrArg (PMF.bind _) (funext fun x => ?_)) (PMF.bind_comm ..))) (PMF.bind_comm ..))) (PMF.bind_comm ..)
  exact ((firsts_inOrder _ h).first s j _).trans (by rw [new]; rfl)
end Making

/-- **The prover that makes parts late acts as the one that makes all at the start**, behind the layer that shows them late. -/
theorem late_acts (G : Showing K X T Pub Ans Out Y ties searches) {Z : StatefulProver Keys K X Ans} {Z' : StatefulProver Keys Unit T Out} (C : Making Z'.Witness Pub Ans Out Y ties searches)
    {x' : Z'.Secrets} {x : Z.Secrets} {keys : Keys} {k : ℕ} {h : Hash} (ω : Z'.Witness → Z.Witness) (φ : C.Lazy → Z'.State) (ψ : (∀ i, C.Memory i) → Z.State)
    (all : C.Shared → RA (∀ i, Pub × C.Memory i)) (firsts : ∀ a, Firsts ((all a).run h) fun i => (C.first a i).run h)
    (start' : (Z'.start keys x').run h = (C.draw.run h).map fun a => ((), φ (a, fun _ => none, fun _ => none, fun _ => none)))
    (prove' : ∀ s t u, (Z'.prove keys (φ s) t u).run h = ((C.turn G s (G.move t) u).run h).map fun r => (r.1, φ r.2))
    (start : ((Z.start keys x).run h).map (fun y => (G.see y.1, y.2)) = ((C.eager all).run h).map fun y => (y.1, ψ y.2))
    (prove : ∀ s i y u, (Z.prove keys (ψ s) (G.below i y) (ω u)).run h = ((C.serve i (s i) y u).run h).map fun r => (r.1, ψ (update s i r.2)))
    (once : ∀ l t u, Z'.Admits x' l t u → ((∃ e, G.move t = .tie e) ∨ ∃ j, G.move t = .search j) → G.move t ∉ l.map G.move) :
    (G.layer Keys).Acts (fun _ _ u => some (ω u)) x' x keys k h := by
  let now (latest : ∀ i, Option (C.Memory i)) (g : ∀ i, Pub × C.Memory i) p s : Z.State × (G.layer Keys).M := (ψ fun i => (latest i).getD (g i).2, (g · |>.1), p, s)
  refine ⟨fun l μ ν => ∃ a b latest r p s, μ = .pure (φ (a, b, latest, r)) ∧ ν = C.fill h ((all a).run h) b r p s (fun g p s => .pure (now latest g p s)) ∧
    (∀ e, p e ≠ none → .tie e ∈ l.map (G.move ·.1)) ∧ ∀ j, s j ≠ none → .search j ∈ l.map (G.move ·.1), fun _ f g next => ?_, ?_⟩
  · refine .trans ?_ ((congrArg (PMF.bind · fun y => g () (y.2, y.1)) start).symm.trans (PMF.bind_map ..))
    simp only [start', Making.eager, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
    refine congrArg _ (funext fun a => (PMF.pure_bind ..).symm.trans ((next () _ _ ⟨a, _, _, _, fun _ => none, fun _ => none, rfl, rfl, fun _ u => (u rfl).elim, fun _ u => (u rfl).elim⟩).trans ?_))
    simp only [Making.fill, PMF.bind_bind, PMF.pure_bind]; rfl
  rintro l _ _ t u ⟨a, b, latest, r, p, s, rfl, rfl, old, old'⟩ ⟨-, ok⟩ _ f g next
  replace once := once _ _ _ ok
  rw [List.map_map] at once
  replace next π b latest r p' s' (u : ∀ e, p' e ≠ none → p e ≠ none ∨ G.move t = .tie e) (v : ∀ e, s' e ≠ none → s e ≠ none ∨ G.move t = .search e) :
      f π (φ (a, b, latest, r)) = C.fill h ((all a).run h) b r p' s' fun y p s => g π (now latest y p s) := by
    refine (PMF.pure_bind ..).symm.trans ((next π _ _ ⟨a, b, latest, r, p', s', rfl, rfl, fun e c => ?_, fun e c => ?_⟩).trans (by simp only [Making.fill_bind, PMF.pure_bind])) <;> rw [List.map_append, List.mem_append]
    exacts [(u e c).imp (old e) fun d => List.mem_singleton.2 d.symm, (v e c).imp (old' e) fun d => List.mem_singleton.2 d.symm]
  have more {n} {p : Fin n → Option Out} {e z} {m : Fin n → Move Y ties searches} (j) (c : update p e (some z) j ≠ none) : p j ≠ none ∨ m e = m j := by
    obtain rfl | ne := eq_or_ne j e; exacts [.inr rfl, .inl (by rwa [update_of_ne ne] at c)]
  simp only [PMF.pure_bind, prove', PMF.bind_map, Making.fill_bind, Layer.make, Layer.route, Showing.pass, Showing.answer, comp_def]
  generalize G.move t = move at *
  obtain i | ⟨i, y⟩ | e | j := move <;> simp only [Making.turn, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind, Option.bind_none, Option.elim_none, Option.bind_some, Option.map_some, Option.elim_some, PMF.bind_map, comp_def]
  · rw [Making.fill_server (firsts a) i]
    exact congrArg _ (funext fun y => (next _ _ _ _ _ _ (fun _ => .inl) fun _ => .inl).trans (Making.fill_congr fun _ _ _ => by simp only [now, merge_self]))
  · rw [Making.fill_server (firsts a) i]
    refine congrArg _ (funext fun z => (congrArg _ (funext fun w => next _ _ _ _ _ _ (fun _ => .inl) fun _ => .inl)).trans ((Making.fill_comm ..).trans (Making.fill_congr fun c _ _ => ?_)))
    simp only [now, prove, merge_self, PMF.bind_map, comp_def]
    refine congrArg _ (funext fun w => congrArg (fun m => g _ (ψ m, _)) (funext fun j => ?_))
    obtain rfl | ne := eq_or_ne j i <;> simp [*]
  · rw [Making.fill_server (firsts a) (C.batchProverOf e)]
    refine congrArg _ (funext fun y => .trans (congrArg _ (funext fun x => ?_)) (Making.fill_master _).symm)
    refine .trans (congrArg _ (funext fun z => ?_)) (Making.fill_tie e y x (by_contra fun c => once (.inl ⟨e, rfl⟩) (old e c))).symm
    exact (next _ _ _ _ _ _ more fun _ => .inl).trans (Making.fill_congr fun _ _ _ => by simp only [now, merge_self])
  · refine .trans (congrArg _ (funext fun z => ?_)) (Making.fill_search j (by_contra fun c => once (.inr ⟨j, rfl⟩) (old' j c))).symm
    exact (next _ _ _ _ _ _ (fun _ => .inl) more).trans (Making.fill_congr fun _ _ _ => by simp only [now, merge_self])

/-- Two lists of servers, one after the other. -/
theorem firsts_both {m n} {β : Fin m ⊕ Fin n → Type} (f : ∀ i, RA (β i)) (h) :
    Firsts (((inOrder fun i => f (.inl i)) >>= fun x => (inOrder fun i => f (.inr i)) >>= fun y => (pure (Sum.rec x y) : RA (∀ i, β i))).run h) fun i => (f i).run h := by
  simp only [RandomizedAlgorithm.run_bind]
  exact (firsts_inOrder _ h).sum (firsts_inOrder _ h)

end Proofs.Extra.Lift
