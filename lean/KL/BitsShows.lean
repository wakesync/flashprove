-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsShows.lean: the turns that a party passes on show the same openings. -/
import KL.BitsSkip
import KL.Retie
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Classical
namespace VerifiableInference
/-- Each client's opening goes inside its package, where it has one. -/
def ServiceView.inside {I : Interface} {M F X : Type} (view : ServiceView (Interface.withBits { I with Mode := M, BatchFile := F, Package := Option I.Package } X)) :
    ServiceView { I.withBits X with Mode := M, BatchFile := F, Package := Option (I.Package × Option X) } :=
  { view with batches := view.batches.map fun shown => (shown.1, shown.2.1, shown.2.2.map fun own => (own.1, own.2.1.map (·, own.2.2))) }
end VerifiableInference
namespace FlashProve.Compiler.Bits
open VerifiableInference KL KL.Withheld Function
open Kits (placed)
variable {I : Interface} {X M P F Q α β : Type} {ask : I.Ask} {piece : I.Part → ℕ → Option X} {seat : I.Package → Option ℕ}
def sifted (g : α → Bool) (l : List α) (all : List β) : List β := (l.zip all).filterMap fun x => if g x.1 then some x.2 else none
theorem sifted_at {g : α → Bool} : ∀ {l} {all : List β} {t j}, placed (l.map g) t = some j → (sifted g l all)[j]? = all[t]?
  | [], _, _, _, e => by simp [placed] at e
  | _ :: _, [], _, _, _ => by simp [sifted]
  | x :: l, y :: all, 0, _, e => by simp [placed] at e; simp [sifted, e.1, ← e.2]
  | x :: l, y :: all, t + 1, j, e => by
    obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    have := sifted_at (all := all) (if_pos (c := (l.map g)[t]? = some true) c)
    cases u : g x <;> simpa [sifted, u] using this
theorem sifted_from {g : α → Bool} : ∀ {l} {all : List β} {j}, j < (sifted g l all).length → ∃ t, placed (l.map g) t = some j
  | [], _, _, e | _ :: _, [], _, e => by simp [sifted] at e
  | x :: l, y :: all, j, e => by
    cases u : g x
    · obtain ⟨t, v⟩ := sifted_from (g := g) (l := l) (all := all) (j := j) (by simpa [sifted, u] using e); exact ⟨t + 1, by simpa [placed, u] using v⟩
    obtain _ | j := j; · exact ⟨0, by simp [placed, u]⟩
    obtain ⟨t, v⟩ := sifted_from (g := g) (l := l) (all := all) (j := j) (by simpa [sifted, u] using e); exact ⟨t + 1, by simpa [placed, u] using v⟩
theorem sifted_zip {γ δ ε : Type} {g : α → Option γ} {g' : δ → Option ε} {f : α → β → δ} {f' : γ → β → ε} (comm : ∀ s o, g' (f s o) = (g s).map (f' · o)) : ∀ (l) (all : List β), all.length = l.length →
    (sifted (g · |>.isSome) l all).length = (l.filterMap g).length ∧ (l.zipWith f all).filterMap g' = (l.filterMap g).zipWith f' (sifted (g · |>.isSome) l all)
  | [], [], _ => ⟨rfl, rfl⟩
  | x :: l, y :: all, e => by have := sifted_zip comm l all (Nat.succ.inj e); cases u : g x <;> simpa [sifted, List.filterMap_cons, comm, u] using this
theorem kept_at {g : α → Option β} {l : List α} {t j} (e : placed (l.map (g · |>.isSome)) t = some j) : (l.filterMap g)[j]? = l[t]?.bind g := by
  have z : ∀ l : List α, (l.filterMap g).map some = (sifted (g · |>.isSome) l l).map g := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => cases u : g x <;> simpa [sifted, List.filterMap_cons, u] using ih
  have := congrArg (·[j]?) (z l); simp only [List.getElem?_map, sifted_at e] at this
  revert this; cases (l.filterMap g)[j]? <;> cases l[t]? <;> simp
theorem Shows.flags {seat'} {below : ServiceView (atop I M P F Q)} {view} (k : Shows (I := atop I M P F Q) ask piece seat' below view) (flag : M → F → α) : view.batches.map (fun s => flag s.1 s.2.1) = below.batches.map fun s => flag s.1 s.2.1 := by
  obtain ⟨-, all, long, made, -⟩ := k; rw [made]; exact List.ext_getElem (by simp [long]) fun _ _ _ => by simp [joined]
/-- **The turns that g keeps.** -/
theorem Shows.passed {seat'} {below : ServiceView (atop I M P F Q)} {view} (k : Shows (I := atop I M P F Q) ask piece seat' below view) (g : Shown (atop I M P F Q) → Option (Shown I)) (g' : _ → Option (Shown (I.withBits X)))
    (comm : ∀ s o, g' (joined (I := atop I M P F Q) seat' s o) = (g s).map (joined seat · o)) (flag : M → F → Bool) (same : ∀ s ∈ below.batches, flag s.1 s.2.1 = (g s).isSome) {u : ServiceView I} {v : ServiceView (I.withBits X)}
    (head : (v.commitment, v.published) = (u.commitment, u.published)) (a : u.batches = below.batches.filterMap g ∧ v.batches = view.batches.filterMap g')
    (b : u.parts = (below.parts.filterMap fun e => (placed (below.batches.map fun s => flag s.1 s.2.1) e.1).map (·, e.2)) ∧ v.parts = view.parts.filterMap fun e => (placed (view.batches.map fun s => flag s.1 s.2.1) e.1).map (·, e.2)) :
    Shows ask piece seat u v := by
  rw [k.flags flag, List.map_congr_left same] at b
  obtain ⟨-, all, long, made, parts, asked⟩ := k
  have z := sifted_zip (g := g) (g' := g') (f := fun s (p : Option I.Part) => joined (I := atop I M P F Q) seat' s fun slot => p.bind (piece · slot)) (fun _ _ => comm ..) _ all long
  refine ⟨head, _, a.1 ▸ z.1, by rw [a.1, a.2, made]; exact z.2, fun j p m => ?_, fun e m => ?_⟩
  · obtain ⟨t, w⟩ := sifted_from (List.getElem?_eq_some_iff.1 m).1
    rw [b.1]; exact List.mem_filterMap.2 ⟨_, parts t p ((sifted_at w).symm.trans m), by rw [w]; rfl⟩
  rw [b.2] at m; obtain ⟨y, n, w⟩ := List.mem_filterMap.1 m; obtain ⟨j, c, rfl⟩ := Option.map_eq_some_iff.1 w
  rw [sifted_at c]; exact asked y n
/-- Modes and files read anew. -/
theorem Shows.mapped {below : ServiceView (atop I M P F I.Package)} {view} (k : Shows (I := atop I M P F I.Package) ask piece seat below view) (m : M → F → I.Mode) (f : M → F → I.BatchFile) (p : P → I.Published) :
    Shows ask piece seat { below with published := p below.published, batches := below.batches.map fun s => (m s.1 s.2.1, f s.1 s.2.1, s.2.2) } { view with published := p view.published, batches := view.batches.map fun s => (m s.1 s.2.1, f s.1 s.2.1, s.2.2) } :=
  let ⟨head, all, long, made, rest⟩ := k; ⟨congrArg (Prod.map id p) head, all, long.trans (List.length_map _).symm, by simp only [made, List.map_zipWith, List.zipWith_map_left]; rfl, rest⟩
theorem Shows.asRun {below : ServiceView (naming I)} {view} (k : Shows (I := naming I) ask piece seat below view) : Shows ask piece seat (asRun below) (asRun (I := I.withBits X) view) := by
  simp only [KL.asRun, List.map_map]; exact Shows.mapped (I := I) k (fun _ f => f.1) (fun _ f => f.2) id
theorem packed (l : List (ClientRequest × Option I.Package)) (o : ℕ → Option X) : (((l.map fun own => (own.1, own.2, (own.2.bind seat).bind o)).map fun own => (own.1, own.2.1.map (·, own.2.2))).filterMap fun own => own.2.map (own.1, ·)) =
    (l.filterMap fun own => own.2.map (own.1, ·)).map fun own => (own.1, own.2, (seat own.2).bind o) := by
  simp only [List.map_map, List.filterMap_map, List.map_filterMap]; exact congrArg (List.filterMap · l) (funext fun | (_, none) | (_, .some _) => rfl)
theorem Shows.left {below : ServiceView (trying I)} {view} (k : Shows (I := trying I) ask piece (·.bind seat) below view) : Shows ask piece seat (whatLeft below) (whatLeft (I := I.withBits X) view.inside) := by
  have e {I} (v : ServiceView (trying I)) : (whatLeft v).parts = v.parts.filterMap fun e => (placed (v.batches.map (·.2.1.isSome)) e.1).map (·, e.2) := congrArg (List.filterMap · _) (funext fun e => by
    simp only [placed, List.getElem?_map, ← List.map_take, List.count_eq_countP, List.countP_map, comp_def, beq_true]
    obtain _ | ⟨_, _ | _, _⟩ := v.batches[e.1]? <;> simp)
  exact Shows.passed (I := I) k _ _ (fun | (_, none, _), _ => rfl | (_, .some _, l), o => congrArg (fun l => some (_, _, l)) (packed l o)) (fun _ f => f.isSome) (fun _ _ => Option.isSome_map.symm) k.1 ⟨rfl, List.filterMap_map⟩
    ⟨e _, (e _).trans (by simp only [ServiceView.inside, List.map_map]; rfl)⟩
theorem Shows.released {W most} {below : ServiceView (holding I W)} {view} (k : Shows (I := holding I W) ask piece (·.bind seat) below view) (agree : AllAgree most below) : Shows ask piece seat (released below) (released (I := I.withBits X) view.inside) := by
  refine Shows.passed (I := I) k _ _ ?_ (fun _ f => f.isLeft) (fun s m => ?_) k.1 ⟨rfl, List.filterMap_map⟩ ⟨rfl, by simp only [Withheld.released, ServiceView.inside, List.map_map]; rfl⟩
  · rintro ⟨_ | _ | _ | _ | _, _ | _, l⟩ o <;> first | rfl | exact congrArg (fun l => some (_, _, l)) (packed l o)
  obtain ⟨t, e⟩ := List.getElem?_of_mem m; have := agree t s e
  obtain ⟨_ | _ | _ | _ | _, _ | _, l⟩ := s <;> first | rfl | cases this
theorem Shows.untied {K} {below : ServiceView (I.retied K)} {view} (k : Shows (I := I.retied K) ask piece seat below view) : Shows ask piece seat below.untied (ServiceView.untied (I := I.withBits X) view) :=
  Shows.passed (I := I) k _ _ (fun | (.inl _, _), _ | (.inr _, _), _ => rfl) (fun m _ => m.isLeft) (fun | (.inl _, _), _ | (.inr _, _), _ => rfl) k.1 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
theorem Shows.came [Inhabited I.Package] {ι Y} [Nonempty Y] {see : I.Published → List I.BatchFile → ι → Y} {below : ServiceView (I.coming ι Y)} {view} (k : Shows (I := I.coming ι Y) ask piece seat below view) {A B} (a : Came see A below)
    (step : ∀ u v, A u → Shows ask piece seat u v → B v) : Came (I := I.withBits X) see B view := by
  obtain ⟨p, a, b⟩ := a; have e := Shows.flags (I := I) k Prod.mk
  refine ⟨p, step _ _ a (Shows.passed (I := I) k _ _ (fun | (.inl _, .inl _, _), _ | (.inl _, .inr _, _), _ | (.inr _, _), _ => rfl) (fun m _ => m.isLeft) (fun s m => ?_) (congrArg (·.1, p) k.1) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩), fun t s m => ?_⟩
  · obtain ⟨t, e⟩ := List.getElem?_of_mem m; have := b t s e
    obtain ⟨_ | _, _ | _, l⟩ := s <;> first | rfl | cases this
  have c := congrArg (·[t]?) e; simp only [List.getElem?_map, m] at c
  obtain ⟨s', m', c⟩ := Option.map_eq_some_iff.1 c.symm; obtain ⟨c, c'⟩ := Prod.mk.inj c
  have d := congrArg (fun l => (l.take t).filterMap (·.2.getLeft?)) e; simp only [← List.map_take, List.filterMap_map] at d
  have := b t s' m'; rw [c, c'] at this; exact (show VerifiableInference.filesOf (I := I.withBits X) (view.batches.take t) = VerifiableInference.filesOf (below.batches.take t) from d) ▸ this
theorem Shows.begun [Inhabited I.Package] {n} {M : Fin n → Type} {below : ServiceView (I.begun M)} {view} (k : Shows (I := I.begun M) ask piece seat below view) {A B} (a : Begun A below)
    (step : ∀ u v, A u → Shows (I := I.kits M) ask piece seat u v → B v) : Begun (I := I.withBits X) B view := by
  obtain ⟨p, a, b⟩ := a; have e := Shows.flags (I := I.kits M) k Prod.mk
  refine ⟨p, step _ _ a (Shows.passed (I := I.kits M) k _ _ (fun | (.inl _, .inl _, _), _ | (.inl _, .inr _, _), _ | (.inr _, _), _ => rfl) (fun m _ => m.isLeft) (fun s m => ?_) (congrArg (·.1, p) k.1) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩), fun s m => ?_⟩
  · have := b s m; obtain ⟨_ | _, _ | _, l⟩ := s <;> first | rfl | cases this
  obtain ⟨s', m', c⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem m :); obtain ⟨c, c'⟩ := Prod.mk.inj c
  have := b s' m'; rwa [c, c'] at this
end FlashProve.Compiler.Bits
