-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LaterMore.lean: more simulators that make a client's file late: after a first program, and programs side by side. -/
import KL.LaterCompiled
import KL.Sealed
import KL.JointAll
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Later
open VerifiableInference Function Star
local notation "Table" => VerifiableInference.Table
variable {A B N C L X Report : Type} {I : Interface}
section
variable {S : ServiceSimulator I A B} (O : Opening S N C) {join : I.Mode → N → List C → A}
/-- Another start. -/
def begun (start : ℕ → PMF (Commitment × X × S.State)) : Opening (I := { I with Published := X }) ⟨S.State, start, S.query, S.batch, S.part⟩ N C := ⟨O.Mark, O.draft, O.lay⟩
def labelled (carrier : Carrier I.Mode L) : Opening (S.grading carrier) N (L × C) :=
  ⟨O.Mark, fun σ m n => (O.draft σ m n).map fun z => (z.1, fun i u => z.2.1 i (carrier.write m u.2.1 u.1, u.2.2), z.2.2), O.lay⟩
variable {O} (g : Good O join)
def Good.begun {start : ℕ → PMF (Commitment × X × S.State)} : Good (begun O start) join := { g with }
def Good.labelled {carrier : Carrier I.Mode L} : Good (labelled O carrier) fun m n c => (c.map (·.1), join m n (c.map (·.2))) :=
  { g with
    batch l σ τ m n x r := by
      refine .of ((g.batch l σ τ m n (x.map fun u => (carrier.write m u.2.1 u.1, u.2.2)) r).map (f := id) (g := fun b => ((b.1.1, fun i u => b.1.2.1 i (carrier.write m u.2.1 u.1, u.2.2), b.1.2.2), b.2)) fun a b k => ?_) ?_ ?_
      · exact ⟨k.1, List.length_map _ ▸ k.2.1, k.2.2⟩
      · simp [ServiceSimulator.grading, PMF.map_id, comp_def]
      · simp only [whole, Later.labelled, PMF.bind_map, PMF.map_bind, PMF.map_comp, List.zipIdx_map, List.map_map]; rfl
    rare τ m n z u i x := let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ g.rare _ _ _ y v _ _ }
end

/-! ## After a first program -/
section
variable {first : RandomizedOracleAlgorithm X} {S : X → Table → ServiceSimulator I A B} (Q : ∀ x T, Opening (S x T) N C) {join : I.Mode → N → List C → A}
def after : Opening (ServiceSimulator.after first S) N C :=
  ⟨Σ c : X × Table, (Q c.1 c.2).Mark, fun σ m k => ((Q _ _).draft σ.2 m k).map fun z => (z.1, fun i u => (z.2.1 i u).map (Prod.map id (⟨σ.1, ·⟩)), ⟨σ.1, z.2.2⟩), fun σ m => if h : m.1 = σ.1 then ⟨σ.1, (Q _ _).lay σ.2 (h ▸ m.2)⟩ else σ⟩
variable {Q}
def Good.after (g : ∀ x T, Good (Q x T) join) : Good (after (first := first) Q) join where
  inputs m := (g _ _).inputs m.2
  Ahead l σ τ := ∃ c l' σ' τ', l = l'.map (⟨c, ·⟩) ∧ σ = ⟨c, σ'⟩ ∧ τ = ⟨c, τ'⟩ ∧ (g _ _).Ahead l' σ' τ'
  start σ := ⟨_, [], _, _, rfl, rfl, rfl, (g _ _).start _⟩
  sealed := by rintro _ _ _ ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩; exact List.forall_mem_map.2 ((g _ _).sealed _ _ _ r)
  query := by rintro _ _ _ y ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩ u; exact ((g _ _).query _ _ _ y r fun m a => u _ (List.mem_map_of_mem a)).map fun _ _ k => ⟨k.1, c, l, _, _, rfl, rfl, rfl, k.2⟩
  part := by rintro _ _ _ k a t ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩; exact ((g _ _).part _ _ _ k a t r).map fun _ _ k => ⟨k.1, c, l, _, _, rfl, rfl, rfl, k.2⟩
  batch := by
    rintro _ _ _ m k x ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩
    refine .of (.map (g := fun b => ((b.1.1, fun i u => (b.1.2.1 i u).map (Prod.map id (⟨c, ·⟩)), ⟨c, b.1.2.2⟩), b.2.map (Prod.map id (⟨c, ·⟩)))) ((g _ _).batch l σ τ m k x r)
      fun a b k => ⟨k.1, k.2.1.trans (by simp), c, _, _, _, by simp, rfl, rfl, k.2.2⟩) rfl ?_
    simp only [whole, Later.after, PMF.bind_map, PMF.map_bind, comp_def, draws_seats, PMF.map_comp]
  lay := by
    rintro _ _ _ _ _ ⟨c, l, σ, τ, e, rfl, rfl, r⟩ u
    obtain ⟨a, b, rfl, rfl, e'⟩ := List.map_eq_append_iff.1 e.symm
    obtain ⟨m, b, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e'
    exact ⟨c, a ++ b, _, _, List.map_append.symm, rfl, dif_pos rfl, (g _ _).lay _ _ _ _ _ r fun m a => u _ (List.mem_map_of_mem a)⟩
  rare τ m n z u i x := let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ .map ((g _ _).rare _ _ _ y v _ _)
end

/-! ## Programs side by side -/
/-- The values lie in the program's state alone. -/
def Apart {P : Program I A B} {O : Opening P.simulator N C} {join} (g : Good O join) : Prop :=
  ∀ l σ τ, g.Ahead l σ τ → σ.2 = τ.2 ∧ (∀ T, g.Ahead l (σ.1, T) (τ.1, T)) ∧ ∀ y, (∀ m ∈ l, y ∉ g.inputs m) → P.laid σ.1 y = P.laid τ.1 y
theorem ask_over {P : Program I A B} {σ τ T y} (e : P.laid σ y = P.laid τ y) : Over (P.simulator.query (σ, T) y) (P.simulator.query (τ, T) y) fun a b => a.1 = b.1 ∧ ∃ T, a.2 = (σ, T) ∧ b.2 = (τ, T) := by
  simp only [Program.simulator, e]
  cases P.laid τ y
  exacts [.map (R := fun a b => a.1.1 = b.1.1 ∧ a.2 = b.2 ∧ a.1.2 = σ ∧ b.1.2 = τ) (.both fun _ => .pure ⟨rfl, rfl, rfl, rfl⟩) (by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩; exact ⟨rfl, _, rfl, rfl⟩),
    .of (.pure (by exact ⟨rfl, _, rfl, rfl⟩)) (PMF.pure_map ..) (PMF.pure_map ..)]
section
variable {n : ℕ} {M : Fin n → Type} {P : ∀ i, Program (I.moded (M i)) A B} (Q : ∀ i, Opening (P i).simulator N C) {join : ∀ i, M i → N → List C → A}
def all : Opening (Program.all P).simulator N C :=
  ⟨Σ i, (Q i).Mark, fun σ m k => ((Q m.1).draft (σ.1.1 m.1, σ.2) m.2 k).map fun z => (z.1, fun i u => (z.2.1 i u).map (Prod.map id (⟨m.1, ·⟩)), (update σ.1.1 m.1 z.2.2.1, σ.1.2 ++ [m.1]), z.2.2.2),
    fun σ m => ((update σ.1.1 m.1 ((Q m.1).lay (σ.1.1 m.1, σ.2) m.2).1, σ.1.2), σ.2)⟩
def own {α : Fin n → Type} (i) (l : List (Σ i, α i)) : List (α i) := l.filterMap fun m => if h : m.1 = i then some (h ▸ m.2) else none
theorem mem_own {α : Fin n → Type} {i} {l : List (Σ i, α i)} {x} : x ∈ own i l ↔ ⟨i, x⟩ ∈ l := List.mem_filterMap.trans
  ⟨by rintro ⟨⟨j, y⟩, m, e⟩; split at e; exacts [by rename_i h; cases h; cases e; exact m, nomatch e], fun m => ⟨_, m, dif_pos rfl⟩⟩
theorem own_more {α : Fin n → Type} (i) (l : List (Σ i, α i)) (x : List (α i)) (l') : own i (l ++ (x.map (⟨i, ·⟩) ++ l')) = own i l ++ (x ++ own i l') ∧ ∀ j ≠ i, own j (l ++ (x.map (⟨i, ·⟩) ++ l')) = own j (l ++ l') :=
  ⟨by simp [own, List.filterMap_map, comp_def], fun j ne => by simp [own, List.filterMap_map, ne.symm]⟩
variable {Q}
def Good.all (g : ∀ i, Good (Q i) (join i)) (apart : ∀ i, Apart (g i)) : Good (all Q) fun m => join m.1 m.2 :=
  have step {l l' : List (Σ i, (Q i).Mark)} {σ τ : ∀ i, (P i).State} {T i a b} (r : ∀ j, (g j).Ahead (own j l) (σ j, T) (τ j, T)) (k : (g i).Ahead (own i l') a b) (e : ∀ j ≠ i, own j l' = own j l) (j) :
      (g j).Ahead (own j l') (update σ i a.1 j, a.2) (update τ i b.1 j, a.2) := by
    by_cases c : j = i
    · subst c; rw [update_self, update_self]; exact (apart _ _ _ _ k).2.1 _
    · rw [update_of_ne c, update_of_ne c, e j c]; exact (apart _ _ _ _ (r j)).2.1 _
  { inputs m := (g m.1).inputs m.2
    Ahead l σ τ := σ.1.2 = τ.1.2 ∧ σ.2 = τ.2 ∧ ∀ i, (g i).Ahead (own i l) (σ.1.1 i, σ.2) (τ.1.1 i, σ.2)
    start σ := ⟨rfl, rfl, fun i => (g i).start _⟩
    sealed l σ τ r m a := (g m.1).sealed _ _ _ (r.2.2 m.1) _ (mem_own.2 a)
    query := by
      rintro l ⟨⟨σ, who⟩, T⟩ ⟨⟨τ, _⟩, _⟩ y ⟨⟨⟩, ⟨⟩, r⟩ u
      refine (ask_over (P := Program.all P) (σ := (σ, who)) (τ := (τ, who)) (congrArg (List.findSome? · _) (funext fun i => (apart _ _ _ _ (r i)).2.2 y fun m a => u _ (mem_own.1 a)))).mono ?_
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨e, T, ⟨⟩, ⟨⟩⟩
      exact ⟨e, rfl, rfl, fun i => (apart _ _ _ _ (r i)).2.1 _⟩
    part := by
      rintro l ⟨⟨σ, who⟩, T⟩ ⟨⟨τ, _⟩, _⟩ k a t ⟨⟨⟩, ⟨⟩, r⟩
      simp only [Program.simulator, Program.all]
      obtain _ | i := who[k]?
      · exact .of (.pure (by exact ⟨rfl, rfl, rfl, r⟩)) (PMF.pure_map ..) (PMF.pure_map ..)
      simp only [Option.elim_some, answeredBy_map', PMF.map_comp]
      refine .of (((g i).part _ _ _ _ a t (r i)).map (f := fun z => (z.1, (update σ i z.2.1, who), z.2.2)) (g := fun z => (z.1, (update τ i z.2.1, who), z.2.2)) fun a b k => ?_) (Eq.symm (PMF.map_comp ..)) (Eq.symm (PMF.map_comp ..))
      exact ⟨k.1, rfl, (apart _ _ _ _ k.2).1, step r k.2 fun _ _ => rfl⟩
    batch := by
      rintro l ⟨⟨σ, who⟩, T⟩ ⟨⟨τ, _⟩, _⟩ ⟨i, m⟩ k x ⟨⟨⟩, ⟨⟩, r⟩
      refine .of (((g i).batch _ _ _ m k x (r i)).map (f := fun z => (z.1, z.2.1, (update σ i z.2.2.1, who ++ [i]), z.2.2.2))
        (g := fun b => ((b.1.1, fun j u => (b.1.2.1 j u).map (Prod.map id (⟨i, ·⟩)), (update τ i b.1.2.2.1, who ++ [i]), b.1.2.2.2), b.2.map (Prod.map id (⟨i, ·⟩)))) fun a b k => ?_) ?_ ?_
      · have := own_more i l (b.2.map (·.2)) []
        simp only [List.append_nil, show own i [] = [] from rfl, List.map_map] at this
        erw [List.append_nil] at this
        refine ⟨k.1, k.2.1.trans (by simp), rfl, (apart _ _ _ _ k.2.2).1, ?_⟩
        dsimp only; erw [List.map_map]
        exact step r (this.1 ▸ k.2.2) this.2
      · simp only [Program.simulator, Program.all, answeredBy_map', PMF.map_comp]; rfl
      · simp only [whole, Later.all, PMF.bind_map, PMF.map_bind, comp_def, draws_seats, PMF.map_comp]; rfl
    lay := by
      rintro l ⟨i, m⟩ l' ⟨⟨σ, who⟩, T⟩ ⟨⟨τ, _⟩, _⟩ ⟨⟨⟩, ⟨⟩, r⟩ u
      have := own_more i l [m] l'
      have k := (g i).lay _ _ _ _ _ (this.1 ▸ r i) fun x a => u _ (mem_own.1 a)
      have := step (l' := l ++ l') r (List.filterMap_append ▸ k) fun j c => (this.2 j c).symm
      rw [update_eq_self] at this
      exact ⟨rfl, rfl, this⟩
    rare τ m n z u i x := let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ .map ((g _).rare _ _ _ y v _ _) }
end
def board (Note : Type) : Opening (Joint.boardProgram Note Report A B).simulator N C := ⟨Unit, fun σ _ _ => PMF.pure (none, fun _ _ => PMF.pure (none, ()), σ), fun σ _ => σ⟩
def board_good {Note join} : Good (board (Report := Report) (A := A) (B := B) (N := N) (C := C) Note) join where
  inputs _ := []
  Ahead _ := Eq
  start _ := rfl
  sealed := nofun
  query _ _ _ _ r _ := r ▸ (Over.refl _).mono fun _ _ e => e ▸ ⟨rfl, rfl⟩
  part _ _ _ _ _ _ r := r ▸ (Over.refl _).mono fun _ _ e => e ▸ ⟨rfl, rfl⟩
  batch _ _ _ _ _ x r := .of (.pure (by exact ⟨rfl, by simp, r⟩)) (PMF.pure_map ..) ((PMF.pure_bind ..).trans (idle ..))
  lay _ _ _ _ _ r _ := r
  rare _ _ _ z u _ _ := by cases (PMF.mem_support_pure_iff ..).1 u; exact .pure rfl
variable (Y : Node Report)
/-- As "linked", with the values apart from the drawn answers. -/
def program : Opening Y.program.simulator Unit Bool :=
  ⟨Points, fun σ m n => ((linked Y).draft (σ.1.2.1, σ.2, σ.1.2.2) m n).map fun z => (z.1, z.2.1, (σ.1.1, z.2.2.1, z.2.2.2.2), z.2.2.2.1), fun σ p => ((programAll σ.1.1 p, σ.1.2), σ.2)⟩
def program_good (h : ∀ r m, (Seated (Y.honest.seededTape m) fun t => Y.honest.strategy m Y.honest.blank r t []) ∧ ∀ k f, Seated (Y.honest.seededTape m) fun t => (Y.honest.afterLink Y.later k f).strategy m Y.honest.blank r t []) :
    Good (program Y) fun move _ c => move.map fun _ => (c, List.range c.length) where
  inputs := ins
  Ahead l σ τ := σ.2 = τ.2 ∧ Above l σ.1.1 τ.1.1 ∧ Near Y σ.1.2 τ.1.2
  start _ := ⟨rfl, ⟨rfl, nofun⟩, rfl, rfl, rfl⟩
  sealed _ _ _ r := r.2.1.2
  query := by
    rintro l ⟨σ, T⟩ ⟨τ, _⟩ y ⟨⟨⟩, r⟩ n
    refine (ask_over (P := Y.program) (r.1.at' n)).mono ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨e, T, ⟨⟩, ⟨⟩⟩
    exact ⟨e, rfl, r⟩
  part := by
    rintro l ⟨σ, T⟩ ⟨τ, _⟩ k _ t ⟨⟨⟩, r⟩
    simp only [Program.simulator, Node.program, answeredBy_map', PMF.map_comp]
    refine (bitCheck_near Y r.2 k t T T).map ?_
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨⟩, ⟨⟩, a, b, ⟨⟩, c⟩
    exact ⟨a, rfl, r.1.other c, b⟩
  batch := by
    rintro l ⟨⟨L, t, ⟨c, r⟩, a⟩, T⟩ ⟨⟨L', _, _, b⟩, _⟩ move _ x ⟨⟨⟩, u, ⟨⟩, ⟨⟩, v⟩
    simp only [Program.simulator, Node.program, Node.turn, whole, program, linked, answeredBy_map', PMF.map_comp, PMF.bind_map, comp_def]
    split; swap
    · erw [PMF.pure_map, PMF.pure_bind, idle]; exact .pure ⟨rfl, by simp, rfl, u.idle (by simp), rfl, rfl, v⟩
    obtain _ | m := move <;> simp only [Option.map, Option.elim, answeredBy_map', PMF.map_comp, PMF.bind_map, comp_def, idle, draws_seats]
    · refine (Over.refl _).map ?_
      rintro _ _ rfl
      exact ⟨rfl, by simp, rfl, u.idle (by simp), rfl, rfl, v⟩
    have fresh : Fresh (Y.protocol m).slots ((Y.core.draft (c, r) m).answeredBy Table.answer T) := by
      cases c; exacts [draft_fresh _ (h r m).1 _, draft_fresh (Y.honest.afterLink Y.later _ _) ((h r m).2 _ _) _]
    refine .of ((spread Y.core.toDrafter m _ fresh _ (nodup x)).map (g := fun z => ((some (.inl (shownOf z.1.1)),
      fun i u => (seat Y.core.toDrafter m (Y.protocol m).slots z.1.1 i u).map (Prod.map some id), (L', t ++ [.batch], (c, r), b ++ [(z.1.1, none)]), z.1.2), z.2.map (Prod.map some id))) ?_) rfl (by simp only [PMF.map_bind, PMF.map_comp]; rfl)
    rintro ⟨d, _⟩ ⟨⟨d', _⟩, _⟩ ⟨same, ⟨⟩, ⟨⟩⟩
    obtain ⟨p, q⟩ := fitted_eq Y.core.toDrafter m (Y.protocol m).slots d x
    exact ⟨(congrArg (some <| Sum.inl <| shownOf ·) same :), somes p, rfl, by dsimp only; erw [List.map_map (f := Prod.map some id)]; exact q ▸ u.more (made_sealed _ _ _ _ _), rfl, rfl, v.more same⟩
  lay _ _ _ _ _ r u := ⟨r.1, r.2.1.lay u, r.2.2⟩
  rare τ m n z u i x := let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ (linked_good Y h).rare _ _ _ y v _ _
end FlashProve.Compiler.Later
