-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on tables and weights leave the descent. -/
import Modular.DescentHandMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open TermOf Finset
variable [Setting] [Walk] {I : Order} {lucky : Prop} (Φ : Floor I lucky) {d : Descent.V} {w : W} {r : Rider}
  {c : ℚ} {a : Atom.V} {vs : Axes} {fs : List FactorV} (h : TermOf.Good (⟨c, (a, vs) :: fs⟩ : TermV)) (n : vs.Nodup)
theorem goes_again {ps : List TermV} {name Q} (g : ∀ p ∈ ps, p.Good) (q : Q ps d w) : Goes (ps.mapM fun x => StateT.lift (fromP (again.V x name))) d w Q :=
  (Goes.mapM_each (fun d' w' => d' = d ∧ w' = w) Eq ⟨rfl, rfl⟩ fun p m _ _ e => by rw [again_eq (g p m)]; exact .pure ⟨rfl, e⟩).mono <| by
    rintro _ _ _ ⟨e, rfl, rfl⟩; rw [List.forall₂_eq_eq_eq] at e; exact e ▸ q
include h in
theorem head_pos : 0 < volume vs ∧ Unmasked vs := have k v (m : v ∈ vs) := h.pos v (mem_varsV.2 ⟨_, List.mem_cons_self, m⟩)
  ⟨List.prod_pos (List.forall_mem_map.2 fun v m => (k v m).1), fun v m => (k v m).2⟩
omit [Walk] in
theorem vector_alike {s t : TermV} (g : s.Good ∧ AllShown s.factors) (k : t.Good ∧ AllShown t.factors) (e : s.coef = t.coef ∧ s.factors.isPerm t.factors) :
    vector.V s = vector.V t := by
  have sorted {s : TermV} (g : s.Good ∧ AllShown s.factors) (o) (at' tidy) : value.V ⟨s.coef, s.factors.sortBy o⟩ at' tidy = s.val 0 (at'.map (·.1)) (assign 0 at') :=
    have p := List.sortBy_perm s.factors o
    (value_eq (θ := 0) (η := 0) (g.1.sub g.1.coef p.subset) (fun f m => g.2 f (p.subset m)) ..).trans (congrFun (val_perm p) _)
  have q := isPerm_val (θ := 0) g.1.goods k.1.goods e.2
  have same A : s.val 0 A = t.val 0 A := by
    rw [val_eq, val_eq, e.1, q.1]; exact funext fun _ => sumOn_same nodup_others nodup_others fun v => by simp only [mem_remove, vars.V, q.2]
  funext A i tidy; simp only [vector.V, sorted g, sorted k, same]
include Φ
theorem goes_shared {g p q} (hp : p.Good ∧ AllShown p.factors) (hq : q.Good ∧ AllShown q.factors) (s : StandsOn I d w r) :
    Goes (sharedRowValues.V g p q) d w fun z d' w' => d.Like d' ∧ StandsOn I d' w' r ∧
      (z, g.table.slab.read Setting.parameters.cards (vector.V p g.along · false * vector.V q g.lanes · false)) ∈ d'.readings := by
  unfold sharedRowValues.V; refine .bind (.get ?_); cases e : List.find? _ d.shared with
  | none => exact .bind (.lift (Walk.mono (Φ.rows s.2.2) fun z w i => .modifyGet ⟨⟨_, _, _, _, rfl⟩,
      ⟨{ s.1 with shared := List.forall_mem_cons.2 ⟨⟨hp, hq⟩, s.1.shared⟩ }, s.2.1, i⟩, List.mem_cons_self⟩))
  | some x =>
    have m := List.mem_of_find?_eq_some e; obtain ⟨frame, a, b⟩ := of_decide_eq_true (List.find?_some e :)
    refine .pure ⟨.refl, s, List.mem_map.2 ⟨x, m, ?_⟩⟩
    simp only [Grid.cut.V, List.cons_append, Prod.mk.injEq, List.cons.injEq] at frame
    simp only [vector_alike (s.1.shared x m).1 hp a, vector_alike (s.1.shared x m).2 hq b, Table.V.slab, frame]
include h n
theorem goes_parted {A groups} (perm : (A :: groups).flatten.Perm vs) (s : StandsOn I d w r) : Goes (parted.V ⟨c, (a, vs) :: fs⟩ (A :: groups)) d w
    fun ps d' w' => d' = d ∧ StandsOn I d w' r ∧ ps.length = groups.length + 1 ∧ (∀ p ∈ ps, p.Good ∧ AllShown p.factors) ∧ ∀ θ, val θ [] ⟨c, (a, vs) :: fs⟩ 0 =
      sumOn (A :: groups).flatten (fun η => ((A :: groups).zipWith (val θ · · η) ps).prod * a.val θ (vs.map η)) 0 := by
  unfold parted.V unevaluated.V; extract_lets has ws parts
  have sub : ∀ x ∈ parts, x.2 ⊆ ws.flatten := fun x m => by
    obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 m; exact List.filter_sublist.flatten.subset
  have fst : parts.map (·.1) = A :: groups := List.ext_getElem (by simp [parts]) fun _ _ _ => by simp only [parts, List.getElem_map, List.getElem_mapIdx]
  have good : ws.flatten ⊆ (a, vs) :: fs := fun f m => let ⟨_, k, m⟩ := List.mem_flatten.1 m; (List.mem_filter.1 (mem_grouped k m)).1
  have u B : Unmasked (among (Atom.sized.V a) B) := fun v m => have g := h.atoms _ List.mem_cons_self
    (g.fine.axes v (g.sized ▸ (List.mem_filter.1 m).1)).2
  clear_value parts ws; goesM; rename_i e
  refine Φ.make makes_evaluable s fun _ w k s => .bind (.require fun _ => .pure ⟨rfl, s, by simpa using congrArg List.length fst, fun p m => ?_, fun θ => ?_⟩)
  · obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; have := sub _ (List.getElem_mem lt)
    erw [under_eq (u _)]; exact ⟨h.sub (by split; exacts [h.coef, by simp]) (fun _ m => good (this m)), fun f m => k f (this m)⟩
  rw [parted_val (h.sub (by simp) (List.subset_cons_self ..)) (fun x m => h.sub (by simp) fun _ k => good (sub x m k)) n (fst ▸ perm)
    (of_decide_eq_true e).2, ← fst]
  obtain _ | ⟨x, parts⟩ := parts; · cases fst
  have (l : List (Axes × List FactorV)) : l.mapIdx (fun _ x => (⟨1, x.2⟩ : TermV)) = l.map (⟨1, ·.2⟩) := by induction l <;> simp [*]
  simp [under_eq (u _), val_coef (c := c), mul_assoc, this]
theorem goes_claimForm {g planes} {coef : ℕ → ℕ → F} {const : ℕ → F} (e : planes ≤ g.table.width → ∀ θ is, a.val θ is =
    const (flat.V g.j1 is.tail) + ∑ k ∈ range planes, coef (flat.V g.j1 is.tail) k * g.bit θ is k)
    (s : StandsOn I d w fun θ => r θ + val θ [] ⟨c, (a, vs) :: fs⟩ 0) :
    Goes (claimForm.V ⟨c, (a, vs) :: fs⟩ g planes coef const) d w fun κ d' w' => d.Like d' ∧ StandsOn I d' w' fun θ => r θ + κ := by
  unfold claimForm.V; extract_lets R; goesM; rename_i k
  obtain ⟨ax, fit, le⟩ := of_decide_eq_true k; obtain rfl : vs = Grid.axes.V g := ax
  have perm : (R ++ (g.along ++ g.lanes)).Perm (Grid.axes.V g) := by
    simp only [R, Grid.axes.V, Grid.place.V, List.perm_iff_count, List.count_append, List.count_cons]; omega
  refine (goes_parted Φ h n (by simpa using perm) s).mono ?_
  rintro (_ | ⟨u, _ | ⟨p, _ | ⟨q, _ | _⟩⟩⟩) _ w ⟨rfl, s, ⟨⟩, ok, val⟩
  simp only [List.forall_mem_cons] at ok
  refine .bind (goes_again (by simp [ok]) ((goes_shared Φ ok.2.1 ok.2.2.1 s).then fun z _ w ⟨like, s, m⟩ => .bind (.lift (Walk.mono
    (Φ.claim m (by linearM) (same_rider s.2.2 fun θ => ?_)) fun _ _ i => .pure ⟨like, s.1, s.2.1, i⟩))))
  beta_reduce; rw [val, add_right_comm _ (Descent.V.owed ..), add_left_inj, add_assoc, add_right_inj]
  refine Eq.trans ?_ (form_sum (coef := coef) (const := const) (θ := θ) ok.1 ok.2.1 ok.2.2.1 fit le rfl (perm.nodup_iff.2 n)
    ((head_pos h).1.trans_eq (perm.map _).prod_eq.symm)
    fun v m => (head_pos h).2 v (perm.subset (List.mem_append_right _ m)))
  simp [R, e le, Grid.axes.V, Grid.place.V, flat_map]
omit h n
theorem adds_handOn {t : TermV} (h : t.Good) : Adds I (handOn.V t) (t.val · [] 0) := fun d w r s => by
  unfold handOn.V; refine .bind (.require fun k => ?_)
  obtain ⟨c, _ | ⟨⟨a, vs⟩, fs⟩⟩ := t; · cases (of_decide_eq_true k).1
  have n : vs.Nodup := (of_decide_eq_true k).2.2
  have g : a.Fine := (h.atoms _ List.mem_cons_self).fine
  simp only [List.head!_cons]; cases e : a.kind <;> dsimp only
  case form t f =>
    refine .bind (Φ.make makes_exactWeights s fun y w ⟨_, hy⟩ s => (goes_claimForm Φ h n (fun le θ is => ?_) s).then ?_)
    · rw [atom_val_eq, e, Kind.V.val, ← sum_subset (range_mono le) fun p _ no => ?_]
      · exact congrArg _ (sum_congr rfl fun p m => by rw [hy _ (mem_range.1 m)])
      · refine mul_eq_zero_of_left ?_ _
        rcases lookup_cases f.coefs p 0 with z | m; · rw [Form.coef, z.1, (by simp : ((0 : ℚ) : F) = 0)]
        refine (no (mem_range.2 ?_)).elim
        rw [largest, List.foldl_max]; exact (List.le_max?_getD_of_mem (List.mem_map_of_mem (f := (·.1 + 1)) m)).trans (le_max_right ..)
    · rintro κ _ w ⟨k, s⟩; exact (Adds.lift (I := I) (fun _ _ _ => Φ.known) _ w r s).mono fun _ _ _ q => ⟨k.trans q.1, q.2⟩
  case varying t i y =>
    refine (goes_claimForm Φ h n (fun _ θ is => by rw [atom_val_eq, e]; rfl) s).then ?_
    rintro κ _ w ⟨k, s⟩; rw [g.beside]
    exact .modifyGet ⟨k.trans ⟨_, _, _, _, rfl⟩, { s.1 with }, s.2.1, same_rider s.2.2 fun θ => by simp [Descent.V.owed]; ring⟩
  case named => exact have p := substitute_parts h (i := 0) (.inl ⟨_, e⟩); adds_addTerms Φ p.1 d w r (s.congr fun _ => congrArg _ p.owed.symm)
  case weight x part m l =>
    refine .bind (.get ?_); cases (Option.bind _ _ : Option Empty); swap; · exact ‹Empty›.elim
    rw [Option.elim]; simp only [List.splitAt_eq]
    have a₁ := List.take_append_drop (vs.length - l) vs; have a₂ := List.take_append_drop m (vs.take (vs.length - l))
    generalize (vs.take (vs.length - l)).take m = rows, (vs.take (vs.length - l)).drop m = lines, vs.drop (vs.length - l) = line at *
    generalize vs.take (vs.length - l) = others at *; subst a₂ a₁
    refine (goes_parted Φ h n (by simp) s).then ?_
    rintro (_ | ⟨p, _ | ⟨q, _ | _⟩⟩) _ w ⟨rfl, s, ⟨⟩, ok, val⟩
    simp only [List.forall_mem_cons] at ok
    refine .bind (goes_again (by simp [ok]) ?_); unfold claimRows.V; goesM; rename_i dvd
    cases z : (Descent.V.commitments _)[x]?; exacts [.fail, ‹Empty›.elim]
  all_goals exact .fail
end Readable.Direct.Mod
