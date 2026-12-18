-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on tables and weights leave the descent. -/
import Direct.DescentHandMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open TermOf Finset
variable [Setting] [Walk] {I : Order} {lucky : Prop} (Φ : Floor I lucky) {d : Descent.V} {w : W} {r : Rider}
  {c : ℚ} {a : Atom.V} {vs : Axes} {fs : List FactorV} (h : TermOf.Good (⟨c, (a, vs) :: fs⟩ : TermV)) (n : vs.Nodup)
abbrev Weighing (p : TermV) : Prop := p.Good ∧ AllShown p.factors
theorem _root_.Readable.Again.open {p q} (a : Again p q) (h : Weighing p) : Weighing q := ⟨a.good h.1, a.shown h.2⟩
theorem _root_.Readable.Atom.V.Fine.pos (g : a.Fine) : ∀ v ∈ Atom.sized.V a, 0 < v.size := fun _ m => ((g.axes _ (g.bare ▸ mem_bare m)).1 :)
include h in
theorem head_pos : 0 < volume vs ∧ Unmasked vs := have k v (m : v ∈ vs) := h.pos v (mem_varsV.2 ⟨_, List.mem_cons_self, m⟩)
  ⟨List.prod_pos (List.forall_mem_map.2 fun v m => (k v m).1), fun v m => (k v m).2⟩
theorem vector_alike {s t : TermV} {A i tidy} (g : Weighing s) (k : Weighing t) (e : s.coef = t.coef ∧ s.factors.isPerm t.factors) (n : A.Nodup)
    (lt : i < volume A) : vector.V s A i tidy = vector.V t A i tidy := by
  obtain ⟨η, r, -, rfl⟩ := exists_index n .zero lt; have q := isPerm_val (θ := 0) g.1.goods k.1.goods e.2
  rw [vector_at (θ := 0) g.1 g.2 n (by omega) r, vector_at (θ := 0) k.1 k.2 n (by omega) r, val_eq, val_eq, e.1, q.1]
  exact sumOn_same nodup_others nodup_others fun v => by simp only [mem_remove, vars.V, q.2]
include Φ
theorem goes_again {ps : List TermV} {name} (g : ∀ p ∈ ps, p.Good) (s : StandsOn I d w r) : Goes (ps.mapM fun x => StateT.lift (fromP (again.V x name))) d w
    fun us d' w' => List.Forall₂ Again ps us ∧ d' = d ∧ StandsOn I d w' r :=
  .mapM_each (fun d' w' => d' = d ∧ StandsOn I d w' r) _ ⟨rfl, s⟩ fun p m _ _ ⟨e, s⟩ => Φ.make (makes_again (g p m)) (e ▸ s) fun _ _ a s => ⟨a, e, e ▸ s⟩
theorem goes_shared {g : Grid.V} {p q} (hp : Weighing p) (hq : Weighing q) (n : (g.along ++ g.lanes).Nodup)
    (fit : volume g.along = g.table.A ∧ volume g.lanes = 32) (s : StandsOn I d w r) :
    Goes (sharedRowValues.V g p q) d w fun z d' w' => d.Like d' ∧ StandsOn I d' w' r ∧
      (z, g.table.slab.read Setting.parameters.cards (vector.V p g.along · false * vector.V q g.lanes · false)) ∈ d'.readings := by
  unfold sharedRowValues.V; refine .bind (.get ?_); cases e : List.find? _ d.shared with
  | none => exact .bind (.lift (Walk.mono (Φ.rows s.2.2) fun z w i => .modifyGet ⟨⟨_, _, _, _, rfl⟩,
      ⟨{ s.1 with shared := List.forall_mem_cons.2 ⟨⟨hp, hq⟩, s.1.shared⟩ }, { s.2.1 with }, i⟩, List.mem_cons_self⟩))
  | some x =>
    have m := List.mem_of_find?_eq_some e; obtain ⟨frame, a, b⟩ := of_decide_eq_true (List.find?_some e :)
    refine .pure ⟨.refl, s, List.mem_map.2 ⟨x, m, ?_⟩⟩
    simp only [Grid.cut.V, List.cons_append, Prod.mk.injEq, List.cons.injEq] at frame
    simp only [Table.V.slab, frame]; refine congrArg _ (funext fun θ => congrArg (KL.clip _) (funext fun l => ?_))
    refine sum_congr rfl fun i x => sum_congr rfl fun j y => ?_
    beta_reduce; rw [vector_alike (s.1.shared _ m).1 hp a n.of_append_left (fit.1 ▸ mem_range.1 x),
      vector_alike (s.1.shared _ m).2 hq b n.of_append_right (fit.2 ▸ mem_range.1 y)]
include h n
omit n in
theorem goes_parted {A groups} (perm : (A :: groups).flatten.Perm vs) (s : StandsOn I d w r) : Goes (parted.V ⟨c, (a, vs) :: fs⟩ (A :: groups)) d w
    fun ps d' w' => d' = d ∧ StandsOn I d w' r ∧ ps.length = groups.length + 1 ∧ (∀ p ∈ ps, Weighing p) ∧ ∀ θ η, InRange η →
      ((A :: groups).zipWith (val θ · · η) ps).prod = ind (Opened True (Atom.sized.V a) (vs.map η)) * val θ vs ⟨c, fs⟩ η := by
  unfold parted.V unevaluated.V; extract_lets has ws parts
  have sub : ∀ x ∈ parts, x.2 ⊆ ws.flatten := fun x m => by
    obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 m; exact List.filter_sublist.flatten.subset
  have fst : parts.map (·.1) = A :: groups := List.ext_getElem (by simp [parts]) fun _ _ _ => by simp only [parts, List.getElem_map, List.getElem_mapIdx]
  have good : ws.flatten ⊆ (a, vs) :: fs := fun f m => let ⟨_, k, m⟩ := List.mem_flatten.1 m; (List.mem_filter.1 (mem_grouped k m)).1
  have g : a.Fine := (h.atoms _ List.mem_cons_self).fine
  clear_value parts ws; goes; rename_i e
  refine Φ.make makes_evaluable s fun _ w k s => .bind (.require fun own => .pure ⟨rfl, s, by simpa using congrArg List.length fst, fun p m => ?_, fun θ η i => ?_⟩)
  · obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; have := sub _ (List.getElem_mem lt)
    exact ⟨under_good (h.sub (by split; exacts [h.coef, by simp]) fun _ m => good (this m)) (g.masks.sub (List.filter_subset_self _))
      fun v m => g.pos v (List.mem_filter.1 m).1, under_shown fun f m => k f (this m)⟩
  have alive : Opened True (Atom.sized.V a) (vs.map η) ↔ ∀ x ∈ parts, Alive (among (Atom.sized.V a) x.1) η := by
    obtain rfl | none : vs = a.axes ∨ a.masks.flatten = [] := of_decide_eq_true own; swap
    · have u : Unmasked (Atom.sized.V a) := unmasked_masked (List.flatten_eq_nil_iff.1 none)
      exact iff_of_true u.opened fun _ _ => u.alive.sub (List.filter_subset_self _)
    rw [← g.bare, opened_true trivial]
    refine ⟨fun l _ _ => l.sub (List.filter_subset_self _), fun l v m => ?_⟩
    obtain ⟨_, x, y⟩ := List.mem_flatten.1 (perm.symm.subset (g.bare ▸ mem_bare m)); obtain ⟨u, z, rfl⟩ := List.mem_map.1 (fst ▸ x)
    exact l u z v (List.mem_filter.2 ⟨m, decide_eq_true y⟩)
  have under (t : TermV) B := under_val (t := t) (θ := θ) (η := η) (A := among (Atom.sized.V a) B) (free := B)
    (List.forall_mem_map.2 fun v m => of_decide_eq_true (List.mem_filter.1 m).2)
  rw [val_coef, parted_val (h.sub (by simp) (List.subset_cons_self ..)) (fun x m => h.sub (by simp) fun _ k => good (sub x m k)) (fst ▸ perm)
    (of_decide_eq_true e).2 i, ← fst, alive, ← prod_ind, mul_left_comm, ← List.prod_map_mul]
  obtain _ | ⟨x, parts⟩ := parts; · cases fst
  have {f : Axes × List FactorV → TermV} (l : List _) : l.mapIdx (fun _ x => f x) = l.map f := by induction l <;> simp [*]
  simp [under, val_coef (c := c), this]; ring
theorem goes_claimForm {g planes} {coef : ℕ → ℕ → F} {const : ℕ → F} (e : planes ≤ g.table.width → ∀ θ is, a.val θ is =
    ind (Opened True (Atom.sized.V a) is) * (const (flat.V g.j1 is.tail) + ∑ k ∈ range planes, coef (flat.V g.j1 is.tail) k * g.bit θ is k))
    (s : StandsOn I d w fun θ => r θ + val θ [] ⟨c, (a, vs) :: fs⟩ 0) :
    Goes (claimForm.V ⟨c, (a, vs) :: fs⟩ g planes coef const) d w fun κ d' w' => d.Like d' ∧ StandsOn I d' w' (fun θ => r θ + κ) ∧ vs = Grid.axes.V g ∧
      ∀ θ, sumOn vs (fun η => ind (Opened True (Atom.sized.V a) (vs.map η)) * val θ vs ⟨c, fs⟩ η * const (index g.j1 η)) 0 = κ := by
  unfold claimForm.V; extract_lets R _ byRow; goes; rename_i k
  obtain ⟨ax, fit, le⟩ := of_decide_eq_true k; obtain rfl : vs = Grid.axes.V g := ax
  have perm : (R ++ (g.along ++ g.lanes)).Perm (Grid.axes.V g) := by
    simp only [R, Grid.axes.V, Grid.place.V, List.perm_iff_count, List.count_append, List.count_cons]; omega
  refine (goes_parted Φ h (by simpa using perm) s).mono ?_
  rintro (_ | ⟨u, _ | ⟨p, _ | ⟨q, _ | _⟩⟩⟩) _ w ⟨rfl, s, ⟨⟩, ok, val⟩
  simp only [List.forall_mem_cons] at ok
  refine (goes_again Φ (by simp [ok.1.1, ok.2.1.1, ok.2.2.1.1]) s).then ?_
  rintro _ _ w ⟨_ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, ⟨⟩⟩⟩⟩⟩, rfl, s⟩
  have nd := perm.nodup_iff.2 n
  have key θ n (le : n ≤ g.table.width) := ((sumOn_perm perm.symm).trans (sumOn_congr .zero fun η i _ => congrArg (· * _)
    ((val θ η i).symm.trans (by simp [a₁.val i, a₂.val i, a₃.val i])))).trans (form_sum (coef := coef) (const := const) (θ := θ) (a₁.open ok.1)
      (a₀.open ok.1) (fun _ _ i => (a₀.val i).trans (a₁.val i).symm) (a₂.open ok.2.1) (a₃.open ok.2.2.1) fit le rfl nd
      ((head_pos h).1.trans_eq (perm.map _).prod_eq.symm) fun v m => (head_pos h).2 v (perm.subset (List.mem_append_right _ m)))
  refine (goes_shared Φ (a₂.open ok.2.1) (a₃.open ok.2.2.1) nd.of_append_right ((of_decide_eq_true fit).2.imp_right And.left) s).then
    fun z _ w ⟨like, s, m⟩ => .bind (.lift (Walk.mono (Φ.claim m (by linear) (same_rider s.2.2 fun θ => ?_)) fun _ _ i =>
      .pure ⟨like, ⟨s.1, s.2.1, i⟩, rfl, fun θ => ?_⟩))
  · beta_reduce; rw [head_val n, add_right_comm _ (Descent.V.owed ..), add_left_inj, add_assoc, add_right_inj]
    refine Eq.trans (congrArg (sumOn _ · 0) (funext fun η => ?_)) (key θ _ le)
    simp [e le, Grid.axes.V, Grid.place.V, flat_map]; ring
  · simpa [byRow, overAll_sizes (η := 0) nd.of_append_left, sumOn_zero] using key θ 0 zero_le
omit h n
theorem adds_handOn {t : TermV} (h : t.Good) : Adds I (handOn.V t) (t.val · [] 0) := fun d w r s => by
  unfold handOn.V; refine .bind (.require fun k => ?_)
  obtain ⟨c, _ | ⟨⟨a, vs⟩, fs⟩⟩ := t; · cases (of_decide_eq_true k).1
  have n : vs.Nodup := (of_decide_eq_true k).2.2
  have g : a.Fine := (h.atoms _ List.mem_cons_self).fine
  simp only [List.head!_cons]; cases e : a.kind <;> dsimp only
  case form t f =>
    refine .bind (Φ.make makes_given_dense s fun y w ⟨_, hy⟩ s => (goes_claimForm Φ h n (fun le θ is => ?_) s).then ?_)
    · rw [atom_val_eq, e, Kind.V.val, ← sum_subset (range_mono le) fun p _ no => ?_]
      · refine congrArg (ind _ * ·) (congrArg _ (sum_congr rfl fun p m => ?_)); have m := mem_range.1 m
        rw [hy _ (.cons (Nat.le_sub_one_of_lt m) .nil)]; simp [KL.flat, KL.volume, m, cast_signed, residue, fraction_cast, Rat.num_div_den]
      · refine mul_eq_zero_of_left ?_ _
        rcases lookup_cases f.coefs p 0 with z | m; · rw [Form.coef, z.1, Rat.cast_zero]
        refine (no (mem_range.2 ?_)).elim
        rw [largest, List.foldl_max]; exact (List.le_max?_getD_of_mem (List.mem_map_of_mem (f := (·.1 + 1)) m)).trans (le_max_right ..)
    · rintro κ _ w ⟨k, s, -⟩; exact (Adds.lift (I := I) (fun _ _ _ => Φ.known) _ w r s).mono fun _ _ _ q => ⟨k.trans q.1, q.2⟩
  case varying t i y =>
    refine (goes_claimForm Φ h n (fun _ θ is => by rw [atom_val_eq, e]; rfl) s).then ?_
    clear k s; rintro κ _ w ⟨k, s, rfl, is⟩
    have none : Goes (StateT.modifyGet fun s => ((), { s with constants := κ :: s.constants })) _ w fun _ d' w' => d.Like d' ∧ StandsOn I d' w' r :=
      .modifyGet ⟨k.trans ⟨_, _, _, _, rfl⟩, { s.1 with }, { s.2.1 with }, same_rider s.2.2 fun θ => by simp [Descent.V.owed]; ring⟩
    rcases b : a.beside with _ | ⟨x, _ | _⟩; rotate_right
    iterate 2 exact none
    refine .bind (.require fun p => ?_); obtain ⟨plural, copy⟩ := of_decide_eq_true p
    have kind := g.kind; rw [e] at kind; obtain ⟨ax, -, B⟩ := kind; replace B := B x b
    obtain ⟨X, parts, -⟩ := Atom.V.good_iff.1 ((Atom.V.good_iff.1 (h.atoms _ List.mem_cons_self)).2.2 x (by simp [b]))
    have P : Proper x.axes := ⟨X.nodup, fun v m => ⟨B.axes v m, (X.axes v m).2⟩, fun v m => (X.axes v m).1⟩
    have fix {y : Tensor.V} {A j} (y₀ : y.Fair) (sub : A.Sublist (Atom.sized.V x)) : (Tensor.fix.V y A j).Fair := have := X.bare ▸ sub.map _
      ((Val.self (θ := 0) y₀).fix (P.of_sub (X.nodup.sublist this) this.subset) (X.masks.sub sub.subset)).1
    have fair : (x.const i).Fair := fix (fix ⟨P, parts, B.free⟩ (List.take_sublist ..)) (List.singleton_sublist.2 (by
      have : Atom.sized.V x ≠ [] := fun z => B.some (by rw [← X.bare, z]; rfl)
      rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast this)]; exact List.getLast_mem _))
    rw [← ax, ← g.bare] at is copy n ⊢
    have plain : Bare (Readable.bare (Atom.sized.V a)) := fun v m => ⟨of_decide_eq_true (List.all_eq_true.1 copy v m), unmasked_bare v m⟩
    have each θ p m := times_live (θ := θ) (h.sub h.coef (List.subset_cons_self ..)) (fair.terms p m) plain g.masks
      g.pos n
    refine (adds_addTerms Φ (List.forall_mem_map.2 fun p m => (each 0 p m).1) _ w r (s.congr fun θ => congrArg _ ?_)).mono fun _ _ _ q => ⟨k.trans q.1, q.2⟩
    refine (is θ).symm.trans (.symm (owed_eq.trans ?_))
    rw [List.map_map, List.map_congr_left fun p m => by exact (each θ p m).2, ← sumOn_listSum]
    refine sumOn_congr .zero fun η i _ => ?_
    rw [List.sum_map_mul_left, ← sumVal_eq, (Val.self fair).sumVal plain (fun v m _ => g.bare.symm ▸ B.within m) i, opened_true trivial,
      alive_many (by simpa [Atom.plural.V] using plural)]
    by_cases l : Alive (Atom.sized.V a) η; exacts [by rw [B.const θ η i l, flat_map'], by simp [l]]
  case named => exact have p := substitute_parts h (i := 0) (.inl ⟨_, e⟩); adds_addTerms Φ p.1 d w r (s.congr fun _ => congrArg _ p.owed.symm)
  case weight x part m l =>
    refine .bind (.get ?_); cases z : Option.bind _ _; swap
    · obtain ⟨q, y, z⟩ := Option.bind_eq_some_iff.1 z
      exact Adds.lift (I := I) (fun _ _ _ => s.2.1.tiles x q y _ z _ _ _ ⟨h, ⟨_, _, _, e⟩, of_decide_eq_true k⟩) d w r s
    rw [Option.elim]; simp only [List.splitAt_eq]
    have a₁ := List.take_append_drop (vs.length - l) vs; have a₂ := List.take_append_drop m (vs.take (vs.length - l))
    generalize (vs.take (vs.length - l)).take m = rows, (vs.take (vs.length - l)).drop m = lines, vs.drop (vs.length - l) = line at *
    generalize vs.take (vs.length - l) = others at *; subst a₂ a₁
    refine (goes_parted Φ h (by simp) s).then ?_
    rintro (_ | ⟨p, _ | ⟨q, _ | _⟩⟩) _ w ⟨rfl, s, ⟨⟩, ok, val⟩
    simp only [List.forall_mem_cons] at ok
    refine (goes_again Φ (by simp [ok.1.1, ok.2.1.1]) s).then ?_
    rintro _ _ w ⟨_ | ⟨a₁, _ | ⟨a₂, ⟨⟩⟩⟩, rfl, s⟩; unfold claimRows.V; goes; rename_i dvd
    cases z : (Descent.V.commitments _)[x]?; · exact .fail
    refine Adds.lift (I := I) (fun _ _ _ => s.2.1.rows x _ z part _ _ _ _ _ _ rfl rfl) _ w r (s.congr fun θ => congrArg _ ?_)
    refine (head_val n).trans (.trans (sumOn_congr .zero fun η i _ => ?_) (weights_sum (θ := θ) (a₁.open ok.1) (a₂.open ok.2.1) (θ x [part, ·]) n
      (head_pos h).1 (Nat.mul_div_cancel' (of_decide_eq_true dvd)).symm))
    have := val θ η i; simp only [List.zipWith, List.prod_cons, List.prod_nil, mul_one] at this
    rw [a₁.val i, a₂.val i, this, atom_val_eq, e]
    simp only [Kind.V.val, Kind.V.Whole, Atom.sized.V, ← flat_map', flat.V, ← (h.vars _ List.mem_cons_self).1]; simp; ring
  all_goals exact .fail
end Readable.Direct
