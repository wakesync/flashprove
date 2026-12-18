-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The checked steps of a scan's ways keep values. -/
import Direct.Twins.MenuScan
import Direct.TensorAlgebra
import Direct.ScanMath
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Scan
open Direct hiding bare
open List TermOf Menu Hybrid
theorem swap_newName {T K G : Axes} (n : (G ++ K).Nodup) (sub : T ⊆ G) (nT : T.Nodup) (e : sizes T = sizes K) :
    Swap (newName (T ++ K) (K ++ T)) T K G ∧ ∀ v ∉ K, newName T K v = newName (T ++ K) (K ++ T) v := by
  have len : T.length = K.length := by simpa [sizes] using congrArg length e
  obtain ⟨nG, nK, d⟩ := nodup_append'.1 n
  have all : (T ++ K).map (newName (T ++ K) (K ++ T)) = K ++ T :=
    map_lookup_zip (nodup_append'.2 ⟨nT, nK, fun _ a => d (sub a)⟩) (by simp [add_comm]) id
  have fix v (h : v ∉ T ++ K) : newName (T ++ K) (K ++ T) v = v := (newName_cases ..).resolve_right fun m => h (of_mem_zip m).1
  rw [map_append] at all; obtain ⟨a, b⟩ := append_inj all (by simp [len])
  refine ⟨⟨fun v => ?_, fun v => (newName_cases ..).elim (congrArg _) fun m => (size_of_zip (by simp only [sizes, map_append] at e ⊢; rw [e]) m).symm,
    fix, sub, ?_⟩, fun v h => ?_⟩
  · by_cases m : v ∈ T ++ K; swap; · rw [fix v m, fix v m]
    generalize newName _ _ = σ at *; refine map_inj_left.1 (?_ : (T ++ K).map (σ ∘ σ) = (T ++ K).map id) v m
    rw [← map_map, map_append, a, b, map_append, a, b, map_id]
  · have p : G ~ T ++ G.removeAll T := (perm_ext_iff_of_nodup nG (nodup_append'.2 ⟨nT, nG.filter _, fun _ a b => (mem_remove.1 b).2 a⟩)).2
      fun v => by have := @sub v; rw [mem_append]; erw [mem_remove]; tauto
    refine ((p.append_right K).map _).trans (.trans ?_ (p.append_right K).symm)
    rw [map_append, map_append, a, b, map_congr_left (g := id) fun v m => fix v (by have := mem_remove.1 m; simpa [this] using d this.1), map_id]
    exact perm_iff_count.2 fun _ => by simp only [count_append]; omega
  · rw [newName, newName, zip_append len, lookup_append, lookup_eq_none_iff.2 fun p (m : p ∈ K.zip T) => bne_iff_ne.2 fun c : v = p.1 => h (c ▸ (of_mem_zip m).1),
      Option.or_none]
variable [Setting] {a b : Tensor.V} {x : Atom.V} {f g : Tabs F → Place → F} {A B : Axes} {θ : Tabs F} {η : Place}
def All (a : Tensor.V) (f : Tabs F → Place → F) : Prop := ∀ θ, Val a θ (f θ)
/-- The same with at most one term. -/
def One (a : Tensor.V) (f : Tabs F → Place → F) : Prop := a.terms.length ≤ 1 ∧ All a f
abbrev Own (a : Tensor.V) : Prop := One a (a.val ·)
theorem All.fair (h : All a f) : a.Fair := (h 0).1
theorem All.good (h : All x f) : x.Good := (fair_atom.1 h.fair).1
theorem All.own (h : All x f) : Own x := ⟨le_rfl, fun _ => .self h.fair⟩
theorem All.congr (h : All a f) (e : ∀ θ η, InRange η → f θ η = g θ η) : All a g := fun θ => (h θ).congr (e θ)
theorem own_atom (h : x.Good) (b : Bare A) (s : x.axes ⊆ A) : Own x := ⟨le_rfl, fun _ => .self (fair_atom.2 ⟨h, fun v m => (b v (s m)).1⟩)⟩
theorem reads (s : a.axes ⊆ A) : Reads (a.val θ) A := fun _ _ e => val_congr fun v m => e v (s m)
theorem One.mul (h : One a f) (k : One b g) : One (a * b) fun θ η => f θ η * g θ η := by
  refine ⟨?_, fun θ => (h.2 θ).mul' (k.2 θ) (.inr (.inr ⟨h.1, k.1⟩))⟩
  obtain ⟨_, _, _, -, e⟩ | e := mul_cases a b <;> rw [e]; · exact le_rfl
  rw [united, united, if_neg fun c => k.1.not_gt c.1, if_neg fun c => h.1.not_gt c.1]
  obtain _ | ⟨_, _ | _⟩ := a.terms, h.1 <;> simp_all [k.1]
theorem One.rename (h : One a f) (p : Bare A) (q : Bare B) (e : sizes A = sizes B) : One (Tensor.rename.V a A B) fun θ η => f θ (η ∘ newName A B) :=
  ⟨(length_map _).trans_le h.1, fun θ => (h.2 θ).rename p q fun _ => size_of_zip e⟩
theorem One.fix (h : One a f) (p : Proper A) {n} : Own (Tensor.fix.V a A n) := have u := p.2.1.unmasked; have q := u.bare.symm ▸ p
  ⟨fix_eq ▸ (length_map _).trans_le (One.mul ⟨le_rfl, fun _ => val_entryAt q u.fitted⟩ h).1, fun θ => .self ((h.2 θ).fix q u.fitted).1⟩
theorem absorb (h : x.Good) (e : Atom.sized.V x = A) (big : ∀ v ∈ A, 1 < v.size ∨ v.masks = []) :
    ind (Alive A η) * (x : Tensor.V).val θ η = (x : Tensor.V).val θ η := ind_mul fun n => by
  subst e; rw [val_atom, atom_val_eq, ind_neg (fun o => n ((opened_iff big).1 (by rw [h.fine.bare]; exact o))), zero_mul]
theorem all_sumOf {α} {l : List α} {t : α → Tensor.V} {f : α → Tabs F → Place → F} (h : ∀ q ∈ l, All (t q) (f q)) :
    All (sumOf.V (l.map t)) fun θ η => (l.map (f · θ η)).sum := fun θ => by
  have mem {v} : v ∈ ((l.map t).flatMap (·.axes)).eraseDups ↔ ∃ q ∈ l, v ∈ (t q).axes := by simp
  refine .intro ⟨nodup_eraseDups, fun v m => let ⟨q, a, b⟩ := mem.1 m; (h q a).fair.axes.2.1 v b, fun v m => let ⟨q, a, b⟩ := mem.1 m; (h q a).fair.axes.2.2 v b⟩
    (forall_mem_flatMap.2 (forall_mem_map.2 fun q a s m => ((h q a).fair.within s m).imp_right fun k v c z => mem.2 ⟨q, a, k v c z⟩)) (Subset.refl _) fun η r => ?_
  rw [map_flatMap, flatMap_def, sum_flatten, map_map, map_map]
  exact congrArg _ (map_congr_left fun q m => (h q m θ).sum r)
theorem all_two (h : All a f) (k : All b g) : All (sumOf.V [a, b]) fun θ η => f θ η + g θ η := by
  simpa using all_sumOf (l := [(a, f), (b, g)]) (t := (·.1)) (f := (·.2)) (by simp [*])
theorem all_three {c e} (h : All a f) (k : All b g) (l : All c e) : All (sumOf.V [a, b, c]) fun θ η => f θ η + (g θ η + e θ η) := by
  simpa using all_sumOf (l := [(a, f), (b, g), (c, e)]) (t := (·.1)) (f := (·.2)) (by simp [*])
theorem makes_sumOver (h : All a f) (p : Proper (bare A)) : Makes (sumOver.V a A) fun y => y = Tensor.summed.V a (bare A) ∧ All y fun θ => sumOn (bare A) (f θ) :=
  Makes.require.bind fun _ k => .pure ⟨summed_bare, fun θ => summed_bare ▸ (h θ).summed' p.1 p.2.1 fun η r v i big m s => (h θ).dead r s.1.1 big fun y j => s.2 y j (by
    obtain ⟨w, c, rfl, d⟩ := (h.fair.bounds (all := false)).2 s
    simpa [within, bare] using all_eq_true.1 ((of_decide_eq_true (all_eq_true.1 k w (mem_filter.2 ⟨c, decide_eq_true i⟩))).resolve_left (ne_nil_of_mem d)) y j)⟩
theorem makes_over (h : All a f) (p : Proper A) : Makes (sumOver.V a A) fun y => y = Tensor.summed.V a A ∧ All y fun θ => sumOn A (f θ) := by
  have := makes_sumOver h (p.2.1.unmasked.bare.symm ▸ p); rwa [p.2.1.unmasked.bare] at this
/-- Terms in order with this sum. -/
def Sums (ts : List TermV) (c : Tabs F → F) : Prop := (∀ t ∈ ts, t.Good) ∧ ∀ θ, owed θ ts = c θ
theorem makes_whole (h : All a f) (n : A.Nodup) (e : ∀ v, v ∈ a.axes ↔ v ∈ A) : Makes (sumOver.V a a.axes) fun y => Sums y.terms fun θ => sumOn A (f θ) 0 :=
  (makes_over h h.fair.axes).mono fun y ⟨k, all⟩ => ⟨all.fair.terms, fun θ => by
    beta_reduce; rw [← sumOn_same h.fair.axes.1 n e, ← show _ = sumOn _ _ 0 from (all θ).2 0 .zero, Tensor.V.val, owed,
      eq_nil_iff_forall_not_mem.2 fun v (m : v ∈ y.axes) => ((mem_summed h.fair.axes.2.1).1 (k ▸ m)).elim fun a b => b a]⟩
theorem makes_opens (h : All x f) : Makes (opens.V x) fun y => y = ⟨x.axes, x.parts⟩ ∧ All y f :=
  Makes.require.bind fun _ k => .pure ⟨rfl, fun θ => by
    obtain ⟨p, q, k⟩ := of_decide_eq_true k
    refine ⟨⟨h.fair.axes, (Atom.V.good_iff.1 h.good).2.1, fun s i y j v c => ?_⟩, fun η r => ?_⟩
    · exact of_decide_eq_true (all_eq_true.1 (all_eq_true.1 k s i) v (mem_vars.2 ⟨y, j, c⟩))
    · rw [← (h θ).2 η r, val_atom, named_val h.good (.inl (by revert p; cases x.kind <;> simp)) r, q, ind_pos (h.fair.axes.2.1.unmasked.alive).many, one_mul]; rfl⟩
theorem makes_weighing (h : All a f) (k : All b g) : Makes (weighing.V a b) (All · fun θ η => f θ η * g θ η) :=
  Makes.require.bind fun _ e => .pure fun θ => (h θ).mul' (k θ) (.inl (of_decide_eq_true e))
theorem sub_of (h : within A B) : A ⊆ B := fun v m => of_decide_eq_true (all_eq_true.1 h v m)
/-- An atom on these axes. -/
def On (x : Atom.V) (A : Axes) (f : Tabs F → Place → F) : Prop := Atom.sized.V x = A ∧ All x fun θ η => ind (Alive A η) * f θ η
theorem On.axes (h : On x A f) : x.axes = bare A := h.1 ▸ h.2.good.fine.bare.symm
theorem makes_knownSum (h : All a f) (u : Fitted A) (p : Bare (bare A)) : Makes (known.V a A) fun x => a.axes ⊆ bare A ∧ On x A f :=
  Makes.require.bind fun _ e => have e := of_decide_eq_true e
    (makes_publicSum (fun t m => ⟨h.fair.terms t m, isEmpty_iff.2 (filter_eq_nil_iff.2 fun y j => by
      simpa [Atom.secret.V] using eq_nil_iff_forall_not_mem.2 fun i c => not_mem_nil (e.1 ▸ mem_reads.2 ⟨t, m, y, j, c⟩))⟩) u).mono fun x ⟨G, ax, val, _, s, _⟩ =>
    ⟨sub_of e.2, s, fun θ => ⟨fair_atom.2 ⟨G, fun v m => (p v (ax ▸ m)).1⟩, fun η r => by
      rw [val_atom, ax, val θ η r, (h θ).sumVal p (fun v m _ => sub_of e.2 m) r]⟩⟩
theorem All.marked (h : All x f) {s s' way l} (k : x.kind = .named s) (t : x.tag.number ≠ none) (b : ∀ y ∈ l, y.Good) :
    All ({ x with kind := .named s', way, beside := l } : Atom.V) f := fun θ => by
  have e θ : Atom.V.val θ { x with kind := .named s', way, beside := l } = x.val θ :=
    funext fun _ => atom_val_eq.trans (by rw [atom_val_eq (a := x), k]; rfl)
  obtain ⟨G, c⟩ := fair_atom.1 h.fair; obtain ⟨F, G⟩ := Atom.V.good_iff.1 G
  refine ⟨fair_atom.2 ⟨Atom.V.good_iff.2 ⟨{ F with
    parts := by simp only [e]; exact F.parts, reads := by simpa only [e] using F.reads, kind := trivial
    tagged := fun n => (F.tagged n).trans (funext fun _ => by simp only [Atom.V.core, e, k]), untagged := (absurd · t) }, G.1, b⟩, c⟩, fun η r => ?_⟩
  rw [← (h θ).2 η r, val_atom, val_atom, e]
theorem makes_stored (h : All a f) (u : Fitted A) (big : ∀ v ∈ A, 1 < v.size ∨ v.masks = []) {name} :
    Makes (stored.V name a A) fun x => On x A f ∧ x.kind = .named true ∧ x.tag.number ≠ none := fun _ =>
  (gives_stored' u).mono fun x _ _ ⟨p, _, ⟨_, _, e⟩, k⟩ => have all : All x _ := fun θ => by simpa only [alive_many big] using k θ _ (h θ)
    ⟨⟨p.2.1, all⟩, e ▸ rfl, fun n => by have := all.good.fine.untagged n; rwa [e] at this⟩
theorem makes_name (h : All a f) {l} (b : ∀ y ∈ l, y.Good) : Makes (name.V a l) fun x => x.axes = a.axes ∧ All x f :=
  have u := h.fair.axes.2.1.unmasked
  (makes_stored h u.fitted fun v m => .inr (u v m)).bind fun x ⟨p, k, t⟩ => .pure ⟨p.axes.trans u.bare, by
    have := (p.2.marked (s' := true) (way := x.way) k t b).congr (g := f) fun _ _ _ => by rw [ind_pos u.alive, one_mul]
    rwa [← k] at this⟩
theorem own_apart {t : TermV} (h : t.Good) (p : Proper A) :
    One ⟨A.filter (· ∈ vars.V t), [times.V ⟨1, []⟩ t (A.zip A) 1]⟩ (t.val · A) := ⟨le_rfl, fun θ => by
  let σ (v : Axis) : Axis := if v ∈ A then v else { v with copy := v.copy + 1 }
  have e : times.V ⟨1, []⟩ t (A.zip A) 1 = renamed.V t σ := by simp only [TermOf.times.V, lookup_diagonal, one_mul]; rfl
  have back v (k : (σ v).copy = 0) : v ∈ A := by_contra fun n => by simp [σ, n] at k
  obtain ⟨G, val⟩ := renamed_val (θ := θ) (free := A) h (σ := σ) (fun v m => by have := (h.pos v m).2; simp only [σ]; split <;> simp [this])
    (fun u _ v _ c => by
      by_cases i : u ∈ A
      · have j := back v (c ▸ by simp [σ, i, (p.2.1 u i).1]); simpa [σ, i, j] using c
      · have j : v ∉ A := fun j => i (back u (c ▸ by simp [σ, j, (p.2.1 v j).1])); cases u; cases v; simpa [σ, i, j] using c)
    fun v _ => ⟨fun m => if_pos m, fun m => back v (p.2.1 _ m).1⟩
  have w v (m : v ∈ vars.V (renamed.V t σ)) (z : v.copy = 0) : v ∈ A.filter (· ∈ vars.V t) := by
    obtain ⟨u, i, rfl⟩ := mem_renamed.1 m; simp [σ, back u z, i]
  rw [e]; refine .intro (p.of_sub (p.1.filter _) (filter_subset_self _)) (forall_mem_singleton.2 ⟨G, w⟩) (Subset.refl _) fun η _ => ?_
  simp [← val, val_closed p.2.1 fun v m z => (mem_filter.1 (w v m z)).1]⟩
/-- The claim is the sum of both weights times its secret. -/
structure Parted (t : TermV) (x : Atom.V) (these off : Axes) (y : Tensor.V × Tensor.V) : Prop where
  (one : Own y.1) (two : Own y.2) (first : ∀ v ∈ y.1.axes, v ∈ x.axes ∧ v ∉ off) (second : ∀ v ∈ y.2.axes, v ∈ x.axes ∧ v ∉ bare these)
  val : ∀ θ, t.val θ [] 0 = sumOn x.axes (fun η => y.1.val θ η * y.2.val θ η * (x : Tensor.V).val θ η) 0
/-- A claim on x. -/
def Claims (t : TermV) (x : Atom.V) : Prop := t.Good ∧ ∃ y fs, t.factors = (y, x.axes) :: fs ∧ ∀ θ, y.val θ = x.val θ
theorem makes_parts {t these off} (h : Claims t x) (p : Proper x.axes) : Makes (parts.V t these off) (Parted t x these off) := by
  obtain ⟨c, _⟩ := t; obtain ⟨G, y, fs, rfl, same⟩ := h
  refine Makes.require.bind fun _ k => .pure ?_
  obtain ⟨k, no⟩ := of_decide_eq_true k
  simp only [parted.V, partition_eq_filter_filter, head!_cons, tail_cons] at k no ⊢
  have sub q : ((grouped.V fs x.axes).filter q).flatten ⊆ (y, x.axes) :: fs := fun f m =>
    let ⟨_, a, b⟩ := mem_flatten.1 m; .tail _ (mem_grouped (mem_filter.1 a).1 b)
  have u := own_apart (G.sub (c := 1) (by simp) (sub fun g => meets (bare these) (variablesOf.V g))) p
  have v := own_apart (G.sub G.coef (sub (not ∘ fun g => meets (bare these) (variablesOf.V g)))) p
  refine ⟨⟨le_rfl, fun _ => .self u.2.fair⟩, ⟨le_rfl, fun _ => .self v.2.fair⟩, fun w m => ⟨(mem_filter.1 m).1, fun o => ?_⟩,
    fun w m => ⟨(mem_filter.1 m).1, fun o => ?_⟩, fun θ => ?_⟩
  · simp only [meets, Bool.not_eq_true', any_eq_false, decide_eq_true_eq] at no; exact no w o (decide_eq_true m)
  · obtain ⟨f, i, j⟩ := mem_vars.1 (of_decide_eq_true (mem_filter.1 m).2); obtain ⟨g, a, b⟩ := mem_flatten.1 i
    have := (mem_filter.1 a).2
    simp only [Function.comp, meets, Bool.not_eq_true', any_eq_false, decide_eq_true_eq] at this; exact this w o (mem_variablesOf.2 ⟨f, b, j⟩)
  have tail : Goods fs := G.sub (by simp) (subset_cons_self ..)
  rw [val_eq_sumOn (A := x.axes ++ (vars.V ⟨c, (y, x.axes) :: fs⟩).removeAll x.axes) .zero
    (.filter _ (nodup_append.2 ⟨p.1, nodup_others, fun v k _ c e => (mem_remove.1 c).2 (e ▸ k)⟩)) fun v _ => by
      simp only [mem_append, mem_remove, not_mem_nil, mem_vars, exists_mem_cons_iff]; tauto, sumOn_append, ← val_eq]
  refine sumOn_congr .zero fun η r _ => ?_
  rw [val_coef, ← singleton_append, val_append r fun v _ m _ => by simpa [mem_variablesOf] using m,
    splits_val tail (forall_mem_cons.2 ⟨G.sub (by simp) (sub _), forall_mem_singleton.2 (G.sub (by simp) (sub _))⟩) k (Subset.refl _) r,
    val_eq_sumOn (A := []) r .nil fun v _ => by simp [mem_varsV]]
  erw [(u.2 θ).2 η r, (v.2 θ).2 η r]
  simp [sumOn, prodVal_eq, same, val_atom, val_coef (c := c)]; ring
end Readable.Scan
