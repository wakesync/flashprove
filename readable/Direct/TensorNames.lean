-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- New names and substitution keep the values of terms. -/
import Direct.TensorBasics
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open Direct List TermOf
local notation "𝔽" => Direct.F
theorem lookup_cases {α β} [BEq α] [LawfulBEq α] (l : List (α × β)) (v d) :
    ((l.lookup v).getD d = d ∧ v ∉ l.map (·.1)) ∨ (v, (l.lookup v).getD d) ∈ l := by
  induction l with
  | nil => simp
  | cons p l ih => obtain ⟨a, b⟩ := p; by_cases e : v = a <;> simp [lookup_cons, e, beq_false_of_ne]; simpa using ih
theorem size_of_zip {A B : Axes} (e : sizes A = sizes B) {a b} (m : (a, b) ∈ A.zip B) : a.size = b.size := by
  induction A generalizing B with
  | nil => simp at m
  | cons x A ih => cases B <;> simp [sizes] at m e; rcases m with ⟨rfl, rfl⟩ | m; exacts [e.1, ih e.2 m]
theorem map_lookup_zip {A B : Axes} (n : A.Nodup) (e : A.length = B.length) (d : Axis → Axis) :
    A.map (fun v => ((A.zip B).lookup v).getD (d v)) = B := by
  induction A generalizing B with
  | nil => simpa using e.symm
  | cons x A ih =>
    obtain _ | ⟨y, B⟩ := B; · simp at e
    rw [nodup_cons] at n
    simp only [map_cons, zip_cons_cons, lookup_cons_self, Option.getD_some]
    refine congrArg _ ((map_congr_left fun v m => ?_).trans (ih n.2 (by simpa using e)))
    rw [lookup_cons, beq_false_of_ne (by rintro rfl; exact n.1 m)]
variable [Setting] {θ : Tabs 𝔽} {η ξ : Axis → ℕ} {t : TermV} {ts : List TermV} {A B free : Axes} {σ : Axis → Axis}
theorem mem_varsV {v} : v ∈ vars.V t ↔ ∃ f ∈ t.factors, v ∈ f.2 := mem_variablesOf
theorem nodup_others : ((vars.V t).removeAll A).Nodup := nodup_variablesOf.filter _
theorem reads_scaled (c : 𝔽) : ReadsOnly (fun η => c * prodVal θ t.factors η) (· ∈ vars.V t) := fun _ _ e => congrArg _ (reads_prodVal _ _ e)
theorem prodVal_renamed : prodVal θ (renamed.V t σ).factors η = prodVal θ t.factors (η ∘ σ) := by
  simp [prodVal_eq, renamed.V, Function.comp_def]
theorem mem_vars_renamed {v} : v ∈ vars.V (renamed.V t σ) ↔ ∃ w ∈ vars.V t, σ w = v := by
  simp only [mem_varsV, renamed.V, mem_map]
  exact ⟨by rintro ⟨_, ⟨f, m, rfl⟩, x⟩; obtain ⟨w, k, e⟩ := mem_map.1 x; exact ⟨w, ⟨f, m, k⟩, e⟩,
    fun ⟨w, ⟨f, m, k⟩, e⟩ => ⟨_, ⟨f, m, rfl⟩, mem_map.2 ⟨w, k, e⟩⟩⟩
theorem renamed_good (h : t.Good) (size : ∀ v ∈ vars.V t, (σ v).size = v.size ∧ (σ v).masks = []) : (renamed.V t σ).Good :=
  ⟨⟨h.coef, forall_mem_map.2 fun f m => ⟨(map_map.trans (map_congr_left fun v k => (size v (mem_varsV.2 ⟨f, m, k⟩)).1)).trans (h.vars f m).1,
    forall_mem_map.2 fun v k => (size v (mem_varsV.2 ⟨f, m, k⟩)).2⟩⟩, forall_mem_map.2 h.atoms⟩
theorem marks_renamed {v m} (h : Marks (renamed.V t σ).factors v m) : ∃ w, σ w = v ∧ Marks t.factors w m := by
  obtain ⟨_, i, n, ms, b, c⟩ := marks_iff.1 h; obtain ⟨f, a, rfl⟩ := mem_map.1 i
  suffices ∃ w, σ w = v ∧ ms ∈ (f.2.zip f.1.masks).lookup w from this.imp fun w k => ⟨k.1, marks_iff.2 ⟨f, a, n, ms, k.2, c⟩⟩
  dsimp only at b; rw [zip_map_left] at b; generalize f.2.zip f.1.masks = l at b; induction l with
  | nil => cases b
  | cons x l ih =>
    obtain ⟨w, y⟩ := x; by_cases e : v = σ w
    · exact ⟨w, e.symm, by simpa [e] using b⟩
    · obtain ⟨u, rfl, k⟩ := ih (by simpa [lookup_cons, beq_false_of_ne e] using b)
      exact ⟨u, rfl, by rwa [lookup_cons, beq_false_of_ne (mt (congrArg σ) e)]⟩
theorem Marks.renamed {v m} (h : Marks t.factors v m) (inj : ∀ w ∈ vars.V t, σ w = σ v → w = v) : Marks (renamed.V t σ).factors (σ v) m := by
  obtain ⟨f, a, n, ms, b, c⟩ := marks_iff.1 h
  refine marks_iff.2 ⟨_, mem_map_of_mem a, n, ms, ?_, c⟩
  replace inj (x : Axis × _) (k : x ∈ f.2.zip f.1.masks) := inj x.1 (mem_varsV.2 ⟨f, a, (of_mem_zip k).1⟩)
  dsimp only; rw [zip_map_left]; generalize f.2.zip f.1.masks = l at b inj; induction l with
  | nil => cases b
  | cons x l ih =>
    obtain ⟨w, y⟩ := x; by_cases e : v = w
    · simpa [e] using b
    · rw [lookup_cons, beq_false_of_ne e] at b
      rw [map_cons, Prod.map, lookup_cons, beq_false_of_ne fun k => e (inj _ (.head _) k.symm).symm]; exact ih b fun x k => inj x (.tail _ k)
/-- Free variables may get the same name. -/
theorem renamed_val' (size : ∀ v ∈ vars.V t, (σ v).size = v.size) (inj : ∀ v ∈ vars.V t, v ∉ A → ∀ w ∈ vars.V t, σ w = σ v → w = v)
    (keeps : ∀ v ∈ vars.V t, σ v ∈ B ↔ v ∈ A) : (renamed.V t σ).val θ B η = t.val θ A (η ∘ σ) := by
  rw [val_eq, val_eq, ← sumOn_rename σ (reads_scaled _) (fun v m => size v (mem_remove.1 m).1) fun v m => (mem_remove.1 m).elim (inj v)]
  simp only [prodVal_renamed]
  refine sumOn_same nodup_others (nodup_others.map_on fun v m w k => (mem_remove.1 k).elim (inj w) v (mem_remove.1 m).1) fun v => ?_
  simp only [mem_remove, mem_vars_renamed, mem_map]
  exact ⟨by rintro ⟨⟨w, m, rfl⟩, n⟩; exact ⟨w, ⟨m, mt (keeps w m).2 n⟩, rfl⟩, by rintro ⟨w, ⟨m, n⟩, rfl⟩; exact ⟨⟨w, m, rfl⟩, mt (keeps w m).1 n⟩⟩
theorem renamed_val (h : t.Good) {σ} (size : ∀ v ∈ vars.V t, (σ v).size = v.size ∧ (σ v).masks = []) (inj : Set.InjOn σ (· ∈ vars.V t))
    (keeps : ∀ v ∈ vars.V t, (v ∈ free → σ v = v) ∧ (σ v ∈ free → v ∈ free)) : (renamed.V t σ).Good ∧ (renamed.V t σ).val θ free = t.val θ free :=
  ⟨renamed_good h size, funext fun η => (renamed_val' (fun v m => (size v m).1) (fun v m _ w k => inj k m) fun v m =>
    ⟨(keeps v m).2, fun k => ((keeps v m).1 k).symm ▸ k⟩).trans (reads_val _ _ fun v m => congrArg η ((keeps v m.1).1 m.2))⟩
theorem copy_lt_unused {v} (m : v ∈ vars.V t) : v.copy < unused.V t := by
  obtain ⟨f, m, k⟩ := mem_varsV.1 m
  have : ∀ (l : List ℕ) n, n ≤ l.foldl max n ∧ ∀ x ∈ l, x ≤ l.foldl max n := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => intro n; have := ih (max n a); simp only [foldl_cons, forall_mem_cons]; exact ⟨by omega, by omega, this.2⟩
  have := (this _ 0).2 _ (mem_flatMap.2 ⟨f, m, mem_map.2 ⟨v, k, rfl⟩⟩ : v.copy ∈ t.factors.flatMap fun f => f.2.map (·.copy))
  exact (Nat.lt_add_one_of_le this).trans_eq (add_comm ..)
theorem substitute_parts (h : t.Good) {i} (k : (∃ x, t.factors[i]!.1.kind = .named x) ∨ t.factors[i]!.1.parts ≠ []) :
    Parts (substitute.V t i free) t free := by
  have lt : i < t.factors.length := not_le.1 fun le => by
    rw [getElem!_neg t.factors i (not_lt.2 le)] at k; exact k.elim nofun (· rfl)
  have perm := getElem_cons_eraseIdx_perm lt
  unfold substitute.V; rw [getElem!_pos t.factors i lt] at *
  generalize t.factors[i] = f, t.factors.eraseIdx i = rest at *
  obtain ⟨a, vs⟩ := f
  have m := perm.subset mem_cons_self; have g := h.atoms _ m; obtain ⟨fine, parts, -⟩ := Atom.V.good_iff.1 g; obtain ⟨fit, plain⟩ := h.vars _ m
  have F := fine.masks.fitting fun v x => ((fine.axes _ (fine.bare ▸ mem_bare x)).1 :)
  have named θ η (r : InRange η) : a.val θ (a.axes.map η) = sumVal θ a.axes (a.parts.map (confined.V · (Atom.sized.V a) (bare (Atom.sized.V a)))) η := by
    rw [named_val g (k.imp_right .inr) r, sumVal_eq, sumVal_eq, map_map, ← sum_map_mul_left, ← opened_false]
    exact congrArg _ (map_congr_left fun p x => (confined_val (parts p x) F fun _ y => fine.bare ▸ y).symm)
  replace parts := forall_mem_map.2 fun p x => confined_good (parts p x) F
  dsimp only at parts ⊢
  refine map_map (f := (confined.V · (Atom.sized.V a) (bare (Atom.sized.V a)))) (g := fun p => spread.V (times.V _ p _ _) _) ▸ ?_
  generalize a.parts.map _ = all at named parts ⊢
  have sub : rest ⊆ t.factors := fun _ x => perm.subset (mem_cons_of_mem _ x)
  have len : a.axes.length = vs.length := by simpa [sizes] using (congrArg length fit).symm
  have mem v : v ∈ vars.V t ↔ v ∈ vs ∨ v ∈ variablesOf.V rest := by simp only [mem_varsV, mem_variablesOf, ← perm.mem_iff, exists_mem_cons_iff]
  simp only [spread_is fun v x => plain v (mem_filter.1 x).1, times.V]
  set room := unused.V t + (free.map (·.copy)).sum
  set σ : Axis → Axis := fun v => ((a.axes.zip vs).lookup v).getD { v with copy := v.copy + room }
  have cases v : (σ v = { v with copy := v.copy + room } ∧ v ∉ a.axes ∧ σ v ∉ vars.V t ++ free) ∨ (v ∈ a.axes ∧ σ v ∈ vs ∧ (σ v).size = v.size) := by
    refine (lookup_cases ..).imp (fun x => ⟨x.1, by simpa only [map_fst_zip len.le] using x.2, fun y => ?_⟩)
      fun x => ⟨(of_mem_zip x).1, (of_mem_zip x).2, (size_of_zip fit.symm x).symm⟩
    have e : (σ v).copy = v.copy + room := congrArg (·.copy) x.1
    rcases mem_append.1 y with y | y
    · have := copy_lt_unused y; omega
    · have := single_le_sum (by simp) _ (mem_map_of_mem (f := (·.copy)) y); have : 0 < unused.V t := by unfold unused.V; omega
      omega
  have size v : (σ v).size = v.size := (cases v).elim (fun x => by rw [x.1]) (·.2.2)
  have old {v} (x : v ∈ vs) : v ∈ vars.V t ++ free := mem_append_left _ ((mem v).2 (.inl x))
  refine ⟨forall_mem_map.2 fun p x => ?_, fun θ η r => ?_⟩
  · have q := renamed_good (σ := σ) (parts p x) fun v y => ⟨size v, (cases v).elim (fun z => by rw [z.1]; exact ((parts p x).pos v y).2) fun z => plain _ z.2.1⟩
    exact ⟨⟨den_times_ne (den_times_ne h.coef q.coef) (by simp), forall_mem_append.2 ⟨fun f y => h.vars f (sub y), q.vars⟩⟩,
      forall_mem_append.2 ⟨fun f y => h.atoms f (sub y), q.atoms⟩⟩
  rw [val_eq, sumOn_congr r (g := fun ξ => (all.map fun p => t.coef * prodVal θ rest ξ * (renamed.V p σ).val θ (vars.V t ++ free) ξ).sum),
    sumOn_listSum, sumVal_eq, map_map]
  · refine congrArg _ (map_congr_left fun p x => ?_)
    generalize e : renamed.V p σ = q; have c : q.coef = p.coef := e ▸ rfl
    set u : TermV := ⟨t.coef * p.coef, rest ++ q.factors⟩
    have mu v : v ∈ vars.V u ↔ v ∈ variablesOf.V rest ∨ v ∈ vars.V q := by simp only [mem_varsV, mem_variablesOf, u, mem_append, or_and_right, exists_or]
    set lacks := (vs.filter (· ∉ free)).eraseDups.removeAll (vars.V u)
    have ml v : v ∈ lacks ↔ (v ∈ vs ∧ v ∉ free) ∧ v ∉ vars.V u := by simp [lacks, mem_remove]
    trans sumOn ((vars.V u).removeAll free ++ lacks) (fun η => u.coef * prodVal θ u.factors η) η
    · simp only [Function.comp, e]
      rw [sumOn_append, val_eq]; refine congrFun (congrArg _ (funext fun ξ => ?_)) η
      rw [sumOn_const ((reads_scaled _).mono fun v y z => ((ml v).1 z).2 y), Rat.cast_mul_of_ne_zero (den_times_ne h.coef (parts p x).coef) (by simp)]
      simp only [Rat.cast_natCast]; ring
    rw [sumOn_same (l' := (vars.V t).removeAll free ++ (vars.V q).removeAll (vars.V t ++ free)), sumOn_append]
    · refine congrFun (congrArg _ (funext fun ξ => ?_)) η
      rw [val_eq, ← sumOn_mul (g := fun ξ => t.coef * prodVal θ rest ξ) ((reads_scaled (t := ⟨1, rest⟩) _).mono fun v y z =>
        (mem_remove.1 z).2 (mem_append_left _ ((mem v).2 (.inr y))))]
      refine congrFun (congrArg _ (funext fun ξ => ?_)) ξ
      simp only [u, prodVal_eq, map_append, prod_append, c, Rat.cast_mul_of_ne_zero h.coef (parts p x).coef]; ring
    · exact nodup_others.append ((nodup_dedup ..).filter _) fun v y z => ((ml v).1 z).2 (mem_remove.1 y).1
    · exact nodup_others.append nodup_others fun v y z => (mem_remove.1 z).2 (mem_append_left _ (mem_remove.1 y).1)
    · intro v; simp only [mem_append, mem_remove, ml, mu, mem]; tauto
  intro ξ r _
  have e := named θ (ξ ∘ σ) fun v y => size v ▸ r _ (size v ▸ y)
  rw [← map_map, map_lookup_zip fine.nodup len, sumVal_eq] at e
  rw [sum_map_mul_left, prodVal_eq, ← (perm.map _).prod_eq, map_cons, prod_cons, e, ← prodVal_eq, mul_assoc, mul_comm (prodVal ..)]
  congr 3; refine map_congr_left fun p _ => (renamed_val' (fun v _ => size v) (fun v _ n w _ e => ?_) fun v _ => ?_).symm
  · rcases cases v with y | y; swap; · exact (n y.1).elim
    rcases cases w with z | z; swap; · exact (y.2.2 (e ▸ old z.2.1)).elim
    rw [y.1, z.1] at e; cases v; cases w; simp_all
  · exact (cases v).elim (fun y => iff_of_false y.2.2 y.2.1) fun y => iff_of_true (old y.2.1) y.1
theorem Parts.refl (h : t.Good) : Parts [t] t free := ⟨by simpa, fun _ _ _ => by simp [sumVal_eq]⟩
theorem Parts.flatMap {f : TermV → List TermV} (h : Parts ts t free) (g : ∀ x ∈ ts, x.Good → Parts (f x) x free) : Parts (ts.flatMap f) t free := by
  refine ⟨fun y m => let ⟨x, a, b⟩ := mem_flatMap.1 m; (g x a (h.1 x a)).1 y b, fun θ η r => ?_⟩
  rw [← h.2 θ η r, sumVal_eq, sumVal_eq, map_flatMap, flatMap_def, sum_flatten, map_map]
  exact congrArg _ (map_congr_left fun x a => sumVal_eq.symm.trans ((g x a (h.1 x a)).2 θ η r))
theorem Parts.trans {s u : TermV} (h : Parts [s] t free) (g : s.Good → Parts [u] s free) : Parts [u] t free :=
  h.flatMap (f := fun _ => [u]) (by simpa)
theorem opened_parts (h : t.Good) {p n} (k : ∀ a, p a → (∃ x, a.kind = .named x) ∨ a.parts ≠ []) : Parts (opened.V p free n t) t free := by
  induction n generalizing t with
  | zero => exact .refl h
  | succ n ih =>
    rw [opened.V]; cases e : t.factors.findIdx? (p ·.1); · exact .refl h
    obtain ⟨lt, x, -⟩ := findIdx?_eq_some_iff_getElem.1 e
    exact (substitute_parts h (by rw [getElem!_pos _ _ (by exact lt)]; exact k _ x)).flatMap fun _ _ => ih
theorem expanded_parts (h : t.Good) : Parts (expanded.V t free) t free :=
  opened_parts h fun a x => .inl (by cases e : a.kind <;> simp [e] at x ⊢)
omit [Setting] in
theorem OneHot.gated {n shape e} (h : OneHot n shape e) (p : List ℕ → Prop) : OneHot n shape fun is => ind (p is) * e is := fun is js a b c => by
  rw [mul_mul_mul_comm, h is js a b c]; split <;> simp [*]
theorem merged_parts {s} (h : t.Good) (e : merged.V t = some s) : Parts [s] t := by
  obtain ⟨⟨f, g⟩, m, e⟩ := mem_filterMap.1 (mem_of_find?_eq_some e)
  obtain ⟨l, tl, m⟩ := mem_flatMap.1 m
  obtain _ | ⟨⟨f', x⟩, l⟩ := l; · cases m
  obtain ⟨⟨g', y⟩, m', q⟩ := mem_map.1 m
  clear m; obtain ⟨⟨⟩, ⟨⟩⟩ : f = f' ∧ g = g' := Prod.mk.inj q.symm
  obtain ⟨m, c⟩ := mem_filter.1 m'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c e; obtain ⟨⟨same, rfl⟩, ne⟩ := c
  have sub := ((mem_tails _ _).1 tl).subset
  have kind {z : FactorV} (m : (z, x) ∈ (f, x) :: l) : z ∈ t.factors ∧ ∃ n, (Kind.mark.V z.1.kind).1 = [3, n] ∧ x = z.2.take n ∧
      ∀ θ, OneHot n (sizes z.1.axes) (z.1.val θ) := by
    obtain ⟨k, a, b⟩ := mem_filterMap.1 (sub m)
    have o := (Atom.V.good_iff.1 (h.atoms k a)).1.kind; have v θ := funext fun is => atom_val_eq (θ := θ) (a := k.1) (is := is)
    cases e : k.1.kind <;> simp only [e, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at b o v <;> obtain ⟨rfl, b⟩ := b <;>
      exact ⟨a, _, by rw [e]; rfl, b.symm, fun θ => (show k.1.val θ = _ from v θ) ▸ o.gated _⟩
  obtain ⟨mf, n, kf, xf, hot⟩ := kind mem_cons_self; obtain ⟨mg, n', kg, xg, -⟩ := kind (mem_cons_of_mem _ m)
  obtain rfl : n = n' := by
    have : Atom.alike.V f.1 g.1 := same
    simp only [Atom.alike.V, Bool.and_eq_true] at this
    simpa using kf.symm.trans ((eq_of_beq (Bool.and_eq_true_iff.1 this.1.2).1).trans kg)
  have al θ := (h.atoms f mf).alike (θ := θ) (h.atoms g mg) same
  split at e; swap; · cases e
  rename_i fix; cases e
  set σ : Axis → Axis := fun v => ((g.2.zip f.2).lookup v).getD v
  set u : TermV := ⟨t.coef, t.factors.filter (· != g)⟩
  have gone k (b : ¬ k != g) : k.1 == g.1 ∧ k.2 = g.2 := (Bool.and_eq_true_iff.1 (by simpa [bne] using b : k == g)).imp_right eq_of_beq
  have fu : f ∈ u.factors := mem_filter.2 ⟨mf, by_contra fun b => ne (gone f b).2⟩
  have fit : sizes g.2 = sizes f.2 := by rw [(h.vars f mf).1, (h.vars g mg).1, (al 0).1]
  have cases v : σ v = v ∨ (v, σ v) ∈ g.2.zip f.2 := (lookup_cases ..).imp_left And.left
  have fixed v (b : v ∈ f.2) : σ v = v := map_inj_left.1 (fix.1.trans (map_id _).symm) v b
  have twice v : σ (σ v) = σ v := (cases v).elim (congrArg σ) fun b => fixed _ (of_mem_zip b).2
  have size v : (σ v).size = v.size := (cases v).elim (congrArg _) fun b => (size_of_zip fit b).symm
  have into v (b : v ∈ vars.V t) : σ v ∈ vars.V t := (cases v).elim (·.symm ▸ b) fun b => mem_varsV.2 ⟨f, mf, (of_mem_zip b).2⟩
  have le v (b : v ∈ vars.V u) : v ∈ vars.V t := let ⟨k, a, b⟩ := mem_varsV.1 b; mem_varsV.2 ⟨k, (mem_filter.1 a).1, b⟩
  refine ⟨by simpa using renamed_good (h.sub h.coef (filter_subset_self _)) fun v b => ⟨size v, (h.pos _ (into v (le v b))).2⟩, fun θ η r => ?_⟩
  classical
  have body ξ (r : InRange ξ) : prodVal θ t.factors ξ = if ∀ v, ξ v = ξ (σ v) then prodVal θ u.factors ξ else 0 := by
    have box k (a : k ∈ t.factors) : Forall₂ (· < ·) (k.2.map ξ) (sizes k.1.axes) := by
      rw [← (h.vars k a).1, sizes, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]
      exact fun v b => r v (h.pos v (mem_varsV.2 ⟨k, a, b⟩)).1
    have o := hot θ _ _ (box f mf) ((al 0).1 ▸ box g mg) (by rw [← map_take, ← map_take, ← xf, ← xg])
    have zero {l k} (a : k ∈ l) (b : k.1.val θ (k.2.map ξ) = 0) : prodVal θ l ξ = 0 := prodVal_eq.trans (prod_eq_zero (mem_map.2 ⟨k, a, b⟩))
    split <;> rename_i all
    · have q : f.2.map ξ = g.2.map ξ := by rw [← fix.2, map_map]; exact map_congr_left fun v _ => (all v).symm
      rw [if_pos q] at o
      by_cases z : f.1.val θ (f.2.map ξ) = 0; · rw [zero mf z, zero fu z]
      rw [prodVal_eq, prodVal_eq, ← ((filter_append_perm (· != g) _).map _).prod_eq, map_append, prod_append, prod_eq_one (l := map _ (filter (!· != g) _)), mul_one]
      refine forall_mem_map.2 fun k a => ?_
      obtain ⟨a, b⟩ := mem_filter.1 a; obtain ⟨b, c⟩ := gone k (by simpa using b)
      rw [c, ((h.atoms k a).alike (h.atoms g mg) b).2, ← (al θ).2]; exact (mul_eq_left₀ z).1 o
    · rw [if_neg fun q => all fun v => (cases v).elim (·.symm ▸ rfl) fun b => ?_] at o
      · exact (mul_eq_zero.1 o).elim (zero mf) fun z => zero mg ((al θ).2 ▸ z)
      rw [← fix.2, map_map] at q; exact (map_inj_left.1 q v (of_mem_zip b).1).symm
  simp only [sumVal_eq, map_cons, map_nil, sum_cons, sum_nil, add_zero, val_eq, prodVal_renamed, removeAll_nil]
  rw [sumOn_perm (filter_append_perm (fun v => σ v = v) (vars.V t)).symm, sumOn_append,
    sumOn_same (l := vars.V (renamed.V u σ)) (l' := (vars.V t).filter fun v => σ v = v) nodup_variablesOf (nodup_variablesOf.filter _) fun v => ?_]
  · refine sumOn_congr r fun ζ r _ => ?_
    set M := (vars.V t).filter fun v => !decide (σ v = v)
    have out v : σ v ∉ M := by simp [M, twice]
    rw [sumOn_congr r (g := fun ξ => if ∀ v ∈ M, ξ v = (ζ ∘ σ) v then t.coef * prodVal θ u.factors ξ else 0) fun ξ r' b => ?_,
      sumOn_single (l := M) (nodup_variablesOf.filter _) _ fun v b => size v ▸ r _ (size v ▸ (h.pos v (mem_filter.1 b).1).1)]
    · refine reads_scaled _ _ _ fun v b => ?_
      split; · rfl
      · rename_i c; exact congrArg ζ (by simpa [M, le v b] using c)
    rw [body ξ r', mul_ite, mul_zero]
    refine if_congr ⟨fun a v _ => (a v).trans (b _ (out v)), fun a v => by_cases (congrArg ξ <| Eq.symm ·) fun c : ¬ σ v = v => ?_⟩ rfl rfl
    exact (a v (mem_filter.2 ⟨mem_varsV.2 ⟨g, mg, (of_mem_zip ((cases v).resolve_left c)).1⟩, by simpa⟩)).trans (b _ (out v)).symm
  refine mem_vars_renamed.trans ⟨by rintro ⟨w, b, rfl⟩; simp [twice, into w (le w b)], fun b => ?_⟩
  obtain ⟨b, c⟩ := mem_filter.1 b; obtain ⟨k, a, b⟩ := mem_varsV.1 b; replace c := of_decide_eq_true c
  refine ⟨v, mem_varsV.2 (by_cases (fun d : k != g => ⟨k, mem_filter.2 ⟨a, d⟩, b⟩) fun d => ⟨f, fu, ?_⟩), c⟩
  rw [← fix.2]; exact mem_map.2 ⟨v, (gone k d).2 ▸ b, c⟩
theorem readOnce_parts (h : t.Good) {n} : Parts [readOnce.V n t] t := by
  induction n generalizing t with
  | zero => exact .refl h
  | succ n ih => rw [readOnce.V]; cases e : merged.V t; exacts [.refl h, (merged_parts h e).trans ih]
theorem Parts.one {s : TermV} (g : s.Good) (e : ∀ θ η, InRange η → s.val θ free η = t.val θ free η) : Parts [s] t free :=
  ⟨by simpa, fun θ η r => by simp [sumVal_eq, e θ η r]⟩
theorem perm_parts {fs} (h : t.Good) (p : fs ~ t.factors) : Parts [⟨t.coef, fs⟩] t free := .one (h.sub h.coef p.subset) fun θ η _ => by
  simp only [val_eq, prodVal_eq, (p.map _).prod_eq]
  exact sumOn_same nodup_others nodup_others fun v => by simp only [mem_remove, mem_varsV, p.mem_iff]
/-- Names that are counted by axis differ. -/
theorem names_ok {P : Axis → Axis → Prop} (l names : List (Axis × Axis)) (p : ∀ x ∈ l, ∀ n, P x.2 { x.1 with copy := n })
    (h : (names.map (·.2)).Nodup ∧ ∀ x ∈ names, P x.1 x.2 ∧ x.2.copy < names.countP (·.2.name = x.2.name)) :
    let out := l.foldl (init := names) fun names (a, v) =>
      if (names.lookup v).isSome then names else (v, { a with copy := names.countP (·.2.name = a.name) }) :: names
    (out.map (·.2)).Nodup ∧ (∀ x ∈ out, P x.1 x.2) ∧ ∀ v ∈ names.map (·.1) ++ l.map (·.2), v ∈ out.map (·.1) := by
  induction l generalizing names with
  | nil => exact ⟨h.1, fun x m => (h.2 x m).1, by simp⟩
  | cons x l ih =>
    rw [forall_mem_cons] at p; simp only [foldl_cons]; split <;> rename_i c
    · refine (ih names p.2 h).imp_right (.imp_right fun g v m => g v ?_)
      simp only [lookup_isSome_iff, beq_iff_eq] at c; obtain ⟨y, a, b⟩ := c
      simp only [map_cons, mem_append, mem_cons] at m ⊢
      rcases m with m | rfl | m; exacts [.inl m, .inl (mem_map.2 ⟨y, a, b.symm⟩), .inr m]
    refine (ih (_ :: names) p.2 ⟨nodup_cons.2 ⟨fun m => ?_, h.1⟩, forall_mem_cons.2 ⟨⟨p.1 _, by simp⟩, fun y m => (h.2 y m).imp_right fun a => ?_⟩⟩).imp_right
      (.imp_right fun g v m => g v (by simp only [map_cons, mem_append, mem_cons] at m ⊢; tauto))
    · obtain ⟨y, m, e⟩ := mem_map.1 m; have := (h.2 y m).2; simp [e] at this
    · rw [countP_cons]; omega
theorem canonical_parts (h : t.Good) : Parts [canonical.V t] t := (readOnce_parts h (n := 8)).trans fun h => by
  unfold canonical.V; extract_lets s fs pairs cards names
  refine (perm_parts (fs := fs) h (((sortBy_perm ..).append_right _).trans (filter_append_perm ..))).trans fun g => ?_
  have each x (m : x ∈ fs.flatMap pairs) n : ({ x.1 with copy := n } : Axis).size = x.2.size ∧ ({ x.1 with copy := n } : Axis).masks = [] :=
    let ⟨f, a, b⟩ := mem_flatMap.1 m; ⟨size_of_zip (a := x.1) (g.vars f a).1.symm b, ((Atom.V.good_iff.1 (g.atoms f a)).1.axes _ (of_mem_zip b).1).2⟩
  obtain ⟨n, p, all⟩ := names_ok (P := fun v a => a.size = v.size ∧ a.masks = []) (cards ++ fs.flatMap pairs) [] (forall_mem_append.2 ⟨fun x m => by
    obtain ⟨f, a, b⟩ := mem_flatMap.1 m; split at b; exacts [each x (mem_flatMap.2 ⟨f, a, mem_of_mem_take (mem_filter.1 b).1⟩), nomatch b], each⟩) (by simp)
  have has v (m : v ∈ vars.V ⟨s.coef, fs⟩) : (v, (names.lookup v).getD v) ∈ names := (lookup_cases ..).resolve_left fun c => c.2 <| all v <| by
    obtain ⟨f, a, b⟩ := mem_varsV.1 m
    rw [← map_snd_zip (l₁ := f.1.axes) (l₂ := f.2) (by simpa [sizes] using (congrArg length (g.vars f a).1).le)] at b
    obtain ⟨x, d, rfl⟩ := mem_map.1 b
    exact mem_append_right _ (mem_map_of_mem (mem_append_right _ (mem_flatMap.2 ⟨f, a, d⟩)))
  have k θ := renamed_val (θ := θ) (free := []) g (fun v m => p _ (has v m))
    (fun v m w k e => congrArg Prod.fst (inj_on_of_nodup_map n (has v m) (has w k) e)) (by simp)
  exact .one (k 0).1 fun θ η _ => congrFun (k θ).2 η
theorem Parts.public (h : Parts ts t free) (g : t.Good) (p : isPublic.V t) (r : InRange η) (θ θ') : sumVal θ free ts η = sumVal θ' free ts η := by
  rw [h.2 θ η r, h.2 θ' η r, val_public g p]
/-- Variables with a single index may take the names of their axes. -/
theorem single_parts (h : t.Good) (p : Atom.V → Prop) [∀ a (v : Axis), Decidable (p a ∧ v.size = 1)] :
    Parts [⟨t.coef, t.factors.map fun f => (f.1, f.1.axes.zipWith (fun axis v => if p f.1 ∧ axis.size = 1 then axis else v) f.2)⟩] t := by
  have key a (A B : Axes) (e : sizes B = sizes A) : let C := A.zipWith (fun axis v => if p a ∧ axis.size = 1 then axis else v) B
      sizes C = sizes A ∧ C ⊆ A ++ B ∧ (∀ v, v.size ≠ 1 → (v ∈ C ↔ v ∈ B)) ∧ ∀ ξ, InRange ξ → C.map ξ = B.map ξ := by
    induction A generalizing B with
    | nil => cases B <;> simp [sizes] at e ⊢
    | cons x A ih =>
      obtain _ | ⟨y, B⟩ := B; · cases e
      obtain ⟨e, e'⟩ := cons.inj e; obtain ⟨i, j, k, l⟩ := ih B e'; dsimp only at e
      simp only [zipWith_cons_cons, sizes, map_cons, cons.injEq, mem_cons, cons_subset]
      refine ⟨⟨by split <;> simp [e], i⟩, ⟨by split <;> simp, fun v m => by have := j m; simp at this ⊢; tauto⟩, fun v n => or_congr ?_ (k v n), fun ξ r => ⟨?_, l ξ r⟩⟩ <;>
        split <;> try rfl
      · exact iff_of_false (by rintro rfl; omega) (by rintro rfl; omega)
      · have := r x; have := r y; omega
  refine .one ⟨⟨h.coef, forall_mem_map.2 fun f m => ⟨(key _ _ _ (h.vars f m).1).1, fun v k => (mem_append.1 ((key _ _ _ (h.vars f m).1).2.1 k)).elim
    (fun c => ((Atom.V.good_iff.1 (h.atoms f m)).1.axes v c).2) ((h.vars f m).2 v)⟩⟩, forall_mem_map.2 h.atoms⟩ fun θ η r => ?_
  rw [val_eq_sumOn (A := vars.V t) r (nodup_variablesOf.filter _) fun v n => ?_, val_eq, removeAll_nil]
  · refine sumOn_congr r fun ξ r _ => ?_
    simp only [prodVal_eq, map_map]; congr 2; exact map_congr_left fun f m => congrArg _ ((key _ _ _ (h.vars f m).1).2.2.2 ξ r)
  simp only [mem_varsV, not_mem_nil, not_false_iff, and_true, mem_map, exists_exists_and_eq_and]
  exact exists_congr fun f => and_congr_right fun m => ((key _ _ _ (h.vars f m).1).2.2.1 v n).symm
end Readable
