-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Values of terms: basic facts. -/
import Direct.Coding
import Modular.Tensor
import Modular.Quiet
import Direct.Luck
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod
open List TermOf
local notation "𝔽" => Mod.F
variable [Setting] {θ θ' : Tabs 𝔽} {η ξ : Axis → ℕ} {a b : Atom.V} {s t : TermV} {ts ts' : List TermV} {fs gs : List FactorV} {A B free : Axes}
def Goods (fs : List FactorV) : Prop := TermOf.Good (⟨1, fs⟩ : TermV)
def AllShown (fs : List FactorV) : Prop := ∀ f ∈ fs, (∃ e, f.1.kind = .known e) ∨ ∃ n e, f.1.kind = .map n e
/-- These terms are in order, and add up to t. -/
def Parts (ts : List TermV) (t : TermV) (free : Axes := []) : Prop :=
  (∀ x ∈ ts, x.Good) ∧ ∀ θ η, InRange η → sumVal θ free ts η = t.val θ free η
/-! ## Basics -/
omit [Setting] in
theorem nodup_dedup {α} [BEq α] [LawfulBEq α] : (l : List α) → l.eraseDups.Nodup
  | [] => nodup_nil
  | x :: l => by
    have := length_filter_le (fun b => !b == x) l
    rw [eraseDups_cons]; exact nodup_cons.2 ⟨by simp, nodup_dedup _⟩
termination_by l => l.length
omit [Setting] in
theorem mem_remove {v} : v ∈ A.removeAll B ↔ v ∈ A ∧ v ∉ B := by simp [removeAll]
omit [Setting] in
theorem unmask {v : Axis} (h : v.masks = []) : { v with masks := [] } = v := by cases v; cases h; rfl
theorem mem_variablesOf {v} : v ∈ variablesOf.V fs ↔ ∃ f ∈ fs, v ∈ f.2 := by simp only [variablesOf.V, mem_eraseDups, mem_flatMap]
theorem nodup_variablesOf : (variablesOf.V fs).Nodup := nodup_dedup _
theorem val_eq : t.val θ free = sumOn ((vars.V t).removeAll free) fun η => t.coef * prodVal θ t.factors η := by cases t; rw [TermOf.val]; rfl
theorem prodVal_eq : prodVal θ fs η = (fs.map fun f => f.1.val θ (f.2.map η)).prod := by
  induction fs with
  | nil => rw [prodVal]; rfl
  | cons f _ ih => cases f; rw [prodVal, factorVal, ih]; rfl
theorem sumVal_eq : sumVal θ free ts η = (ts.map (·.val θ free η)).sum := by induction ts <;> simp [sumVal, *]
theorem atom_val_eq {is} : a.val θ is = a.kind.val θ a.axes is (sumVal θ a.axes a.parts (assign 0 (a.axes.zip is))) := by cases a; rw [Atom.V.val]
theorem reads_prodVal : ReadsOnly (prodVal θ fs) (· ∈ variablesOf.V fs) := fun η ξ e => by
  rw [prodVal_eq, prodVal_eq]; exact congrArg _ (map_congr_left fun f m => congrArg _ (map_congr_left fun v k => e v (mem_variablesOf.2 ⟨f, m, k⟩)))
theorem reads_product : ReadsOnly (fun η => (t.coef : 𝔽) * prodVal θ t.factors η) (· ∈ vars.V t) := fun η ξ e => congrArg _ (reads_prodVal η ξ e)
theorem reads_val : ReadsOnly (t.val θ free) fun v => v ∈ vars.V t ∧ v ∈ free := val_eq ▸ (reads_product.sumOn _).mono fun v h => ⟨h.1, by simpa [mem_remove, h.1] using h.2⟩
/-- The sum may run over any list that has the term's other variables with several indices, each once. -/
theorem val_eq_sumOn (r : InRange η) (n : (A.filter (·.size ≠ 1)).Nodup) (h : ∀ v, v.size ≠ 1 → (v ∈ A ↔ v ∈ vars.V t ∧ v ∉ free)) :
    t.val θ free η = sumOn A (fun η => t.coef * prodVal θ t.factors η) η := val_eq ▸ sumOn_live r ((nodup_variablesOf.filter _).filter _) n fun v k => mem_remove.trans (h v k).symm
theorem TermOf.Good.pos (h : t.Good) : ∀ v ∈ vars.V t, 0 < v.size ∧ v.masks = [] := fun v m => by
  obtain ⟨f, k, m⟩ := mem_variablesOf.1 m
  obtain ⟨w, p, e⟩ := mem_map.1 (show v.size ∈ sizes f.1.axes from (h.vars f k).1 ▸ mem_map_of_mem m)
  exact ⟨e ▸ ((Atom.V.good_iff.1 (h.atoms f k)).1.axes w p).1, (h.vars f k).2 v m⟩
theorem TermOf.Good.sub (h : t.Good) {c : ℚ} (d : Dyad c) (m : fs ⊆ t.factors) : TermOf.Good (⟨c, fs⟩ : TermV) := ⟨⟨d, fun f k => h.vars f (m k)⟩, fun f k => h.atoms f (m k)⟩
theorem TermOf.Good.goods (h : t.Good) : Goods t.factors := h.sub (by simp) fun _ => id
theorem Atom.V.Good.fine (h : a.Good) : a.Fine := (Atom.V.good_iff.1 h).1
theorem goods_iff : Goods fs ↔ ∀ f ∈ fs, f.1.Good ∧ sizes f.2 = sizes f.1.axes ∧ Unmasked f.2 :=
  ⟨fun h f m => ⟨h.atoms f m, h.vars f m⟩, fun h => ⟨⟨by simp, fun f m => (h f m).2⟩, fun f m => (h f m).1⟩⟩
theorem goods_append : Goods (fs ++ gs) ↔ Goods fs ∧ Goods gs := by simp only [goods_iff, forall_mem_append]
theorem prodVal_append : prodVal θ (fs ++ gs) η = prodVal θ fs η * prodVal θ gs η := by simp [prodVal_eq]
theorem sumVal_append : sumVal θ free (ts ++ ts') η = sumVal θ free ts η + sumVal θ free ts' η := by simp [sumVal_eq]
theorem den_times_ne {c d : ℚ} (h : Dyad c) (g : Dyad d) : Dyad (c * d) := h.mul g
theorem val_coef {c : ℚ} : val θ free ⟨c, fs⟩ η = c * val θ free ⟨1, fs⟩ η := by simp [val_eq, vars.V, sumOn_smul]
theorem val_same (h : ∀ v, v ∈ variablesOf.V fs ↔ v ∈ variablesOf.V gs) (e : prodVal θ fs = prodVal θ gs) {c : ℚ} :
    val θ free ⟨c, fs⟩ = val θ free ⟨c, gs⟩ := funext fun η => by
  rw [val_eq, val_eq]; simp only [e]
  exact sumOn_same (nodup_variablesOf.filter _) (nodup_variablesOf.filter _) fun v => by simp [mem_remove, vars.V, h]
theorem val_perm (h : fs.Perm gs) {c : ℚ} : val θ free ⟨c, fs⟩ = val θ free ⟨c, gs⟩ :=
  val_same (by simp [mem_variablesOf, h.mem_iff]) (funext fun _ => by rw [prodVal_eq, prodVal_eq, (h.map _).prod_eq])
/-- Factors that share only free variables. -/
theorem val_append (r : InRange η) (h : ∀ v, v.size ≠ 1 → v ∈ variablesOf.V fs → v ∈ variablesOf.V gs → v ∈ free) :
    val θ free ⟨1, fs ++ gs⟩ η = val θ free ⟨1, fs⟩ η * val θ free ⟨1, gs⟩ η := by
  let L (fs : List FactorV) := (variablesOf.V fs).filter fun v => v.size ≠ 1 ∧ v ∉ free
  have n fs : (L fs).Nodup := nodup_variablesOf.filter _
  have m {fs v} : v ∈ L fs ↔ v ∈ variablesOf.V fs ∧ v.size ≠ 1 ∧ v ∉ free := by simp [L]
  have one fs := val_eq_sumOn (θ := θ) (t := ⟨1, fs⟩) (free := free) r ((n fs).filter _) fun v k => by simp [m, k, vars.V]
  rw [one fs, one gs, val_eq_sumOn (A := L fs ++ L gs) r (((n fs).append (n gs) fun v p q => (m.1 p).2.2 (h v (m.1 p).2.1 (m.1 p).1 (m.1 q).1)).filter _)
    fun v k => by simp only [mem_append, m, vars.V, mem_variablesOf, or_and_right, exists_or, k, ne_eq, not_false_eq_true, true_and], sumOn_append, mul_comm,
    ← sumOn_mul (((reads_product (t := ⟨1, gs⟩)).sumOn _).mono fun v p q => (m.1 q).2.2 (h v (m.1 q).2.1 (m.1 q).1 p.1))]
  refine congrArg (sumOn _ · η) (funext fun ξ => ?_)
  rw [mul_comm, ← sumOn_mul ((reads_product (t := ⟨1, fs⟩)).mono fun v p q => (m.1 q).2.2 (h v (m.1 q).2.1 p (m.1 q).1))]
  simp [prodVal_append]
theorem TermOf.Good.val_reads (h : t.Good) (e : ∀ f ∈ t.factors, ∀ i ∈ f.1.reads, θ i = θ' i) : t.val θ free = t.val θ' free := by
  simp only [val_eq, prodVal_eq]; congr; funext η
  exact congrArg _ (congrArg _ (map_congr_left fun f m => congrFun ((h.atoms f m).fine.reads _ _ (e f m)) _))
theorem overAll_sizes (n : A.Nodup) (f : Values) : overAll (sizes A) f = sumOn A (fun ξ => f (A.map ξ)) η := by
  induction A generalizing f η with
  | nil => rfl
  | cons v A ih =>
    obtain ⟨k, n⟩ := nodup_cons.1 n
    exact Finset.sum_congr rfl fun i _ => (ih n _).trans (sumOn_congr' fun ξ _ b => by simp [b v k])
theorem assign_zip_map {v} (m : v ∈ A) : assign η (A.zip (A.map ξ)) v = ξ v := by
  induction A with
  | nil => cases m
  | cons w A ih =>
    by_cases e : v = w
    · simp [assign, e]
    · have := ih (by simpa [e] using m); simpa [assign, lookup_cons, beq_eq_false_iff_ne.2 e] using this
theorem flat_cons {v i is} (h : A.length ≤ is.length) : flat.V (v :: A) (i :: is) = volume A * i + flat.V A is := by
  have k (l : List (ℕ × ℕ)) x : l.foldl (fun h d => d.2 * h + d.1) x = (l.map (·.2)).prod * x + l.foldl (fun h d => d.2 * h + d.1) 0 := by
    induction l generalizing x with
    | nil => simp
    | cons d l ih => rw [foldl_cons, foldl_cons, ih, ih (_ + _)]; simp; ring
  simp only [flat.V, digits.V, sizes, map_cons, zip_cons_cons, foldl_cons]
  rw [k, map_snd_zip (by simpa using h)]; simp [volume]
omit [Setting] in
theorem volume_head {v} : volume (v :: A) = v.size * volume A := rfl
theorem flat_nil {is} : flat.V [] is = 0 := by simp [flat.V, digits.V, sizes]
theorem flat_lt (h : ∀ v ∈ A, η v < v.size) (more) : flat.V A (A.map η ++ more) < volume A := by
  induction A with
  | nil => simp [flat_nil, volume]
  | cons v A ih =>
    rw [map_cons, cons_append, flat_cons (by simp), volume_head]
    nlinarith [ih fun w m => h w (mem_cons_of_mem _ m), Nat.mul_le_mul_left (volume A) (h v mem_cons_self)]
theorem sumOn_flat (n : A.Nodup) (f : ℕ → 𝔽) : sumOn A (fun ξ => f (flat.V A (A.map ξ))) η = ∑ i ∈ Finset.range (volume A), f i := by
  induction A generalizing f η with
  | nil => simp [sumOn, flat_nil, volume]
  | cons v A ih =>
    obtain ⟨k, n⟩ := nodup_cons.1 n
    refine (Finset.sum_congr rfl fun i _ => (sumOn_congr' fun ξ _ b => ?_).trans (ih n fun j => f (volume A * i + j))).trans ?_
    · rw [map_cons, flat_cons (by simp), b v k, Function.update_self]
    · rw [volume_head]; induction v.size with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, add_mul, one_mul, Finset.sum_range_add, mul_comm m]
theorem sumVal_at : sumVal θ A ts (assign ξ (A.zip (A.map η))) = sumVal θ A ts η := by
  rw [sumVal_eq, sumVal_eq]; exact congrArg _ (map_congr_left fun t _ => reads_val _ _ fun v m => assign_zip_map m.2)
theorem named_val (h : a.Good) (k : (∃ x, a.kind = .named x) ∨ a.kind = .pending ∨ a.parts ≠ []) (r : InRange η) :
    a.val θ (a.axes.map η) = sumVal θ a.axes a.parts η := by
  rcases k with ⟨_, k⟩ | k | k
  iterate 2 rw [atom_val_eq, k]; exact sumVal_at
  exact h.fine.parts k θ η r
/-! ## Alike atoms -/
theorem grid_same {t u : Grid.V} (c : Grid.cut.V t = Grid.cut.V u) (e : Grid.axes.V t = Grid.axes.V u) :
    t.bit = u.bit ∧ t.table.width = u.table.width ∧ t.j1 = u.j1 := by
  simp only [Grid.cut.V, Grid.axes.V, Grid.place.V, map, cons_append, nil_append, cons.injEq, append_assoc] at c e
  obtain ⟨id, J1, -, slots, width, rows, a, b, c, d, -⟩ := c
  obtain ⟨a, e⟩ := append_inj e.2 a; obtain ⟨b, e⟩ := append_inj e b; obtain ⟨c, e⟩ := append_inj e c; obtain ⟨d, e⟩ := append_inj e d
  have : t.Abreast = u.Abreast := by simp only [Grid.V.Abreast, *]
  refine ⟨?_, width, a⟩; funext θ is p; simp only [Grid.V.bit, *]
theorem Atom.V.Good.alike (h : a.Good) (g : b.Good) (e : a == b) : a.axes = b.axes ∧ a.val θ = b.val θ := by
  have x := h.fine; have y := g.fine
  obtain ⟨⟨⟨⟨⟨id, tag⟩, axes⟩, -⟩, mark⟩, no⟩ := by simpa only [Atom.alike.V, Bool.and_eq_true, decide_eq_true_eq] using show Atom.alike.V a b from e
  replace id := eq_of_beq id; replace mark := eq_of_beq mark; replace tag : a.tag.Same b.tag := of_decide_eq_true tag
  refine ⟨axes, funext fun is => ?_⟩
  have core (n : a.tag.number ≠ none) : a.core = b.core := (x.tagged n).symm.trans ((tag.2 n).trans (y.tagged (tag.1 ▸ n)))
  have core := fun n => congrFun (core n) fun l => θ (l.headD 0) l.tail
  have p := x.kind; have q := y.kind; have u := x.untagged; have w := fun n => y.untagged (tag.1 ▸ n)
  unfold Atom.V.core at core; rw [atom_val_eq, atom_val_eq]
  have v := (atom_val_eq (θ := θ) (a := a) (is := is)).symm; have v' := atom_val_eq (θ := θ) (a := b) (is := is)
  generalize a.kind = k, b.kind = k' at *
  by_cases n : a.tag.number = none
  · replace u := u n; replace w := w n
    rcases k with _ | _ | _ | (_ | _) | _ | _ | ⟨_ | _, _⟩ | _ <;> first | exact u.elim | skip
    all_goals rcases k' with _ | _ | _ | (_ | _) | _ | _ | ⟨_ | _, _⟩ | _ <;> first | exact w.elim | skip
    all_goals simp [Kind.mark.V, default, Prod.ext_iff] at mark u w
    · have := grid_same mark.1 (p.1.symm.trans (axes.trans q.1)); simp only [Kind.V.val, this, mark.2]
    · simp only [Kind.V.val, mark, axes]
    · rw [u] at no; cases no
    · simp only [Kind.V.val, u, w, axes, id]
  · replace core := core n
    cases k <;> cases k' <;> first | exact v.trans ((congrFun core is).trans v') | skip
    all_goals simp [Kind.mark.V, default, Prod.ext_iff] at mark
    obtain ⟨c, shape⟩ := append_inj mark.2 rfl
    have := grid_same c (p.symm.trans (axes.trans q)); dsimp only at core; simp only [Kind.V.val, this, mark.1, shape, core]
theorem alike_factor {f g : FactorV} (h : f.1.Good) (h' : g.1.Good) (e : f == g) : f.2 = g.2 ∧ f.1.val θ = g.1.val θ :=
  have := Bool.and_eq_true_iff.1 e; ⟨eq_of_beq this.2, (h.alike h' this.1).2⟩
/-- What is alike to something, but not back, is alike to nothing. -/
def Returns (α) [BEq α] : Prop := ∀ x y : α, x == y → y == x ∨ ∀ z, ¬ y == z
theorem perm_of_isPerm {α β} [BEq α] (back : Returns α) {P : α → Prop} {k : α → β} (s : ∀ x y, P x → P y → x == y → k x = k y)
    {l l' : List α} (h : ∀ x ∈ l, P x) (g : ∀ x ∈ l', P x) (e : l.isPerm l') : (l.map k).Perm (l'.map k) := by
  have dead {l l' : List α} {y} (m : y ∈ l') (d : ∀ z, ¬ y == z) : ¬ l.isPerm l' := by
    induction l generalizing l' with
    | nil => cases m <;> simp [isPerm]
    | cons x l ih => exact fun e => ih (by rw [erase_eq_eraseP']; exact (mem_eraseP_of_neg (p := (· == x)) (d x)).2 m) (Bool.and_eq_true_iff.1 e).2
  induction l generalizing l' with
  | nil => cases l'; exacts [.nil, by simp [isPerm] at e]
  | cons x l ih =>
    obtain ⟨c, e'⟩ := Bool.and_eq_true_iff.1 e
    obtain ⟨y, m, p⟩ := contains_iff_exists_mem_beq.1 c
    obtain ⟨z, u, w, -, q, rfl, r⟩ := exists_of_eraseP (p := (· == x)) m ((back x y p).resolve_right fun d => dead m d e)
    rw [erase_eq_eraseP', r] at e'
    rw [map_cons, ← s z x (g z (by simp)) (h x (by simp)) q]
    exact ((ih (fun a m => h a (by simp [m])) (fun a m => g a (by simp at m ⊢; tauto)) e').cons _).trans (perm_middle.map k).symm
theorem returns_atom : Returns Atom.V := fun x y e => by
  have k {x y : Atom.V} : (x == y) = Atom.alike.V x y := rfl
  have s {x y : TagV} : (x == y) = decide (x.Same y) := rfl
  simp only [k, s, Atom.alike.V, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩, -⟩ := e
  exact (em _).imp (fun n => ⟨⟨⟨⟨⟨a.symm, b.1.symm, fun n => (b.2 (b.1 ▸ n)).symm⟩, c.symm⟩, d.symm⟩, f.symm⟩, n⟩) fun n _ p => n p.2
theorem Returns.prod {α β} [BEq α] [BEq β] (h : Returns α) (g : Returns β) : Returns (α × β) := fun x y e => by
  have k {x y : α × β} : x == y ↔ x.1 == y.1 ∧ x.2 == y.2 := Bool.and_eq_true_iff
  simp only [k] at *; have := h _ _ e.1; have := g _ _ e.2; tauto
theorem Returns.lawful {α} [BEq α] [LawfulBEq α] : Returns α := fun _ _ e => .inl (BEq.symm e)
theorem Returns.list {α} [BEq α] (h : Returns α) : Returns (List α)
  | [], [], _ => .inl rfl
  | x :: l, y :: m, e => by
    have k {x y : α} {l m : List α} : x :: l == y :: m ↔ x == y ∧ l == m := Bool.and_eq_true_iff
    have := h _ _ (k.1 e).1; have := h.list _ _ (k.1 e).2
    refine or_iff_not_imp_left.2 fun n z => ?_
    cases z; exacts [nofun, by rw [k] at *; tauto]
theorem returns_term : Returns TermV := fun x y e =>
  ((Returns.lawful.prod (returns_atom.prod .lawful).list) (x.coef, x.factors) (y.coef, y.factors) e).imp id fun n z => n (z.coef, z.factors)
theorem same_of_perm (e : (fs.map fun f => (f.2, f.1.val θ)).Perm (gs.map fun f => (f.2, f.1.val θ))) :
    prodVal θ fs = prodVal θ gs ∧ ∀ v, v ∈ variablesOf.V fs ↔ v ∈ variablesOf.V gs :=
  ⟨funext fun η => by simpa [prodVal_eq, Function.comp_def] using (e.map fun q => q.2 (q.1.map η)).prod_eq,
    fun v => by simpa [variablesOf.V, flatMap_map] using (e.flatMap_right (·.1)).mem_iff (a := v)⟩
theorem isPerm_val (h : Goods fs) (g : Goods gs) (e : fs.isPerm gs) :
    prodVal θ fs = prodVal θ gs ∧ ∀ v, v ∈ variablesOf.V fs ↔ v ∈ variablesOf.V gs := same_of_perm (perm_of_isPerm (returns_atom.prod .lawful) (P := (·.1.Good))
      (fun _ _ p q e => Prod.ext (alike_factor (θ := θ) p q e).1 (alike_factor p q e).2) h.atoms g.atoms e)
theorem alike_val (h : s.Good) (g : t.Good) (e : s == t) : s.val θ free = t.val θ free := by
  obtain ⟨c, fs⟩ := s; obtain ⟨d, gs⟩ := t
  replace e : c == d ∧ fs == gs := Bool.and_eq_true_iff.1 e
  cases eq_of_beq e.1; replace e := e.2; replace h : ∀ f ∈ fs, _ := h.atoms; replace g : ∀ f ∈ gs, _ := g.atoms
  suffices _ from val_same (same_of_perm (θ := θ) (.of_eq this)).2 (same_of_perm (.of_eq this)).1
  induction fs generalizing gs with
  | nil => cases gs; exacts [rfl, nomatch e]
  | cons f fs ih =>
    rcases gs with _ | ⟨y, gs⟩
    · cases e
    obtain ⟨q, e'⟩ := Bool.and_eq_true_iff.1 e
    have := alike_factor (θ := θ) (h f mem_cons_self) (g y mem_cons_self) q
    rw [map_cons, map_cons, this.1, this.2, ih]
    all_goals first | exact e' | exact fun a m => h a (mem_cons_of_mem _ m) | exact fun a m => g a (mem_cons_of_mem _ m)
theorem mem_grouped {g} (h : g ∈ grouped.V fs A) : g ⊆ fs := by
  obtain ⟨_, m', rfl⟩ := mem_map.1 h; obtain ⟨x, m, rfl⟩ := mem_map.1 m'; clear m'
  suffices ∀ i ∈ x.2, i < fs.length by
    intro f k; obtain ⟨i, j, rfl⟩ := mem_map.1 k; rw [getElem!_pos fs i (this i (mem_sortBy.1 j))]; exact getElem_mem _
  clear h; revert x
  refine foldlRecOn (motive := fun G : List (Axes × List ℕ) => ∀ x ∈ G, ∀ i ∈ x.2, i < fs.length) _ _ (fun _ => nofun) fun G ih y k x m i u => ?_
  simp only [partition_eq_filter_filter, mem_append, mem_singleton, mem_filter] at m
  obtain m | rfl := m
  · exact ih x m.1 i u
  · simp only [mem_cons, mem_flatMap, mem_filter] at u
    obtain rfl | ⟨z, p, q⟩ := u; exacts [by simpa using snd_lt_of_mem_zipIdx k, ih z p.1 i q]
/-- Each part reads only its own axes and the cut. -/
theorem splits_apart {parts : List (Axes × List FactorV)} (e : splits.V fs parts A) : parts.Pairwise fun x y =>
    ∀ v, 1 < v.size → v ∉ A → v ∈ x.1 ++ variablesOf.V x.2 → v ∉ y.1 ++ variablesOf.V y.2 := (nodup_flatMap.1 (of_decide_eq_true (Bool.and_eq_true_iff.1 e).2)).2.imp fun h v s n a b =>
      h (a := v) (by simp only [mem_remove, live, mem_filter, mem_eraseDups, a, n]; simp [s]) (by simp only [mem_remove, live, mem_filter, mem_eraseDups, b, n]; simp [s])
/-- Each part is summed over its own variables. -/
theorem splits_val {parts : List (Axes × List FactorV)} (h : Goods fs) (g : ∀ x ∈ parts, Goods x.2) (e : splits.V fs parts A)
    (le : A ⊆ free) (r : InRange η) : val θ free ⟨1, fs⟩ η = (parts.map fun x => val θ free ⟨1, x.2⟩ η).prod := by
  have p := splits_apart e
  have G {parts : List (Axes × List FactorV)} (g : ∀ x ∈ parts, Goods x.2) : Goods (parts.flatMap (·.2)) :=
    goods_iff.2 fun f m => let ⟨x, a, b⟩ := mem_flatMap.1 m; goods_iff.1 (g x a) f b
  have q := isPerm_val (θ := θ) h (G g) (Bool.and_eq_true_iff.1 e).1
  rw [val_same q.2 q.1]; clear q e
  induction p with
  | nil => simp [val_eq, vars.V, variablesOf.V, sumOn, prodVal]
  | @cons x l k _ ih =>
    rw [flatMap_cons, val_append r, ih fun y m => g y (mem_cons_of_mem _ m)]; · rfl
    intro v s a b; have := ((g x mem_cons_self).pos v a).1
    obtain ⟨f, m, b⟩ := mem_variablesOf.1 b; obtain ⟨y, m, c⟩ := mem_flatMap.1 m
    exact le (not_not.1 fun n => k y m v (by omega) n (mem_append_right _ a) (mem_append_right _ (mem_variablesOf.2 ⟨f, c, b⟩)))
/-! ## Without masks -/
theorem Atom.V.Good.sized (h : a.Good) : Atom.sized.V a = a.axes := ext_getElem (by simp [Atom.sized.V, masked]) fun i _ k => by
  have : a.masks[i]?.getD [] = [] := by cases e : a.masks[i]?; exacts [rfl, h.fine.masks _ (mem_of_getElem? e)]
  simp only [Atom.sized.V, masked, getElem_mapIdx, this]; exact unmask (h.fine.axes _ (getElem_mem _)).2
theorem sizedBy_eq (h : Goods fs) {v} (m : v.masks = []) : sizedBy.V fs v = v := by
  unfold sizedBy.V; rw [flatMap_eq_nil_iff.2]
  · exact unmask m
  intro f k; split; · rfl
  cases e : lookup v (f.2.zip f.1.masks); · rfl
  obtain ⟨_, _, e, -⟩ := lookup_eq_some_iff.1 e
  exact (h.atoms f k).fine.masks _ (of_mem_zip (a := v) (l₁ := f.2) (by simp [e])).2
theorem masksOf_eq (h : Goods fs) : masksOf.V fs = [] := by
  unfold masksOf.V; rw [flatMap_eq_nil_iff.2]; · rfl
  exact fun f k => flatMap_eq_nil_iff.2 fun x m => by simp [(h.atoms f k).fine.masks x.2 (of_mem_zip m).2]
theorem confined_eq (h : Unmasked A) : confined.V t A B = t := by
  unfold confined.V; rw [filterMap_eq_nil_iff.2 fun x m => if_pos (.inl (h _ (of_mem_zip m).1)), append_nil]
theorem under_eq (h : Unmasked A) : under.V t A = t := by
  unfold under.V; rw [filter_eq_nil_iff.2 fun x m => by simp [h x m], map_nil, append_nil]
theorem unmasked_eq (h : t.Good) : unmasked.V t = t := by
  unfold unmasked.V; rw [filter_eq_nil_iff.2]; · rfl
  intro f m; simp only [decide_eq_true_eq]; rintro ⟨-, n, k⟩
  have := (h.atoms f m).fine.untagged n
  cases e : f.1.kind <;> simp [e] at k this
theorem spread_is (u : Unmasked A) : spread.V t A = ⟨t.coef * volume (A.eraseDups.removeAll (vars.V t)), t.factors⟩ := by
  unfold spread.V
  rw [confined_eq fun v m => u v (mem_eraseDups.1 (mem_filter.1 m).1), filter_filter, removeAll,
    filter_congr fun v m => by rw [unmask (u v (mem_eraseDups.1 m)), u v (mem_eraseDups.1 m)]]
  simp
theorem spread_val (h : t.Good) (u : Unmasked A) (n : A.Nodup) : (spread.V t A).Good ∧ (spread.V t A).factors = t.factors ∧
    (spread.V t A).val θ [] η = sumOn A (t.val θ A) η := by
  rw [spread_is u]
  refine ⟨h.sub (den_times_ne h.coef (by simp)) fun _ => id, rfl, ?_⟩
  rw [val_eq (t := t), ← sumOn_append, sumOn_same (l := A ++ (vars.V t).removeAll A) (l' := A.eraseDups.removeAll (vars.V t) ++ vars.V t)
    (n.append (nodup_variablesOf.filter _) fun v a b => (mem_remove.1 b).2 a)
    (((nodup_dedup _).filter _).append nodup_variablesOf fun v a => (mem_remove.1 a).2)
    fun v => by simp only [mem_append, mem_remove, mem_eraseDups]; tauto, sumOn_append,
    sumOn_const ((reads_product.sumOn _).mono fun v a => (a.2 a.1).elim), val_eq, ← sumOn_smul, Halved.cast_mul_of_ne_zero h.coef (by simp)]
  simp [vars.V, mul_comm, mul_left_comm, mul_assoc]
/-! ## Values -/
theorem makes_evaluable : Makes (evaluable.V fs) fun _ => AllShown fs := Makes.require.mono fun _ h f m => by
  have := all_eq_true.1 h f m
  cases e : f.1.kind <;> simp [e] at this ⊢
theorem value_eq (h : t.Good) (k : AllShown t.factors) (at' tidy) : value.V t at' tidy = t.val θ (at'.map (·.1)) (assign η at') := by
  have o : ((vars.V t).filter fun v => (lookup v at').isNone) = (vars.V t).removeAll (at'.map (·.1)) := filter_congr fun v _ => by
    induction at' with
    | nil => rfl
    | cons x l ih => by_cases e : v = x.1 <;> simp_all [lookup, beq_eq_false_iff_ne.2]
  unfold value.V
  simp only [masksOf_eq h.goods, map_nil, eraseDups_nil, prod_nil, mul_one]
  rw [val_eq, ← o, overAll_sizes (η := assign η at') ((show (vars.V t).Nodup from nodup_variablesOf).filter _)]
  refine sumOn_congr' fun ξ _ b => congrArg _ (prodVal_eq ▸ congrArg _ (map_congr_left fun f m => ?_))
  rw [map_congr_left (g := ξ) fun v p => ?_, atom_val_eq]
  · obtain ⟨_, e⟩ | ⟨_, _, e⟩ := k f m <;> rw [e] <;> rfl
  have p : v ∈ vars.V t := mem_variablesOf.2 ⟨f, m, p⟩
  rw [lookup_append]
  cases e : lookup v at'
  · rw [Option.none_or, Option.get!_eq_getD]; exact assign_zip_map (η := default) (by simp [p, e])
  · simp [b v (by simp [e]), assign, e]
theorem expanded_shown (k : AllShown t.factors) : expanded.V t free = [t] := by
  unfold expanded.V; rw [opened.V, findIdx?_eq_none_iff.2]; · rfl
  intro f m; obtain ⟨_, e⟩ | ⟨_, _, e⟩ := k f m <;> simp [e]
theorem makes_numbered (h : ∀ id tag, tag.number ≠ none → tag.meant = a.core → a.axes.Nodup → (∀ v ∈ a.axes, 0 < v.size) → Atom.V.Good { a with id, tag }) :
    Makes (Atom.numbered.V a) fun x => x.Good ∧ ∃ id tag, x = { a with id, tag } := by
  refine .bind (Q := fun x => ∃ n, x = { a with tag := ⟨some n, a.core⟩ }) (.bind (Q := fun x => ∃ n, x = ⟨some n, a.core⟩)
    (.bind (fun _ => Gives.fresh.mono fun _ _ _ _ => trivial) fun n _ => .pure ⟨n, rfl⟩) fun _ ⟨n, e⟩ => .pure ⟨n, e ▸ rfl⟩) ?_
  rintro _ ⟨n, rfl⟩
  refine .bind .require fun _ k => .pure ⟨h _ _ nofun rfl ?_ ?_, _, _, rfl⟩ <;> simp at k <;> tauto
theorem makes_public (u : Unmasked A) {kind name bulk link bits} (g : ∀ x ∈ ts, x.Good) (k : (∃ e, kind = .known e) ∨ kind = .pending)
    (r : ∀ θ θ', sumVal θ A ts = sumVal θ' A ts) (p : ∀ e, kind = .known e → ts ≠ [] → (∀ v ∈ A, 0 < v.size) →
      ∀ θ η, InRange η → e (A.map η) = sumVal θ A ts η)
    (small : ∀ e, kind = .known e → ∀ is, Forall₂ (· < ·) is (sizes A) → Modest (127 + bits) (e is) := by intros; trivial) : Makes (Atom.numbered.V (Atom.laid.V
      ⟨0, name, A, kind, [], ts, bulk, link, [], 0, [], [], (0, 0, 0), ⟨none, 0⟩, bits, false, false, false, 92⟩))
      fun x => x.Good ∧ x.axes = A ∧ x.kind = kind ∧ (x.reads = [] ∧ x.point = []) ∧ x.parts = ts := by
  simp only [Atom.laid.V, u.bare]
  refine (makes_numbered fun id tag n m d s => Atom.V.good_iff.2 ⟨⟨d, fun v a => ⟨s v a, u v a⟩, by simpa [Unmasked] using u, rfl, rfl, rfl, rfl,
    fun e θ η i => ?_, fun θ θ' _ => funext fun _ => ?_, ?_, fun _ => m.trans (funext₂ fun _ _ => ?_), (absurd · n)⟩, g⟩).mono
    fun _ ⟨a, _, _, e⟩ => ⟨a, e ▸ ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩⟩ <;> obtain ⟨x, rfl⟩ | rfl := k <;> simp only [Atom.V.core, atom_val_eq, Kind.V.val]
  exacts [p x rfl e s θ η i, sumVal_at, congrFun (r ..) _, small x rfl]
theorem makes_known (u : Unmasked A) {e name} (small : ∀ is, Forall₂ (· < ·) is (sizes A) → Modest 127 (e is) := by intros; trivial) :
    Makes (knownOn.V A e name) fun x => x.Good ∧ x.axes = A ∧ x.kind = .known e ∧ x.reads = [] ∧ x.point = [] :=
  (makes_public u (ts := []) nofun (.inl ⟨e, rfl⟩) (fun _ _ => rfl) (fun _ _ n => (n rfl).elim) (by rintro _ ⟨⟩; exact small)).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem val_public (h : t.Good) (p : isPublic.V t) : t.val θ free = t.val θ' free := h.val_reads fun f m i k => by
  have := filter_eq_nil_iff.1 (isEmpty_iff.1 p) f m
  simp [Atom.secret.V] at this; simp [this] at k
theorem array_eq (h : ∀ x ∈ ts, x.Good ∧ AllShown x.factors) (u : Unmasked A) : (Tensor.array.V ⟨B, ts⟩ A).entry (A.map η) = sumVal θ A ts η := by
  simp only [Tensor.array.V, u.bare, under_eq u]
  rw [flatMap_congr fun x m => expanded_shown (h x m).2, ← sumVal_at (ξ := η), sumVal_eq, flatMap_singleton']
  exact congrArg _ (map_congr_left fun x m => by rw [value_eq (θ := θ) (η := η) (h x m).1 (h x m).2, map_fst_zip (by simp)])
twinM publicSum
theorem makes_publicSum (h : ∀ x ∈ ts, x.Good ∧ isPublic.V x) (u : Unmasked A) {least} : Makes (publicSum.V ts A least) fun x =>
    x.Good ∧ x.axes = A ∧ ∀ θ η, InRange η → x.val θ (A.map η) = sumVal θ A ts η := by
  have r θ θ' : sumVal θ A ts = sumVal θ' A ts := funext fun η => by
    rw [sumVal_eq, sumVal_eq, map_congr_left fun x m => congrFun (val_public (h x m).1 (h x m).2) η]
  unfold publicSum.V; refine Makes.require.bind fun _ _ => ?_; dsimp only; split
  · refine (makes_public u (fun x m => (h x m).1) (.inr rfl) r nofun).mono fun x ⟨a, b, c, _, d⟩ => ⟨a, b, fun θ η i => ?_⟩
    rw [← b, ← d]; exact named_val a (.inr (.inl c)) i
  refine .bind makes_evaluable fun _ k => ?_
  have e (s : ∀ v ∈ A, 0 < v.size) θ η (i : InRange η) : KL.clip (tops (sizes A)) (Tensor.array.V ⟨[], ts⟩ A).entry (A.map η) = sumVal θ A ts η :=
    (clip_inside (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (forall₂_same.2 fun v m => i v (s v m))))).trans
      (array_eq (fun x m => ⟨(h x m).1, fun f p => k f (mem_flatMap.2 ⟨x, m, p⟩)⟩) u)
  refine (makes_public u (fun x m => (h x m).1) (.inl ⟨_, rfl⟩) r (by rintro _ ⟨⟩ -; exact e)).mono fun x ⟨a, b, c, _⟩ => ⟨a, b, fun θ η i => ?_⟩
  rw [atom_val_eq, c]; exact e (fun v m => (a.fine.axes v (b ▸ m)).1) θ η i
end Readable.Direct.Mod
