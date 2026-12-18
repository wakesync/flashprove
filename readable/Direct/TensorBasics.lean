-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Values of terms: basic facts. -/
import Direct.Coding
import Direct.Tensor
import Direct.Quiet
import Direct.Luck
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open Direct List TermOf
local notation "𝔽" => Direct.F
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
theorem mem_variablesOf {v} : v ∈ variablesOf.V fs ↔ ∃ f ∈ fs, v ∈ f.2 := by simp only [variablesOf.V, mem_eraseDups, mem_flatMap]
theorem nodup_variablesOf : (variablesOf.V fs).Nodup := nodup_dedup _
theorem val_eq : t.val θ free = sumOn ((vars.V t).removeAll free) fun η => t.coef * prodVal θ t.factors η := by cases t; rw [TermOf.val]; rfl
theorem prodVal_eq : prodVal θ fs η = (fs.map fun f => f.1.val θ (f.2.map η)).prod := by
  induction fs with
  | nil => rw [prodVal]; rfl
  | cons f _ ih => cases f; rw [prodVal, factorVal, ih]; rfl
theorem sumVal_eq : sumVal θ free ts η = (ts.map (·.val θ free η)).sum := by induction ts <;> simp [sumVal, *]
theorem atom_val_eq {is} : a.val θ is = ind (Opened (a.kind.Whole a.name) (masked a.axes a.masks) is) *
    a.kind.val θ a.axes is (sumVal θ a.axes a.parts (assign 0 (a.axes.zip is))) := by cases a; rw [Atom.V.val]
theorem bare_val (h : Unmasked (Atom.sized.V a)) {is} : a.val θ is = a.kind.val θ a.axes is (sumVal θ a.axes a.parts (assign 0 (a.axes.zip is))) := by
  rw [atom_val_eq, ind_pos (by exact Unmasked.opened h), one_mul]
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
theorem TermOf.Good.sub (h : t.Good) {c : ℚ} (d : (c.den : 𝔽) ≠ 0) (m : fs ⊆ t.factors) : TermOf.Good (⟨c, fs⟩ : TermV) := ⟨⟨d, fun f k => h.vars f (m k)⟩, fun f k => h.atoms f (m k)⟩
theorem TermOf.Good.goods (h : t.Good) : Goods t.factors := h.sub (by simp) fun _ => id
theorem Atom.V.Good.fine (h : a.Good) : a.Fine := (Atom.V.good_iff.1 h).1
theorem goods_iff : Goods fs ↔ ∀ f ∈ fs, f.1.Good ∧ sizes f.2 = sizes f.1.axes ∧ Unmasked f.2 :=
  ⟨fun h f m => ⟨h.atoms f m, h.vars f m⟩, fun h => ⟨⟨by simp, fun f m => (h f m).2⟩, fun f m => (h f m).1⟩⟩
theorem goods_append : Goods (fs ++ gs) ↔ Goods fs ∧ Goods gs := by simp only [goods_iff, forall_mem_append]
theorem prodVal_append : prodVal θ (fs ++ gs) η = prodVal θ fs η * prodVal θ gs η := by simp [prodVal_eq]
theorem sumVal_append : sumVal θ free (ts ++ ts') η = sumVal θ free ts η + sumVal θ free ts' η := by simp [sumVal_eq]
theorem den_times_ne {c d : ℚ} (h : (c.den : 𝔽) ≠ 0) (g : (d.den : 𝔽) ≠ 0) : ((c * d).den : 𝔽) ≠ 0 := fun e => by
  obtain ⟨k, u⟩ := Rat.mul_den_dvd c d; exact mul_ne_zero h g (by rw [← Nat.cast_mul, u, Nat.cast_mul, e, zero_mul])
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
theorem Atom.V.Fine.bare (h : a.Fine) : bare (Atom.sized.V a) = a.axes := bare_masked.trans (Unmasked.bare fun v m => (h.axes v m).2)
theorem sum_val (u : Unmasked a.axes) (k : (∃ x, a.kind = .named x) ∨ a.kind = .pending) :
    a.val θ (a.axes.map η) = ind (Alive (many (Atom.sized.V a)) η) * sumVal θ a.axes a.parts η := by
  rw [← opened_false, Atom.sized.V, bare_masked, u.bare]
  rcases k with ⟨_, k⟩ | k <;> rw [atom_val_eq, k, sumVal_at] <;> rfl
theorem named_val (h : a.Good) (k : (∃ x, a.kind = .named x) ∨ a.kind = .pending ∨ a.parts ≠ []) (r : InRange η) :
    a.val θ (a.axes.map η) = ind (Alive (many (Atom.sized.V a)) η) * sumVal θ a.axes a.parts η :=
  (or_assoc.2 k).elim (sum_val fun v m => (h.fine.axes v m).2) (h.fine.parts · θ η r)
/-- An atom is 0 where it isn't alive. -/
theorem dead_val (h : a.Good) (dead : ¬Alive (many (Atom.sized.V a)) η) : a.val θ (a.axes.map η) = 0 := by
  rw [← opened_false, h.fine.bare] at dead; rw [atom_val_eq, ind_neg fun o => dead fun q m l => o q m (l.imp_right False.elim), zero_mul]
theorem live_val (h : a.Good) (live : Alive (Atom.sized.V a) η) : a.val θ (a.axes.map η) = a.kind.val θ a.axes (a.axes.map η) (sumVal θ a.axes a.parts η) := by
  rw [← opened_true trivial, h.fine.bare] at live; rw [atom_val_eq, ind_pos (by exact fun q m _ => live q m (.inr trivial)), one_mul, sumVal_at]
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
  obtain ⟨⟨⟨⟨⟨id, tag⟩, axes⟩, masks⟩, mark⟩, no⟩ := by simpa only [Atom.alike.V, Bool.and_eq_true, decide_eq_true_eq] using show Atom.alike.V a b from e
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
    rcases k with _ | _ | _ | (_ | _) | _ | _ | ⟨_ | _ | _, _⟩ | _ <;> first | exact u.elim | skip
    all_goals rcases k' with _ | _ | _ | (_ | _) | _ | _ | ⟨_ | _ | _, _⟩ | _ <;> first | exact w.elim | skip
    all_goals simp [Kind.mark.V, default, Prod.ext_iff] at mark
    · have := grid_same mark.1 (p.1.symm.trans (axes.trans q.1)); simp only [Kind.V.val, Kind.V.Whole, this, mark.2, axes, masks]
    · simp only [Kind.V.val, Kind.V.Whole, mark, axes, masks]
    iterate 2 (rw [show a.id = 0 from u] at no; cases no)
    · exact (u.1 (id.trans w)).elim
    · simp only [Kind.V.val, Kind.V.Whole, u.2.2.2, w.2.2.2, ne_eq, u.2.1, w.2.1, axes, id, masks]
    all_goals simp only [Kind.V.val, Kind.V.Whole, u.2, w.2, ne_eq, u.1, w.1, axes, id, masks]
  · replace core := core n
    cases k <;> cases k' <;> first | exact v.trans ((congrFun core is).trans v') | skip
    all_goals simp [Kind.mark.V, default, Prod.ext_iff] at mark
    obtain ⟨c, shape⟩ := append_inj mark.2 rfl
    have := grid_same c (p.1.symm.trans (axes.trans q.1)); dsimp only at core; simp only [Kind.V.val, Kind.V.Whole, this, mark.1, shape, core, axes, masks]
theorem alike_masks (e : a == b) : a.masks = b.masks := by
  have : Atom.alike.V a b := e
  simp only [Atom.alike.V, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.2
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
/-! ## Masks -/
/-- One of the factors has the mask on the variable. -/
def Marks (fs : List FactorV) (v : Axis) (m : Mask) : Prop := m ∈ (sizedBy.V fs v).masks
/-- A mask as numbers bounds nothing. -/
def Atom.V.Numbers (a : Atom.V) : Prop := a.name = "masks" ∧ ∃ e, a.kind = .known e
theorem marks_iff {v m} : Marks fs v m ↔ ∃ f ∈ fs, ¬f.1.Numbers ∧ ∃ ms ∈ (f.2.zip f.1.masks).lookup v, m ∈ ms := by
  simp only [Marks, sizedBy.V, mem_sortBy, mem_eraseDups, mem_flatMap, Atom.V.Numbers]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  cases lookup v (f.2.zip f.1.masks) <;> cases f.1.kind <;> simp
omit [Setting] in
theorem mem_of_lookup {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {v x} (h : x ∈ l.lookup v) : (v, x) ∈ l := by
  obtain ⟨_, _, e, -⟩ := lookup_eq_some_iff.1 h; simp [e]
theorem Marks.mono {v m} (h : Marks fs v m) (s : fs ⊆ gs) : Marks gs v m := let ⟨f, a, b⟩ := marks_iff.1 h; marks_iff.2 ⟨f, s a, b⟩
theorem marks_append {v m} : Marks (fs ++ gs) v m ↔ Marks fs v m ∨ Marks gs v m := by simp only [marks_iff, mem_append, or_and_right, exists_or]
theorem Marks.mem {v m} (h : Marks fs v m) : v ∈ variablesOf.V fs :=
  let ⟨f, a, _, _, b, _⟩ := marks_iff.1 h; mem_variablesOf.2 ⟨f, a, (of_mem_zip (mem_of_lookup b)).1⟩
theorem Goods.fits (h : Goods fs) : ∀ f ∈ fs, ∀ q ∈ f.2.zip f.1.masks, ∀ m ∈ q.2, m.Fits q.1.size := fun f k =>
  fitted_masked (h.vars f k).1 (h.atoms f k).fine.masks
theorem Marks.fits {v m} (k : Marks fs v m) (h : Goods fs) : m.Fits v.size :=
  let ⟨f, a, _, _, b, c⟩ := marks_iff.1 k; h.fits f a _ (mem_of_lookup b) m c
theorem fitted_sizedBy (h : Goods fs) : Fitted (A.map (sizedBy.V fs)) := forall_mem_map.2 fun v _ _ k => Marks.fits (v := v) k h
theorem Goods.dead (h : Goods fs) {f q m} (a : f ∈ fs) (b : q ∈ f.2.zip f.1.masks) (c : m ∈ q.2) (l : 1 < q.1.size ∨ f.1.kind.Whole f.1.name)
    (off : ¬m.On (η q.1)) : prodVal θ fs η = 0 := prodVal_eq.trans (prod_eq_zero (mem_map.2 ⟨f, a, by
  rw [atom_val_eq, opened_masked (h.vars f a).1, ind_neg fun o => off (o q b l m c), zero_mul]⟩))
/-- The product is 0 where the mask is. -/
theorem Marks.dead {v m} (k : Marks fs v m) (h : Goods fs) (l : 1 < v.size) (off : ¬m.On (η v)) : prodVal θ fs η = 0 :=
  let ⟨_, a, _, _, b, c⟩ := marks_iff.1 k; h.dead a (mem_of_lookup b) c (.inl l) off
theorem mem_masksOf {x} : x ∈ masksOf.V fs ↔ ∃ f ∈ fs, ∃ q ∈ f.2.zip f.1.masks, x.1 ∈ q.2 ∧
    (1 < q.1.size ∧ x.2 = some q.1 ∨ q.1.size ≤ 1 ∧ f.1.name ≠ "ones" ∧ x.2 = none) := by
  simp only [masksOf.V, mem_sortBy, mem_eraseDups, mem_flatMap]
  refine exists_congr fun f => and_congr_right fun _ => exists_congr fun q => and_congr_right fun _ => ?_
  obtain ⟨m, v⟩ := x; split_ifs with a b <;> simp_all [eq_comm (a := v)]
def Maskless (fs : List FactorV) : Prop := ∀ f ∈ fs, ∀ ms ∈ f.1.masks, ms = []
theorem sizedBy_eq {v} (h : ∀ m, ¬Marks fs v m) (m : v.masks = []) : sizedBy.V fs v = v := by
  have : (sizedBy.V fs v).masks = [] := eq_nil_iff_forall_not_mem.2 h
  unfold sizedBy.V at *; dsimp only at *; rw [this]; exact unmask m
theorem Maskless.marks (h : Maskless fs) {v m} : ¬Marks fs v m := fun k =>
  let ⟨f, a, _, _, b, c⟩ := marks_iff.1 k; by simp [h f a _ (of_mem_zip (mem_of_lookup b)).2] at c
theorem masksOf_eq (h : Maskless fs) : masksOf.V fs = [] := eq_nil_iff_forall_not_mem.2 fun _ k =>
  let ⟨f, a, _, b, c, _⟩ := mem_masksOf.1 k; by simp [h f a _ (of_mem_zip b).2] at c
theorem ones_val {v name i} : (ones.V v name).val θ [i] = ind (1 < v.size ∨ name ≠ "ones" → ∀ m ∈ v.masks, m.On i) := by
  simp [atom_val_eq, ones.V, Atom.laid.V, Kind.V.val, Kind.V.Whole, Opened, masked, bare]
theorem good_ones {v name} (p : 0 < v.size) (f : ∀ m ∈ v.masks, m.Fits v.size) : (ones.V v name).Good := by
  refine Atom.V.good_iff.2 ⟨⟨nodup_singleton _, forall_mem_singleton.2 ⟨p, rfl⟩, forall_mem_singleton.2 f, rfl, le_rfl, (absurd rfl ·),
    fun _ _ _ => funext fun _ => by simp only [atom_val_eq, ones.V, Atom.laid.V, Kind.V.val], (absurd rfl ·), (absurd rfl ·), fun _ => ?_⟩, nofun, nofun⟩
  by_cases e : name = "ones" <;> simp [ones.V, Atom.laid.V, e, bare] <;> funext is <;> simp [fixedEntry]
theorem goods_ones {v w : Axis} {name} (p : 0 < v.size) (f : ∀ m ∈ v.masks, m.Fits v.size) (e : w.size = v.size) (u : w.masks = []) :
    Goods [(ones.V v name, [w])] := goods_iff.2 (forall_mem_singleton.2 ⟨good_ones p f, congrArg (· :: []) e, forall_mem_singleton.2 u⟩)
theorem TermOf.Good.append (h : t.Good) (g : Goods fs) : TermOf.Good (⟨t.coef, t.factors ++ fs⟩ : TermV) :=
  TermOf.Good.sub (goods_append.2 ⟨h.goods, g⟩) h.coef fun _ => id
/-- Axes with masks, and variables for them. -/
def FitsOn (A B : Axes) : Prop := ∀ q ∈ A.zip B, q.1.masks ≠ [] → (∀ m ∈ q.1.masks, m.Fits q.1.size) ∧ 0 < q.1.size ∧ q.2.size = q.1.size ∧ q.2.masks = []
omit [Setting] in
theorem zip_bare : A.zip (bare A) = A.map fun v => (v, { v with masks := [] }) := map_prod_left_eq_zip.symm
theorem Fitted.fitting (h : Fitted A) (p : ∀ v ∈ A, 0 < v.size) : FitsOn A (bare A) :=
  by rw [FitsOn, zip_bare]; exact forall_mem_map.2 fun v m _ => ⟨h v m, p v m, rfl, rfl⟩
theorem confined_good (h : t.Good) (f : FitsOn A B) : (confined.V t A B).Good := h.append (goods_iff.2 fun x k => by
  obtain ⟨q, a, b⟩ := mem_filterMap.1 k; split at b <;> cases b
  obtain ⟨c, d, e, u⟩ := f q a (by tauto); exact goods_iff.1 (goods_ones d c e u) _ (.head _))
theorem confined_prod (h : t.Good) (f : FitsOn A B) : prodVal θ (confined.V t A B).factors η = ind (Opened False A (B.map η)) * prodVal θ t.factors η := by
  unfold confined.V; rw [prodVal_append, mul_comm]
  by_cases z : prodVal θ t.factors η = 0; · simp [z]
  congr 1; rw [Opened, zip_map_right, forall_mem_map, ← prod_ind]; unfold FitsOn at f
  generalize A.zip B = l at f; induction l with
  | nil => exact prodVal_eq
  | cons q l ih =>
    rw [forall_mem_cons] at f; rw [map_cons, prod_cons, ← ih f.2, filterMap_cons]
    by_cases c : q.1.masks = [] ∨ q.1.masks ⊆ (sizedBy.V t.factors q.2).masks
    · rw [if_pos c, ind_pos, one_mul]; intro l m k; have n := ne_nil_of_mem k
      exact by_contra fun off => z (Marks.dead (c.resolve_left n k) h.goods (by simpa [(f.1 n).2.2.1] using l) off)
    · rw [if_neg c]; simp [prodVal_eq, ones_val]
theorem confined_vars {v} : v ∈ vars.V (confined.V t A B) ↔ v ∈ vars.V t ∨ ∃ w, (w, v) ∈ A.zip B ∧ w.masks ≠ [] := by
  simp only [vars.V, confined.V, mem_variablesOf, mem_append, or_and_right, exists_or, mem_filterMap]
  refine ⟨.imp_right fun ⟨_, ⟨q, a, b⟩, c⟩ => ?_, fun h => h.elim .inl fun ⟨w, a, b⟩ => ?_⟩
  · split at b <;> cases b
    cases mem_singleton.1 c; exact ⟨q.1, a, by tauto⟩
  by_cases c : w.masks ⊆ (sizedBy.V t.factors v).masks
  · obtain ⟨m, k⟩ := exists_mem_of_ne_nil _ b; exact .inl (mem_variablesOf.1 (Marks.mem (c k)))
  · exact .inr ⟨_, ⟨_, a, if_neg (by tauto)⟩, .head _⟩
theorem confined_marks {v m} : Marks (confined.V t A B).factors v m ↔ Marks t.factors v m ∨ ∃ w, (w, v) ∈ A.zip B ∧ m ∈ w.masks := by
  rw [confined.V, marks_append]
  refine ⟨.imp_right fun k => ?_, fun h => h.elim .inl fun ⟨w, a, b⟩ => ?_⟩
  · obtain ⟨_, k, -, _, c, d⟩ := marks_iff.1 k; obtain ⟨q, a, b⟩ := mem_filterMap.1 k; split at b <;> cases b
    cases mem_singleton.1 (mem_of_lookup c); exact ⟨q.1, a, d⟩
  by_cases c : w.masks ⊆ (sizedBy.V t.factors v).masks; · exact .inl (c b)
  exact .inr (marks_iff.2 ⟨_, mem_filterMap.2 ⟨_, a, if_neg (not_or.2 ⟨ne_nil_of_mem b, c⟩)⟩, fun k => by simpa [ones.V, Atom.laid.V] using k.1,
    w.masks, by simp [ones.V, Atom.laid.V], b⟩)
/-- A factor on free variables comes out of the sum. -/
theorem val_gated {g : (Axis → ℕ) → 𝔽} (c : s.coef = t.coef) (p : ∀ η, prodVal θ s.factors η = g η * prodVal θ t.factors η)
    (r : ReadsOnly g (· ∈ free)) (h : ∀ v ∉ free, v ∈ vars.V s ↔ v ∈ vars.V t) : s.val θ free η = g η * t.val θ free η := by
  rw [val_eq, val_eq, ← sumOn_mul (r.mono fun v a b => (mem_remove.1 b).2 a), sumOn_same (l := (vars.V s).removeAll free) (l' := (vars.V t).removeAll free)
    (nodup_variablesOf.filter _) (nodup_variablesOf.filter _) fun v => by rw [mem_remove, mem_remove]; exact and_congr_left (h v)]
  simp only [c, p, mul_left_comm]
theorem confined_val' (h : t.Good) (f : FitsOn A B) (s : ∀ q ∈ A.zip B, q.1.masks ≠ [] → q.2 ∈ free) :
    (confined.V t A B).val θ free η = ind (Opened False A (B.map η)) * t.val θ free η :=
  val_gated (g := fun η => ind (Opened False A (B.map η))) rfl (fun _ => confined_prod h f) (fun _ _ e => by
    simp only [Opened, zip_map_right, forall_mem_map]
    exact congrArg _ (propext (forall₅_congr fun q a _ m c => by simp [e _ (s q a (ne_nil_of_mem c))])))
    fun v n => confined_vars.trans (or_iff_left fun ⟨_, a, b⟩ => n (s _ a b))
theorem confined_val (h : t.Good) (f : FitsOn A B) (s : B ⊆ free) : (confined.V t A B).val θ free η = ind (Opened False A (B.map η)) * t.val θ free η :=
  confined_val' h f fun _ a _ => s (of_mem_zip a).2
theorem under_good (h : t.Good) (f : Fitted A) (p : ∀ v ∈ A, 0 < v.size) : (under.V t A).Good := h.append (goods_iff.2 (forall_mem_map.2 fun v k =>
  goods_iff.1 (goods_ones (w := { v with masks := [] }) (p v (mem_filter.1 k).1) (f v (mem_filter.1 k).1) rfl rfl) _ (.head _)))
theorem under_prod : prodVal θ (under.V t A).factors η = ind (Alive A η) * prodVal θ t.factors η := by
  unfold under.V; rw [prodVal_append, mul_comm, prodVal_eq, map_map]
  simp only [Function.comp_def, bare, map, ones_val, prod_ind]
  congr 2; simp only [mem_filter, Alive, eq_iff_iff]
  exact ⟨fun a v k m c => a v ⟨k, by simpa using ne_nil_of_mem c⟩ (by simp) m c, fun a v k _ => a v k.1⟩
theorem under_vars {v} : v ∈ vars.V (under.V t A) ↔ v ∈ vars.V t ∨ v ∈ bare (A.filter (·.masks ≠ [])) := by
  simp only [vars.V, under.V, mem_variablesOf, mem_append, or_and_right, exists_or, bare, mem_map, exists_exists_and_eq_and, mem_singleton, exists_eq_left]
theorem under_shown (k : AllShown t.factors) : AllShown (under.V t A).factors := forall_mem_append.2 ⟨k, forall_mem_map.2 fun _ _ => .inl ⟨_, rfl⟩⟩
theorem confined_shown (k : AllShown t.factors) : AllShown (confined.V t A B).factors := forall_mem_append.2 ⟨k, fun x m => by
  obtain ⟨q, -, b⟩ := mem_filterMap.1 m; split at b <;> cases b; exact .inl ⟨_, rfl⟩⟩
theorem under_val (s : bare A ⊆ free) : (under.V t A).val θ free η = ind (Alive A η) * t.val θ free η :=
  val_gated (g := fun η => ind (Alive A η)) rfl (fun _ => under_prod) (fun _ _ e => by simp only [alive_congr fun v m => e v (s m)])
    fun v n => under_vars.trans (or_iff_left fun a => n (s (map_subset _ (filter_subset_self _) a)))
theorem unmasked_same (h : t.Good) : let u := unmasked.V t
    u.factors ⊆ t.factors ∧ u.coef = t.coef ∧ (∀ v, v ∈ vars.V u ↔ v ∈ vars.V t) ∧ ∀ θ η, prodVal θ u.factors η = prodVal θ t.factors η := by
  unfold unmasked.V
  refine foldlRecOn (motive := fun u : TermV => u.factors ⊆ t.factors ∧ u.coef = t.coef ∧ (∀ v, v ∈ vars.V u ↔ v ∈ vars.V t) ∧
    ∀ θ η, prodVal θ u.factors η = prodVal θ t.factors η) _ _ ⟨fun _ => id, rfl, fun _ => .rfl, fun _ _ => rfl⟩ fun u ⟨sub, c, vs, p⟩ ⟨a, B⟩ k => ?_
  obtain ⟨k, q⟩ := mem_filter.1 k; obtain ⟨name, n, q⟩ := of_decide_eq_true q
  have g := h.atoms _ k; have x := g.fine.untagged n; have fit := (h.vars _ k).1; dsimp only at *
  cases e : a.kind <;> simp only [e, Bool.false_eq_true] at q x
  obtain ⟨v, rfl⟩ : ∃ v, B = [v] := length_eq_one_iff.1 (by simpa [sizes, x.2.2.1 name] using congrArg length fit)
  have val θ η : a.val θ ([v].map η) = ind (∀ q ∈ [v].zip a.masks, 1 < q.1.size → ∀ m ∈ q.2, m.On (η q.1)) := by
    rw [atom_val_eq, opened_masked fit, e, x.2.2.2, x.2.1.1 name]; simp [Kind.V.val, Kind.V.Whole, name, fixedEntry]
  have rest : u.factors.erase (a, [v]) ⊆ t.factors := fun _ m => sub (mem_of_mem_erase m)
  have G : Goods (u.factors.erase (a, [v])) := h.sub (by simp) rest
  have both : (∀ w, w ∈ variablesOf.V (u.factors.erase (a, [v])) ∨ w = v ↔ w ∈ vars.V t) ∧
      ∀ θ η, a.val θ ([v].map η) * prodVal θ (u.factors.erase (a, [v])) η = prodVal θ t.factors η := by
    rw [erase_eq_eraseP']; rcases exists_or_eq_self_of_eraseP (· == (a, [v])) u.factors with y | ⟨f, l, l', -, y, z, y'⟩
    · rw [y]; refine ⟨fun w => (or_iff_left_of_imp ?_).trans (vs w), fun θ η => ?_⟩
      · rintro rfl; exact (vs w).2 (mem_variablesOf.2 ⟨_, k, .head _⟩)
      · rw [p, val]; exact ind_mul fun o => prodVal_eq.trans (prod_eq_zero (mem_map.2 ⟨_, k, (val θ η).trans (ind_neg o)⟩))
    have like θ := alike_factor (θ := θ) (h.atoms f (sub (by simp [z]))) g y
    refine ⟨fun w => ?_, fun θ η => ?_⟩
    · rw [← vs, y', vars.V, z]; simp only [mem_variablesOf, mem_append, mem_cons, or_and_right, exists_or, exists_eq_left, (like 0).1, not_mem_nil, false_or, or_assoc, or_comm (a := w = v)]
    · rw [← p, y', z]; simp only [prodVal_eq, map_append, map_cons, prod_append, prod_cons, like θ]; ring
  split <;> rename_i y
  · refine ⟨rest, c, fun w => (or_iff_left_of_imp ?_).symm.trans (both.1 w), fun θ η => ?_⟩
    · rintro rfl; exact y.1
    · rw [← both.2, val]; refine (ind_mul fun o => ?_).symm
      push Not at o; obtain ⟨q, i, l, m, j, off⟩ := o; obtain ⟨i, i'⟩ := of_mem_zip (a := q.1) (b := q.2) i; rw [mem_singleton] at i
      exact Marks.dead (v := v) (y.2 (mem_flatten.2 ⟨_, i', j⟩)) G (i ▸ l) (i ▸ off)
  · refine ⟨append_subset.2 ⟨rest, by simpa⟩, c, fun w => ?_, fun θ η => ?_⟩
    · rw [← both.1]; simp only [vars.V, mem_variablesOf, mem_append, mem_singleton, or_and_right, exists_or, exists_eq_left]
    · rw [← both.2, prodVal_append, mul_comm]; simp [prodVal_eq]
theorem unmasked_parts (h : t.Good) : Parts [unmasked.V t] t free := by
  obtain ⟨a, b, c, d⟩ := unmasked_same h
  refine ⟨forall_mem_singleton.2 (h.sub (b ▸ h.coef) a), fun θ η _ => ?_⟩
  simpa [sumVal_eq] using val_gated (g := 1) b (by simpa using d θ) (fun _ _ _ => rfl) fun v _ => c v
theorem confined_eq (h : Unmasked A) : confined.V t A B = t := by
  unfold confined.V; rw [filterMap_eq_nil_iff.2 fun x m => if_pos (.inl (h _ (of_mem_zip m).1)), append_nil]
theorem under_eq (h : Unmasked A) : under.V t A = t := by
  unfold under.V; rw [filter_eq_nil_iff.2 fun x m => by simp [h x m], map_nil, append_nil]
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
    sumOn_const ((reads_product.sumOn _).mono fun v a => (a.2 a.1).elim), val_eq, ← sumOn_smul, Rat.cast_mul_of_ne_zero h.coef (by simp)]
  simp [vars.V, mul_comm, mul_left_comm, mul_assoc]
/-- The axes that the term lacks. -/
def TermOf.lacks (t : TermV) (A : Axes) : Axes := A.eraseDups.filter ({ · with masks := [] } ∉ vars.V t)
theorem mem_lacks {v} : v ∈ t.lacks A ↔ v ∈ A ∧ { v with masks := [] } ∉ vars.V t := by simp [lacks]
theorem spread_confined (n : (bare A).Nodup) : spread.V t A = spread.V (confined.V t (t.lacks A) (bare (t.lacks A))) (bare A) := by
  rw [spread_is unmasked_bare]
  refine congrArg (fun n : ℕ => TermOf.mk (t.coef * n) _) (show volume ((t.lacks A).filter (·.masks = [])) = volume _ from ?_)
  refine (Perm.map _ ((perm_ext_iff_of_nodup (((nodup_dedup _).filter _).filter _) ((nodup_dedup _).filter _)).2 fun v => ?_)).prod_eq
  refine .trans ?_ mem_remove.symm
  simp only [mem_filter, mem_eraseDups, confined_vars, zip_bare, mem_map, mem_lacks, not_or, decide_eq_true_eq]
  refine ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨unmask c ▸ mem_bare a, unmask c ▸ b, ?_⟩, fun ⟨a, b, c⟩ => ?_⟩
  · rintro ⟨w, ⟨u, k, e⟩, d⟩; cases (Prod.mk.inj e).1
    exact d (inj_on_of_nodup_map n k.1 a ((Prod.mk.inj e).2.trans (unmask c).symm) ▸ c)
  · obtain ⟨w, k, rfl⟩ := mem_map.1 a
    exact ⟨⟨(unmask (by_contra fun d => c ⟨w, ⟨w, ⟨k, b⟩, rfl⟩, d⟩)).symm ▸ k, b⟩, rfl⟩
theorem spread_sized (h : t.Good) (u : Fitted A) (p : ∀ v ∈ A, 0 < v.size) (n : (bare A).Nodup) : (spread.V t A).Good ∧
    (spread.V t A).val θ [] η = sumOn (bare A) (fun ξ => ind (Alive (many (t.lacks A)) ξ) * t.val θ (bare A) ξ) η := by
  have s : t.lacks A ⊆ A := fun _ m => (mem_lacks.1 m).1
  have f := (u.sub s).fitting fun v m => p v (s m)
  obtain ⟨a, -, b⟩ := spread_val (θ := θ) (η := η) (confined_good h f) unmasked_bare n
  rw [spread_confined n, b]; exact ⟨a, congrArg (sumOn _ · η) (funext fun ξ => by rw [confined_val (free := bare A) h f (map_subset _ s), opened_false])⟩
/-! ## Values -/
theorem makes_evaluable : Makes (evaluable.V fs) fun _ => AllShown fs := Makes.require.mono fun _ h f m => by
  have := all_eq_true.1 h f m
  cases e : f.1.kind <;> simp [e] at this ⊢
theorem value_eq (h : t.Good) (k : AllShown t.factors) (at' tidy) (r : ∀ q ∈ at', q.1 ∈ vars.V t → q.2 < q.1.size) :
    value.V t at' tidy = t.val θ (at'.map (·.1)) (assign η at') := by
  have o : ((vars.V t).filter fun v => (lookup v at').isNone) = (vars.V t).removeAll (at'.map (·.1)) := filter_congr fun v _ => by
    clear r; induction at' with
    | nil => rfl
    | cons x l ih => by_cases e : v = x.1 <;> simp_all [lookup, beq_eq_false_iff_ne.2]
  unfold value.V
  rw [val_eq, ← o, overAll_sizes (η := assign η at') ((show (vars.V t).Nodup from nodup_variablesOf).filter _)]
  refine sumOn_congr' fun ξ a b => ?_
  set others := (vars.V t).filter fun v => (lookup v at').isNone
  have is v (p : v ∈ vars.V t) : (lookup v (at' ++ others.zip (others.map ξ))).get! = ξ v ∧ ξ v < v.size := by
    rw [lookup_append]
    cases e : lookup v at'
    · have : v ∈ others := by simp [others, p, e]
      rw [Option.none_or, Option.get!_eq_getD]; exact ⟨assign_zip_map (η := default) this, a v this⟩
    · simpa [b v (by simp [others, e]), assign, e] using r _ (mem_of_lookup e) p
  have on x (m : x ∈ masksOf.V t.factors) : let i := x.2.elim 0 fun v => (lookup v (at' ++ others.zip (others.map ξ))).get!
      ∃ n, i < n ∧ x.1.Fits n := by
    obtain ⟨f, c, q, d, e, y⟩ := mem_masksOf.1 m; have := is q.1 (mem_variablesOf.2 ⟨f, c, (of_mem_zip d).1⟩)
    refine ⟨_, ?_, h.goods.fits f c q d _ e⟩; rcases y with y | y <;> simp only [y, Option.elim] <;> omega
  rw [prodVal_eq, mul_assoc, map_congr_left (l := eraseDups _) (g := fun x => ind (maskValue x.1 (x.2.elim 0
    fun v => (lookup v (at' ++ others.zip (others.map ξ))).get!) = 1)), prod_ind,
    map_congr_left (f := fun f : FactorV => f.1.val θ _) (g := fun f => f.1.kind.val θ [] (f.2.map ξ) 0 *
      ind (∀ q ∈ f.2.zip f.1.masks, 1 < q.1.size ∨ f.1.name ≠ "ones" → ∀ m ∈ q.2, m.On (ξ q.1))), prod_map_mul, prod_ind]
  · congr 3
    · refine map_congr_left fun f m => ?_
      rw [map_congr_left (g := ξ) fun v p => (is v (mem_variablesOf.2 ⟨f, m, p⟩)).1]
      obtain ⟨_, e⟩ | ⟨_, _, e⟩ := k f m <;> rw [e] <;> rfl
    simp only [mem_eraseDups, forall_mem_map, eq_iff_iff]
    trans ∀ x ∈ masksOf.V t.factors, x.1.On (x.2.elim 0 fun v => (lookup v (at' ++ others.zip (others.map ξ))).get!)
    · refine forall₂_congr fun x m => ?_
      obtain ⟨n, l, f⟩ := on x m; cases tidy; · rfl
      cases e : x.1.switch; exacts [.rfl, by rw [Mask.On, f.2 _ e _ l]; rfl]
    refine ⟨fun all f c q d l m e => ?_, fun all x m => ?_⟩
    · have := is q.1 (mem_variablesOf.2 ⟨f, c, (of_mem_zip d).1⟩)
      by_cases big : 1 < q.1.size
      · exact this.1 ▸ all (m, some q.1) (mem_masksOf.2 ⟨f, c, q, d, e, .inl ⟨big, rfl⟩⟩)
      · exact (show 0 = ξ q.1 by omega) ▸ all (m, none) (mem_masksOf.2 ⟨f, c, q, d, e, .inr ⟨by omega, l.resolve_left big, rfl⟩⟩)
    · obtain ⟨f, c, q, d, e, y⟩ := mem_masksOf.1 m; have := is q.1 (mem_variablesOf.2 ⟨f, c, (of_mem_zip d).1⟩)
      have z := all f c q d (y.imp And.left (·.2.1)) _ e
      rcases y with y | y <;> simp only [y, Option.elim, this.1]; exacts [z, (show ξ q.1 = 0 by omega) ▸ z]
  · intro f m; rw [atom_val_eq, opened_masked (h.vars f m).1, mul_comm]
    obtain ⟨_, e⟩ | ⟨_, _, e⟩ := k f m <;> rw [e] <;> rfl
  · simp only [mem_eraseDups, forall_mem_map]; intro x m
    obtain ⟨n, l, f⟩ := on x m; cases tidy; · exact f.value l
    cases e : x.1.switch; exacts [f.value l, by have := f.value l; rwa [Mask.On, f.2 _ e _ l] at this]
theorem expanded_shown (k : AllShown t.factors) : expanded.V t free = [t] := by
  unfold expanded.V; rw [opened.V, findIdx?_eq_none_iff.2]; · rfl
  intro f m; obtain ⟨_, e⟩ | ⟨_, _, e⟩ := k f m <;> simp [e]
theorem makes_tagged (h : ∀ id tag, tag.number ≠ none → tag.meant = a.core → a.axes.Nodup → (∀ v ∈ a.axes, 0 < v.size) → Atom.V.Good { a with id, tag }) :
    Makes (Atom.numbered.V a) fun x => (x.Good ∧ ∃ id tag, x = { a with id, tag }) ∧ x.tag.number ≠ none := by
  refine .bind (Q := fun x => ∃ n, x = { a with tag := ⟨some n, a.core⟩ }) (.bind (Q := fun x => ∃ n, x = ⟨some n, a.core⟩)
    (.bind (fun _ => Gives.fresh.mono fun _ _ _ _ => trivial) fun n _ => .pure ⟨n, rfl⟩) fun _ ⟨n, e⟩ => .pure ⟨n, e ▸ rfl⟩) ?_
  rintro _ ⟨n, rfl⟩
  refine .bind .require fun _ k => .pure ⟨⟨h _ _ nofun rfl ?_ ?_, _, _, rfl⟩, nofun⟩ <;> simp at k <;> tauto
theorem makes_numbered (h : ∀ id tag, tag.number ≠ none → tag.meant = a.core → a.axes.Nodup → (∀ v ∈ a.axes, 0 < v.size) → Atom.V.Good { a with id, tag }) :
    Makes (Atom.numbered.V a) fun x => x.Good ∧ ∃ id tag, x = { a with id, tag } := (makes_tagged h).mono fun _ => And.left
theorem makes_public (u : Fitted A) {kind name bulk link} (g : ∀ x ∈ ts, x.Good) (k : (∃ e, kind = .known e) ∨ kind = .pending)
    (r : ∀ θ θ', sumVal θ (bare A) ts = sumVal θ' (bare A) ts) (p : ∀ e, kind = .known e → ts ≠ [] → (∀ v ∈ A, 1 < v.size ∨ v.masks = []) ∧ ((∀ v ∈ A, 0 < v.size) →
      ∀ θ η, InRange η → Alive A η → e ((bare A).map η) = sumVal θ (bare A) ts η)) : Makes (Atom.numbered.V (Atom.laid.V
      ⟨0, name, A, kind, [], ts, bulk, link, [], 0, [], [], (0, 0, 0), ⟨none, 0⟩, 0, false, false, false, 92⟩))
      fun x => x.Good ∧ x.axes = bare A ∧ x.kind = kind ∧ x.reads = [] ∧ x.parts = ts ∧ Atom.sized.V x = A ∧ x.name = name ∧ x.point = [] ∧ x.tag.number ≠ none := by
  simp only [Atom.laid.V]
  refine (makes_tagged fun id tag n m d s => Atom.V.good_iff.2 ⟨⟨d, fun v a => ⟨s v a, unmasked_bare v a⟩, by simpa [Atom.sized.V] using u, rfl, le_rfl,
    fun e θ η i => ?_, fun θ θ' _ => funext fun _ => ?_, ?_, fun _ => m.trans (funext₂ fun _ _ => ?_), (absurd · n)⟩, g, fun _ m => (not_mem_nil m).elim⟩).mono
    fun _ ⟨⟨a, _, _, e⟩, t⟩ => ⟨a, e ▸ rfl, e ▸ rfl, e ▸ rfl, e ▸ rfl, e ▸ masked_bare, e ▸ rfl, e ▸ rfl, t⟩ <;> obtain ⟨x, rfl⟩ | rfl := k <;>
      simp only [Atom.V.core, atom_val_eq, Kind.V.val, Atom.sized.V, masked_bare, Kind.V.Whole, opened_false, sumVal_at, r _ 0]
  swap; · exact (absurd rfl ·)
  obtain ⟨p, q⟩ := p x rfl e; rw [opened_iff p, alive_many p]
  by_cases l : Alive A η; exacts [by rw [q (fun v a => (s _ (mem_bare a) :)) 0 η i l], by simp [l]]
theorem makes_sized (u : Fitted A) {e name} : Makes (knownOn.V A e name) fun x => x.Good ∧ x.axes = bare A ∧ x.kind = .known e ∧ x.reads = [] ∧
    x.parts = [] ∧ Atom.sized.V x = A ∧ x.name = name ∧ x.point = [] ∧ x.tag.number ≠ none :=
  makes_public u (ts := []) nofun (.inl ⟨e, rfl⟩) (fun _ _ => rfl) fun _ _ n => (n rfl).elim
theorem makes_known (u : Unmasked A) {e name} : Makes (knownOn.V A e name) fun x => x.Good ∧ x.axes = A ∧ x.kind = .known e ∧ x.reads = [] ∧
    Atom.sized.V x = A ∧ x.point = [] ∧ ∀ θ, x.val θ = e :=
  (makes_sized u.fitted).mono fun _ ⟨a, b, c, d, _, f, _, p, _⟩ => ⟨a, b.trans u.bare, c, d, f, p, fun θ => funext fun _ => by rw [bare_val (f ▸ u), c]; rfl⟩
theorem val_public (h : t.Good) (p : isPublic.V t) : t.val θ free = t.val θ' free := h.val_reads fun f m i k => by
  have := filter_eq_nil_iff.1 (isEmpty_iff.1 p) f m
  simp [Atom.secret.V] at this; simp [this] at k
theorem value_under (h : t.Good) (k : AllShown t.factors) (u : Fitted A) (p : ∀ v ∈ A, 0 < v.size) (r : InRange η) {tidy} :
    value.V (under.V t A) ((bare A).zip ((bare A).map η)) tidy = ind (Alive A η) * t.val θ (bare A) η := by
  rw [value_eq (θ := θ) (η := η) (under_good h u p) (under_shown k), map_fst_zip (by simp), ← under_val fun _ => id]
  · exact reads_val _ _ fun v m => assign_zip_map m.2
  · rw [← map_prod_left_eq_zip]; exact forall_mem_map.2 fun v _ m => r v ((under_good h u p).pos v m).1
theorem array_eq (h : ∀ x ∈ ts, x.Good ∧ AllShown x.factors) (u : Fitted A) (p : ∀ v ∈ A, 0 < v.size) (r : InRange η) :
    (Tensor.array.V ⟨B, ts⟩ A).entry ((bare A).map η) = ind (Alive A η) * sumVal θ (bare A) ts η := by
  simp only [Tensor.array.V]
  rw [flatMap_congr fun x m => expanded_shown (h x m).2, sumVal_eq, flatMap_singleton', ← sum_map_mul_left]
  exact congrArg _ (map_congr_left fun x m => value_under (h x m).1 (h x m).2 u p r)
theorem makes_publicSum (h : ∀ x ∈ ts, x.Good ∧ isPublic.V x) (u : Fitted A) {least} : Makes (publicSum.V ts A least) fun x =>
    x.Good ∧ x.axes = bare A ∧ (∀ θ η, InRange η → x.val θ ((bare A).map η) = ind (Alive A η) * sumVal θ (bare A) ts η) ∧
    x.reads = [] ∧ Atom.sized.V x = A ∧ x.name = "public" ∧ ∀ v ∈ A, 1 < v.size ∨ v.masks = [] := by
  have r θ θ' : sumVal θ (bare A) ts = sumVal θ' (bare A) ts := funext fun η => by
    rw [sumVal_eq, sumVal_eq, map_congr_left fun x m => congrFun (val_public (h x m).1 (h x m).2) η]
  unfold publicSum.V; refine .bind .require fun _ big => ?_
  replace big : ∀ v ∈ A, 1 < v.size ∨ v.masks = [] := by simpa using big
  dsimp only; split
  · refine (makes_public u (fun x m => (h x m).1) (.inr rfl) r nofun).mono fun x ⟨a, b, c, z, d, y, n, _⟩ => ⟨a, b, fun θ η i => ?_, z, y, n, big⟩
    rw [← alive_many big, ← b, ← d, ← y]; exact named_val a (.inr (.inl c)) i
  refine .bind makes_evaluable fun _ k => ?_
  have e (s : ∀ v ∈ A, 0 < v.size) θ η (i : InRange η) : KL.clip (tops (sizes A)) (Tensor.array.V ⟨[], ts⟩ A).entry ((bare A).map η) = _ :=
    (clip_inside (by rw [← sizes_bare]; exact forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (forall₂_same.2 (forall_mem_map.2 fun v m => i _ (s v m)))))).trans
      (array_eq (θ := θ) (fun x m => ⟨(h x m).1, fun f p => k f (mem_flatMap.2 ⟨x, m, p⟩)⟩) u s i)
  refine (makes_public u (fun x m => (h x m).1) (.inl ⟨_, rfl⟩) r (by
    rintro _ ⟨⟩ -; exact ⟨big, fun s θ η i l => (e s θ η i).trans (by rw [ind_pos l, one_mul])⟩)).mono
    fun x ⟨a, b, c, z, _, y, n, _⟩ => ⟨a, b, fun θ η i => ?_, z, y, n, big⟩
  rw [atom_val_eq, c, show masked x.axes x.masks = A from y, opened_iff big]
  exact (congrArg _ (e (fun v m => ((a.fine.axes _ (b ▸ mem_bare m)).1 :)) θ η i)).trans (by rw [← mul_assoc, ind_mul_self])
end Readable
