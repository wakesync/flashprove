-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The values of sums, products and sums over axes of tensors, and of forms. -/
import Dyadic.TensorInner
noncomputable section
namespace Readable.Direct.Dy
open Finset TermOf
local notation "𝔽" => Dy.F
variable [Setting] {θ θ' : Tabs 𝔽} {η ξ : Place} {a b : Tensor.V} {t u : Grid.V} {A B : Axes} {n first low high : ℕ} {x : Atom.V}

/-- Summed variables are copies. -/
structure Tensor.V.Good (a : Tensor.V) : Prop where
  (axes : Proper a.axes) (terms : ∀ s ∈ a.terms, s.Good)
  free : ∀ s ∈ a.terms, ∀ f ∈ s.factors, ∀ v ∈ f.2, v.copy = 0 → v ∈ a.axes
/-- A table as the function declares it. -/
structure Grid.V.Good (t : Grid.V) : Prop where
  (axes : Proper (Grid.axes.V t)) (masks : ∀ m ∈ t.masks, m = []) (lanes : volume t.lanes = 32)
  sizes : t.table.J1 = volume t.j1 ∧ t.table.A = volume t.along ∧ t.table.J2 * t.table.slots = volume (t.j2 ++ t.slots)
  plain : t.table.paged = none ∧ t.table.zeros = 0
  align : 0 < t.table.align
def Grid.V.at (t : Grid.V) (θ : Tabs 𝔽) (η : Place) (k : ℕ) : 𝔽 := t.bit θ ((Grid.axes.V t).map η) k
/-- The number on n planes from first on. -/
def Grid.V.run (t : Grid.V) (first n : ℕ) : Tensor.V := Grid.number.V t (List.range' first n)
/-- a is in order and has these values. -/
def Has (a : Tensor.V) (θ : Tabs 𝔽) (f : Place → 𝔽) : Prop := a.Good ∧ ∀ η, InRange η → a.val θ η = f η
variable {f g : Place → 𝔽}

theorem flat_map (rest) : flat.V A (A.map η ++ rest) = index A η := by
  have (k : ℕ) : ((A.map η ++ rest).zip (sizes A)).foldl (fun high d => d.2 * high + d.1) k = volume A * k + index A η := by
    induction A generalizing k with
    | nil => simp [sizes]
    | cons a A ih => simp only [sizes, List.map_cons, List.cons_append, List.zip_cons_cons, List.foldl_cons, volume_cons, index] at ih ⊢; rw [ih]; ring
  exact (this 0).trans (zero_add _)
theorem flat_map' : flat.V A (A.map η) = index A η := by simpa using flat_map (A := A) []
theorem Grid.V.Good.at_eq (h : t.Good) (k) : t.at θ η k = θ t.table.id [η t.card, index t.j1 η, index t.along η,
    Table.rows.V t.table * (index (t.j2 ++ t.slots) η / t.table.slots) + t.table.width * (index (t.j2 ++ t.slots) η % t.table.slots) + k,
    index t.lanes η] := by
  have n : ¬t.Abreast := fun x => x.2.ne h.sizes.1
  have e := flat_map (A := t.j2 ++ t.slots) (η := η) (t.lanes.map η)
  simp only [List.map_append, List.append_assoc] at e
  simp [Grid.V.at, Grid.V.bit, n, Grid.axes.V, Grid.place.V, flat_map, flat_map', add_comm 1, add_right_comm _ 1, ← List.drop_drop, e]

/-! ## Tensors as sums of terms -/
theorem Tensor.V.Good.within (h : a.Good) : ∀ s ∈ a.terms, s.Within a.axes := fun s m =>
  ⟨h.terms s m, fun v k => let ⟨f, x, y⟩ := mem_vars.1 k; h.free s m f x v y⟩
theorem Tensor.V.Good.val_eq (h : a.Good) : a.val θ η = (a.terms.map (·.closed θ η)).sum := by
  rw [Tensor.V.val, sumVal_eq, List.map_congr_left fun s m => val_closed h.axes.2.1 (h.within s m).2]
theorem Has.intro {ts} (p : Proper A) (w : ∀ s ∈ ts, s.Within B) (s : B ⊆ A) (e : ∀ η, InRange η → (ts.map (·.closed θ η)).sum = f η) :
    Has ⟨A, ts⟩ θ f :=
  have G : Tensor.V.Good ⟨A, ts⟩ := ⟨p, fun s m => (w s m).1, fun y m f k v l z => s ((w y m).2 v (mem_vars.2 ⟨f, k, l⟩) z)⟩
  ⟨G, fun η r => G.val_eq.trans (e η r)⟩
theorem Has.sum (h : Has a θ f) (r : InRange η) : (a.terms.map (·.closed θ η)).sum = f η := h.1.val_eq.symm.trans (h.2 η r)
theorem Has.congr (h : Has a θ f) (e : ∀ η, InRange η → f η = g η) : Has a θ g := ⟨h.1, fun η r => (h.2 η r).trans (e η r)⟩
theorem val_congr (e : ∀ v ∈ a.axes, η v = ξ v) : a.val θ η = a.val θ ξ := by
  simp only [Tensor.V.val, sumVal_eq]; exact congrArg _ (List.map_congr_left fun s _ => reads_val _ _ fun v m => e v m.2)
theorem Tensor.V.Good.val_congr (_ : a.Good) (e : ∀ v ∈ a.axes, η v = ξ v) : a.val θ η = a.val θ ξ := Dy.val_congr e
theorem mem_reads {i} : i ∈ Tensor.reads.V a ↔ ∃ s ∈ a.terms, ∃ f ∈ s.factors, i ∈ f.1.reads := by simp [Tensor.reads.V]
theorem Tensor.V.Good.sumVal_reads (h : a.Good) (e : ∀ i ∈ Tensor.reads.V a, θ i = θ' i) : sumVal θ A a.terms η = sumVal θ' A a.terms η := by
  simp only [sumVal_eq]
  exact congrArg _ (List.map_congr_left fun s m => congrFun ((h.terms s m).val_reads fun f k i l => e i (mem_reads.2 ⟨s, m, f, k, l⟩)) η)
theorem Tensor.V.Good.val_reads (h : a.Good) (e : ∀ i ∈ Tensor.reads.V a, θ i = θ' i) : a.val θ η = a.val θ' η := h.sumVal_reads e
theorem sumVal_assign {ts} : sumVal θ A ts (assign ξ (A.zip (A.map η))) = sumVal θ A ts η := by
  simp only [sumVal_eq]; exact congrArg _ (List.map_congr_left fun s _ => reads_val _ _ fun v m => assign_zip_map m.2)
theorem val_single : Tensor.V.val θ ⟨A, [⟨1, [(x, A)]⟩]⟩ η = x.val θ (A.map η) := by
  have : (vars.V (⟨1, [(x, A)]⟩ : TermV)).removeAll A = [] := by simp [List.removeAll, mem_vars]
  simp [Tensor.V.val, sumVal_eq, val_eq, this, sumOn, prodVal_eq]
theorem val_atom : (x : Tensor.V).val θ η = x.val θ (x.axes.map η) := val_single
theorem good_atom : (x : Tensor.V).Good ↔ x.Good ∧ ∀ v ∈ x.axes, v.copy = 0 := by
  refine ⟨fun h => ⟨(h.terms _ List.mem_cons_self).atoms _ List.mem_cons_self, fun v m => (h.axes.2.1 v m).1⟩, fun ⟨h, c⟩ => ?_⟩
  have F := (Atom.V.good_iff.1 h).1
  exact ⟨⟨F.nodup, fun v m => ⟨c v m, (F.axes v m).2⟩, fun v m => (F.axes v m).1⟩,
    List.forall_mem_singleton.2 ⟨⟨by simp, by simpa using fun v m => (F.axes v m).2⟩, by simpa⟩, by simp +contextual⟩
theorem Has.atom (p : Proper A) (e : x.axes = A) (F : (∀ v ∈ x.axes, 0 < v.size ∧ v.masks = []) → x.Fine) (G : ∀ s ∈ x.parts, s.Good)
    (v : ∀ η, InRange η → x.kind.val θ A (A.map η) (sumVal θ A x.parts η) = f η) : Has ⟨A, [⟨1, [(x, A)]⟩]⟩ θ f := by
  subst e
  exact ⟨good_atom.2 ⟨Atom.V.good_iff.2 ⟨F fun v k => ⟨p.2.2 v k, (p.2.1 v k).2⟩, G⟩, fun v k => (p.2.1 v k).1⟩,
    fun η r => by rw [val_single, atom_val_eq, sumVal_assign, v η r]⟩
theorem Tensor.V.Good.on (_ : a.Good) (b : ∀ v ∈ A, v.masks = []) : Tensor.on.V a A = a := by
  have : Unmasked (among A a.axes) := fun v m => b v (List.mem_filter.1 m).1
  simp [Tensor.on.V, confined_eq this]
theorem Tensor.V.Good.sized (h : a.Good) (all) : Tensor.sized.V a all = a.axes := by
  have G : Goods (a.terms.flatMap (·.factors)) := ⟨⟨by simp, List.forall_mem_flatMap.2 fun s m => (h.terms s m).vars⟩,
    List.forall_mem_flatMap.2 fun s m => (h.terms s m).atoms⟩
  refine (List.map_congr_left fun v m => ?_).trans (List.map_id _)
  have := (h.axes.2.1 v m).2
  simp only [sizedBy_eq G this, this]; cases v; simp_all

/-! ## Forms and numbers -/
omit [Setting] in
theorem coef_form (coef : ℕ → ℚ) (c) (w p) :
    Form.coef ⟨((List.range w).map fun p => (p, coef p)).filter (·.2 ≠ 0), c⟩ p = if p < w then coef p else 0 := by
  unfold Form.coef; induction w with
  | zero => rfl
  | succ w ih =>
    simp only [List.range_succ, List.map_append, List.filter_append, List.lookup_append] at ih ⊢
    rcases lt_trichotomy p w with l | rfl | l
    · by_cases z : coef w = 0 <;> simp_all [List.lookup_cons, beq_false_of_ne l.ne, l.le]
    · rw [List.lookup_eq_none_iff.2 (by simp; omega)]; by_cases z : coef p = 0 <;> simp [z]
    · by_cases z : coef w = 0 <;> simp_all [List.lookup_cons, beq_false_of_ne l.ne', l.le.not_gt, l.not_ge]
theorem has_form (p : Proper (Grid.axes.V t)) (m : ∀ m ∈ t.masks, m = []) {coef : ℕ → ℚ} {c : ℚ} (d : Dyad c ∧ ∀ p, Dyad (coef p)) :
    Has (Grid.form.V t coef c) θ fun η => c + ∑ p ∈ range t.table.width, coef p * t.at θ η p := by
  refine Has.atom p rfl (fun k => ⟨p.1, k, m, rfl, rfl, rfl, rfl, fun h => absurd rfl h, fun θ θ' e => ?_,
    ⟨rfl, rfl, d.1, fun q => ?_⟩, fun h => absurd rfl h, fun _ => trivial⟩) nofun fun η _ => ?_
  · funext is; simp only [atom_val_eq, Kind.V.val, Grid.V.bit, e _ List.mem_cons_self]
  · rw [coef_form]; split; exacts [d.2 q, by simp]
  · exact congrArg (_ + ·) (sum_congr rfl fun q k => by rw [coef_form, if_pos (mem_range.1 k)]; rfl)
theorem form?_some {φ} (h : Tensor.form?.V a = some (t, φ)) : ∃ x : Atom.V, x.kind = .form t φ ∧ a = ⟨Grid.axes.V t, [⟨1, [(x, Grid.axes.V t)]⟩]⟩ := by
  obtain ⟨A, _ | ⟨⟨c, _ | ⟨⟨⟨_, _, _, k⟩, vs⟩, _ | _⟩⟩, _ | _⟩⟩ := a <;> (try cases k) <;> simp [Tensor.form?.V] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := h; exact ⟨_, rfl, rfl⟩
theorem form?_single {φ} (k : x.kind = .form t φ) : Tensor.form?.V ⟨Grid.axes.V t, [⟨1, [(x, Grid.axes.V t)]⟩]⟩ = some (t, φ) := by
  cases x; cases k; simp [Tensor.form?.V]
theorem form?_form {coef c} : Tensor.form?.V (Grid.form.V t coef c) =
    some (t, ⟨((List.range t.table.width).map fun p => (p, coef p)).filter (·.2 ≠ 0), c⟩) := form?_single rfl
theorem number?_some {c} (h : Tensor.number?.V a = some c) : a = ⟨[], [⟨c, []⟩]⟩ ∨ a = ⟨[], []⟩ ∧ c = 0 := by
  obtain ⟨_ | _, _ | ⟨⟨c, _ | _⟩, _ | _⟩⟩ := a <;> simp [Tensor.number?.V] at h <;> simp [h]
theorem number?_form {φ} (h : Tensor.form?.V a = some φ) : Tensor.number?.V a = none := by
  obtain ⟨x, -, rfl⟩ := form?_some (t := φ.1) (φ := φ.2) h; rfl
theorem Has.of_form {φ} (h : Has a θ f) (k : Tensor.form?.V a = some (t, φ)) : (a.axes = Grid.axes.V t ∧ ∀ m ∈ t.masks, m = []) ∧
    (Dyad φ.const ∧ ∀ p, Dyad (φ.coef p)) ∧
    ∀ η, InRange η → f η = φ.const + ∑ p ∈ range t.table.width, φ.coef p * t.at θ η p := by
  obtain ⟨x, e, rfl⟩ := form?_some k
  have G := (Atom.V.good_iff.1 ((h.1.terms _ List.mem_cons_self).atoms _ List.mem_cons_self)).1; have F := G.kind
  simp only [e] at F
  exact ⟨⟨rfl, F.2.1 ▸ G.masks⟩, F.2.2, fun η r => by rw [← h.2 η r, val_single, atom_val_eq, e]; rfl⟩
theorem closed_number {c : ℚ} : closed ⟨c, []⟩ θ η = c := by simp [closed, copies, vars.V, variablesOf.V, sumOn, body, prodVal_eq]
theorem Has.of_number {c} (h : Has a θ f) (k : Tensor.number?.V a = some c) : a.axes = [] ∧ Dyad c ∧ ∀ η, InRange η → f η = c := by
  obtain rfl | ⟨rfl, rfl⟩ := number?_some k
  · exact ⟨rfl, (h.1.terms _ List.mem_cons_self).coef, fun η r => by simpa [closed_number] using (h.sum r).symm⟩
  · exact ⟨rfl, by simp, fun η r => by simpa using (h.sum r).symm⟩
theorem at_of_cut (e : Grid.axes.V t = Grid.axes.V u) (c : Grid.cut.V t = Grid.cut.V u) : t.table.width = u.table.width ∧ t.at θ = u.at θ := by
  simp only [Grid.cut.V, List.cons_append, List.nil_append, List.map, List.cons.injEq] at c
  have k := e
  simp only [Grid.axes.V, Grid.place.V, List.cons_append, List.append_assoc, List.cons.injEq] at k
  obtain ⟨k1, k⟩ := List.append_inj k.2 (by tauto); obtain ⟨k2, k⟩ := List.append_inj k (by tauto)
  obtain ⟨k3, k⟩ := List.append_inj k (by tauto); obtain ⟨k4, k⟩ := List.append_inj k (by tauto)
  have : t.Abreast = u.Abreast := by simp only [Grid.V.Abreast, *]
  refine ⟨by tauto, ?_⟩; funext η p; rw [Grid.V.at, Grid.V.at, Grid.V.bit, Grid.V.bit, this]; simp only [*]
/-- The cases of a sum. -/
theorem add_cases (a b : Tensor.V) :
    (∃ c d, Tensor.number?.V a = some c ∧ Tensor.number?.V b = some d ∧ a + b = Tensor.number.V (c + d)) ∨
    (∃ t φ c, (Tensor.form?.V a = some (t, φ) ∧ Tensor.number?.V b = some c ∨ Tensor.form?.V b = some (t, φ) ∧ Tensor.number?.V a = some c) ∧
      a + b = Grid.form.V t φ.coef (φ.const + c)) ∨
    (∃ c, Tensor.number?.V a = some c ∧ a + b = ⟨b.axes, b.terms ++ a.terms⟩) ∨
    (∃ t φ u ψ, Tensor.form?.V a = some (t, φ) ∧ Tensor.form?.V b = some (u, ψ) ∧ a.axes = b.axes ∧ Grid.cut.V t = Grid.cut.V u ∧
      a + b = Grid.form.V t (fun p => φ.coef p + ψ.coef p) (φ.const + ψ.const)) ∨
    a + b = ⟨(a.axes ++ b.axes).eraseDups, a.terms ++ b.terms⟩ := by
  rw [show a + b = Tensor.add.V a b from rfl, Tensor.add.V]
  rcases Tensor.form?.V a with _ | ⟨t, φ⟩ <;> rcases Tensor.form?.V b with _ | ⟨u, ψ⟩ <;> rcases Tensor.number?.V a with _ | c <;>
    rcases Tensor.number?.V b with _ | d
  all_goals first
    | exact .inl ⟨_, _, rfl, rfl, rfl⟩ | exact .inr (.inl ⟨_, _, _, .inl ⟨rfl, rfl⟩, rfl⟩) | exact .inr (.inl ⟨_, _, _, .inr ⟨rfl, rfl⟩, rfl⟩)
    | exact .inr (.inr (.inl ⟨_, rfl, rfl⟩)) | exact .inr (.inr (.inr (.inr rfl))) | skip
  by_cases e : a.axes = b.axes ∧ Grid.cut.V t = Grid.cut.V u ∧ t.masks = u.masks
  · exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, e.1, e.2.1, by simp [e]⟩)))
  · refine .inr (.inr (.inr (.inr ?_)))
    have : (a.axes == b.axes && some (Grid.cut.V t, t.masks) == some (Grid.cut.V u, u.masks)) = false := by simpa using e
    simp only [Option.map, this]
/-- A factor of a product, as one term. -/
def united (a b x : Tensor.V) : Tensor.V := if x.terms.length > 1 ∧ Tensor.reads.V a ≠ [] ∧ Tensor.reads.V b ≠ [] then
  ↑(Tensor.named.V x "sum" (Tensor.sized.V x false) false) else x
theorem mul_cases (a b : Tensor.V) :
    (∃ t φ c, (Tensor.form?.V a = some (t, φ) ∧ Tensor.number?.V b = some c ∨ Tensor.form?.V b = some (t, φ) ∧ Tensor.number?.V a = some c) ∧
      a * b = Grid.form.V t (c * φ.coef ·) (c * φ.const)) ∨
    a * b = ⟨(a.axes ++ b.axes).eraseDups, (united a b a).terms.flatMap fun s =>
      (united a b b).terms.map (times.V s · (b.axes.zip b.axes) (unused.V s))⟩ := by
  rw [show a * b = Tensor.mul.V a b from rfl, Tensor.mul.V]
  rcases Tensor.form?.V a with _ | ⟨t, φ⟩ <;> rcases Tensor.form?.V b with _ | ⟨u, ψ⟩ <;> rcases Tensor.number?.V a with _ | c <;>
    rcases Tensor.number?.V b with _ | d
  all_goals first | exact .inl ⟨_, _, _, .inl ⟨rfl, rfl⟩, rfl⟩ | exact .inl ⟨_, _, _, .inr ⟨rfl, rfl⟩, rfl⟩ | exact .inr rfl
theorem axes_of_form {φ} (h : Tensor.form?.V a = some (t, φ)) : a.axes = Grid.axes.V t := by obtain ⟨_, -, rfl⟩ := form?_some h; rfl
theorem axes_of_number {c} (h : Tensor.number?.V a = some c) : a.axes = [] := by obtain rfl | ⟨rfl, -⟩ := number?_some h <;> rfl
theorem axes_form {coef c} : (Grid.form.V t coef c).axes = Grid.axes.V t := rfl
theorem mem_add {v} : v ∈ (a + b).axes ↔ v ∈ a.axes ∨ v ∈ b.axes := by
  obtain ⟨c, d, x, y, e⟩ | ⟨t, φ, c, ⟨x, y⟩ | ⟨x, y⟩, e⟩ | ⟨c, y, e⟩ | ⟨t, φ, u, ψ, x, -, y, -, e⟩ | e := add_cases a b <;> rw [e]
  · simp [axes_of_number x, axes_of_number y, Tensor.number.V]
  · simp [axes_of_form x, axes_of_number y, axes_form]
  · simp [axes_of_form x, axes_of_number y, axes_form]
  · simp [axes_of_number y]
  · simp [← y, axes_of_form x, axes_form]
  · simp
theorem mem_mul {v} : v ∈ (a * b).axes ↔ v ∈ a.axes ∨ v ∈ b.axes := by
  obtain ⟨t, φ, c, ⟨x, y⟩ | ⟨x, y⟩, e⟩ | e := mul_cases a b <;> rw [e]
  · simp [axes_of_form x, axes_of_number y, axes_form]
  · simp [axes_of_form x, axes_of_number y, axes_form]
  · simp
theorem mem_neg {v} : v ∈ (-a).axes ↔ v ∈ a.axes := mem_mul.trans (or_iff_left List.not_mem_nil)
theorem mem_sub {v} : v ∈ (a - b).axes ↔ v ∈ a.axes ∨ v ∈ b.axes := mem_add.trans (or_congr_right mem_neg)
theorem mem_summed (p : Bare A) {v} : v ∈ (Tensor.summed.V a A).axes ↔ v ∈ a.axes ∧ v ∉ A := by simp [Tensor.summed.V, p.unmasked.bare]
theorem mem_rename (p : Bare A) (q : Bare B) {v} : v ∈ (Tensor.rename.V a A B).axes ↔ ∃ w ∈ a.axes, newName A B w = v := by
  simp [Tensor.rename.V, p.unmasked.bare, q.unmasked.bare, newName]
theorem mem_axes_add (_ : a.Good) (_ : b.Good) {v} : v ∈ (a + b).axes ↔ v ∈ a.axes ∨ v ∈ b.axes := mem_add
theorem mem_axes_mul (_ : a.Good) (_ : b.Good) {v} : v ∈ (a * b).axes ↔ v ∈ a.axes ∨ v ∈ b.axes := mem_mul

/-- The terms on other axes, which have all of a's with several indices. -/
theorem Has.sumVal (h : Has a θ f) (p : Bare A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A) (r : InRange η) : sumVal θ A a.terms η = f η := by
  rw [sumVal_eq, ← h.sum r]
  refine congrArg _ (List.map_congr_left fun y m => val_eq_sumOn r (nodup_copies.filter _) fun v k => mem_copies.trans (and_congr_right fun l => ?_))
  exact ⟨mt fun z => (p v z).1, mt fun z => s v ((h.1.within y m).2 v l z) k⟩
theorem has_named (h : Has a θ f) (p : Proper A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A) {name stored id} {tag : TagV}
    (k : tag.number ≠ none → tag.meant = (Tensor.named.V a name A stored).core) (l : tag.number = none → stored = false ∧ id = 0) :
    Has ({ Tensor.named.V a name A stored with id, tag } : Atom.V) θ f := by
  simp only [Tensor.named.V, Atom.laid.V, p.2.1.unmasked.bare] at k ⊢
  refine Has.atom p rfl (fun u => ⟨p.1, u, List.forall_mem_map.2 fun v m => (u v m).2, rfl, rfl, rfl, rfl,
    fun _ θ η _ => atom_val_eq.trans sumVal_assign, fun θ θ' e => ?_, trivial, fun z => (k z).trans ?_, fun z => ?_⟩) h.1.terms
    fun η r => h.sumVal p.2.1 s r
  · funext is; simp only [atom_val_eq, Kind.V.val]; exact h.1.sumVal_reads e
  · funext c is; simp only [Atom.V.core, atom_val_eq]
  · obtain ⟨rfl, rfl⟩ := l z; rfl
namespace Has
theorem self (h : a.Good) : Has a θ (a.val θ) := ⟨h, fun _ _ => rfl⟩
theorem number {c : ℚ} (h : Dyad c) : Has (Tensor.number.V c) θ fun _ => c := by
  refine intro (B := []) ⟨.nil, nofun, nofun⟩ ?_ (List.Subset.refl _) fun η _ => ?_
  · split; · simp
    exact List.forall_mem_singleton.2 ⟨⟨⟨h, nofun⟩, nofun⟩, by simp [mem_vars]⟩
  · split <;> simp [closed_number, *]
theorem form (h : t.Good) {coef : ℕ → ℚ} {c : ℚ} (d : Dyad c ∧ ∀ p, Dyad (coef p)) :
    Has (Grid.form.V t coef c) θ fun η => c + ∑ p ∈ range t.table.width, coef p * t.at θ η p := has_form h.axes h.masks d
theorem named (h : Has a θ f) (p : Proper A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A) {name} : Has (Tensor.named.V a name A false) θ f :=
  has_named h p s (fun z => absurd rfl z) fun _ => ⟨rfl, rfl⟩
theorem append (h : Has a θ f) (h' : Has b θ g) (p : Proper A) (s : a.axes ++ b.axes ⊆ A) : Has ⟨A, a.terms ++ b.terms⟩ θ fun η => f η + g η :=
  intro p (List.forall_mem_append.2 ⟨fun y m => (h.1.within y m).imp_right fun k v l z => List.mem_append_left _ (k v l z),
    fun y m => (h'.1.within y m).imp_right fun k v l z => List.mem_append_right _ (k v l z)⟩) s fun η r => by simp [h.sum r, h'.sum r]
theorem shifted {φ c} (h : Has a θ f) (h' : Has b θ g) (x : Tensor.form?.V a = some (t, φ)) (y : Tensor.number?.V b = some c) :
    (Has (Grid.form.V t φ.coef (φ.const + c)) θ fun η => f η + g η) ∧ Has (Grid.form.V t (c * φ.coef ·) (c * φ.const)) θ fun η => f η * g η := by
  obtain ⟨⟨e, m⟩, d, k⟩ := h.of_form x; obtain ⟨-, d', k'⟩ := h'.of_number y
  exact ⟨(has_form (e ▸ h.1.axes) m ⟨den_add_ne d.1 d', d.2⟩).congr fun η r => by rw [k η r, k' η r, Halved.cast_add_of_ne_zero d.1 d']; ring,
    (has_form (e ▸ h.1.axes) m ⟨den_mul_ne d' d.1, fun p => den_mul_ne d' (d.2 p)⟩).congr fun η r => by
      simp only [k η r, k' η r, Halved.cast_mul_of_ne_zero d' d.1, Halved.cast_mul_of_ne_zero d' (d.2 _), mul_assoc, ← mul_sum]; ring⟩
theorem add (h : Has a θ f) (h' : Has b θ g) : Has (a + b) θ fun η => f η + g η := by
  obtain ⟨c, d, x, y, e⟩ | ⟨t, φ, c, ⟨x, y⟩ | ⟨x, y⟩, e⟩ | ⟨c, y, e⟩ | ⟨t, φ, u, ψ, x, y, z, w, e⟩ | e := add_cases a b <;> rw [e]
  · obtain ⟨-, d, k⟩ := h.of_number x; obtain ⟨-, d', k'⟩ := h'.of_number y
    exact (number (den_add_ne d d')).congr fun η r => by rw [k η r, k' η r, Halved.cast_add_of_ne_zero d d']
  · exact (h.shifted h' x y).1
  · exact (h'.shifted h x y).1.congr fun _ _ => add_comm ..
  · exact (h'.append h h'.1.axes (by simp [axes_of_number y])).congr fun _ _ => add_comm ..
  · obtain ⟨⟨e, m⟩, d, k⟩ := h.of_form x; obtain ⟨⟨e', -⟩, d', k'⟩ := h'.of_form y
    obtain ⟨l, l'⟩ := at_of_cut (θ := θ) (e.symm.trans (z.trans e')) w
    exact (has_form (e ▸ h.1.axes) m ⟨den_add_ne d.1 d'.1, fun p => den_add_ne (d.2 p) (d'.2 p)⟩).congr fun η r => by
      simp only [k η r, k' η r, Halved.cast_add_of_ne_zero d.1 d'.1, Halved.cast_add_of_ne_zero (d.2 _) (d'.2 _), add_mul, sum_add_distrib, l, l']; ring
  · exact h.append h' (h.1.axes.union h'.1.axes) fun _ => List.mem_eraseDups.2
theorem united (h : Has a θ f) (y z) : Has (united y z a) θ f ∧ (united y z a).axes = a.axes := by
  unfold Dy.united; split; swap; · exact ⟨h, rfl⟩
  rw [h.1.sized]; exact ⟨h.named h.1.axes fun _ m _ => m, h.1.axes.2.1.unmasked.bare⟩
theorem mul (h : Has a θ f) (h' : Has b θ g) : Has (a * b) θ fun η => f η * g η := by
  obtain ⟨t, φ, c, ⟨x, y⟩ | ⟨x, y⟩, e⟩ | e := mul_cases a b <;> rw [e]
  · exact (h.shifted h' x y).2
  · exact (h'.shifted h x y).2.congr fun _ _ => mul_comm ..
  obtain ⟨k, e⟩ := h.united a b; obtain ⟨k', e'⟩ := h'.united a b
  have w {η} s m s' m' := within_times (θ := θ) (η := η) (e ▸ k.1.within s m) (e' ▸ k'.1.within s' m') h'.1.axes.2.1
  refine intro (h.1.axes.union h'.1.axes) (List.forall_mem_flatMap.2 fun s m => List.forall_mem_map.2 fun s' m' => (w (η := 0) s m s' m').1)
    (fun _ => List.mem_eraseDups.2) fun η r => ?_
  rw [← k.sum r, ← k'.sum r, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← List.sum_map_mul_right]
  refine congrArg _ (List.map_congr_left fun s m => ?_)
  rw [Function.comp, List.map_map, ← List.sum_map_mul_left]; exact congrArg _ (List.map_congr_left fun s' m' => (w s m s' m').2)
theorem scaled {c : ℚ} (h : Has a θ f) (d : Dyad c) : Has (Tensor.scaled.V c a) θ fun η => c * f η := by
  refine intro h.1.axes ?_ (List.Subset.refl _) fun η r => ?_
  · split; · simp
    exact List.forall_mem_map.2 fun s m => ⟨(h.1.terms s m).sub (den_mul_ne d (h.1.terms s m).coef) (List.Subset.refl _), (h.1.within s m).2⟩
  · split; · simp [*]
    rw [← h.sum r, List.map_map, ← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun s m => closed_coef (Halved.cast_mul_of_ne_zero d (h.1.terms s m).coef))
theorem natCast : Has (n : Tensor.V) θ fun _ => n := (number (by simp)).congr (by simp)
theorem intCast {z : ℤ} : Has (z : Tensor.V) θ fun _ => z := (number (by simp)).congr (by simp)
theorem ofNat : Has (OfNat.ofNat n) θ fun _ => n := natCast
theorem neg (h : Has a θ f) : Has (-a) θ fun η => -f η := (h.mul (number (by simp))).congr (by simp)
theorem sub (h : Has a θ f) (h' : Has b θ g) : Has (a - b) θ fun η => f η - g η := (h.add h'.neg).congr fun _ _ => (sub_eq_add_neg ..).symm
theorem pow (h : Has a θ f) : Has (a ^ n) θ fun η => f η ^ n := by
  induction n with
  | zero => exact (ofNat (n := 1)).congr (by simp)
  | succ n ih => rw [show a ^ (n + 1) = a ^ n * a by simp only [HPow.hPow, List.replicate_succ', List.foldl_append]; rfl]
                 exact (ih.mul h).congr fun _ _ => (pow_succ ..).symm
theorem div (h : Has a θ f) (z : Dyad (1 / n)) : Has (a / n) θ fun η => (1 / n : ℚ) * f η := h.scaled z
theorem summed (h : Has a θ f) (n : A.Nodup) (b : Bare A) : Has (Tensor.summed.V a A) θ (sumOn A f) := by
  have own v : v ∈ among a.axes A ++ A.removeAll a.axes ↔ v ∈ A := by
    by_cases m : v ∈ a.axes
    · have := (h.1.axes.2.1 v m).2; cases v; simp_all [among, List.removeAll]
    · simp [among, List.removeAll, m]
  have w {η} s m := within_summed (θ := θ) (η := η) (h.1.within s m) n b own
  simp only [Tensor.summed.V, b.unmasked.bare, h.1.sized]
  refine intro (h.1.axes.of_sub (h.1.axes.1.filter _) List.filter_sublist.subset) (List.forall_mem_map.2 fun s m => (w (η := 0) s m).1)
    (List.Subset.refl _) fun η r => ?_
  rw [List.map_map, Function.comp_def, List.map_congr_left (g := fun s => sumOn A (s.closed θ) η) fun s m => (w s m).2, ← sumOn_listSum]
  exact sumOn_congr r fun ξ k _ => h.sum k
theorem rename (h : Has a θ f) (x : Bare A) (y : Bare B) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) :
    Has (Tensor.rename.V a A B) θ fun η => f (η ∘ newName A B) := by
  have size v : (newName A B v).size = v.size := (newName_cases A B v).elim (congrArg _) fun m => (s _ m).symm
  have bare v : (v.copy = 0 → (newName A B v).copy = 0) ∧ (v.masks = [] → (newName A B v).masks = []) :=
    (newName_cases A B v).elim (fun e => by simp [e]) fun m => by simp [y _ (List.of_mem_zip m).2]
  have w {η} s m := within_renamed (θ := θ) (η := η) (h.1.within s m)
    (fun v z => (newName_cases A B v).resolve_right fun m => z (x _ (List.of_mem_zip m).1).1) size bare
  simp only [Tensor.rename.V, x.unmasked.bare, y.unmasked.bare]
  refine intro ⟨nodup_eraseDups, fun v m => ?_, fun v m => ?_⟩ (List.forall_mem_map.2 fun s m => (w (η := 0) s m).1)
    (fun _ => List.mem_eraseDups.2) fun η r => ?_
  · obtain ⟨u, k, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 m); exact (h.1.axes.2.1 u k).imp (bare u).1 (bare u).2
  · obtain ⟨u, k, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 m); exact (h.1.axes.2.2 u k).trans_eq (size u).symm
  · rw [List.map_map, ← h.sum (η := η ∘ newName A B) fun v p => size v ▸ r _ (size v ▸ p)]
    exact congrArg _ (List.map_congr_left fun s m => (w s m).2)
theorem run (h : t.Good) (w : first + n ≤ t.table.width) : Has (t.run first n) θ fun η => ∑ k ∈ range n, 2 ^ k * t.at θ η (first + k) := by
  refine (form h ⟨by simp, fun p => by split <;> simp⟩).congr fun η _ => ?_
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le w
  rw [e, sum_range_add, sum_range_add, sum_eq_zero fun p k => by simp [(mem_range.1 k).not_ge], sum_eq_zero (s := range m) fun p k => by simp]
  simp only [(by simp : ((0 : ℚ) : 𝔽) = 0), zero_add, add_zero]
  refine sum_congr rfl fun k l => ?_
  have l := mem_range.1 l
  have : (List.range' first n).idxOf (first + k) = k := by
    have := (List.nodup_range' (s := first) (n := n)).idxOf_getElem k (by simpa); rwa [List.getElem_range', one_mul] at this
  rw [if_pos (by simpa), this, show (2 ^ k : ℚ) = (2 ^ k : ℕ) by simp, Halved.cast_natCast]; simp
end Has
theorem val_of_form {φ} (h : t.Good) (G : a.Good) (k : Tensor.form?.V (Grid.form.V t 0 0 + a) = some (u, φ)) (r : InRange η) :
    a.val θ η = φ.const + ∑ p ∈ range t.table.width, φ.coef p * t.at θ η p := by
  have n := number?_form (form?_form (t := t) (coef := 0) (c := 0))
  obtain rfl : u = t := by
    obtain ⟨c, d, x, -⟩ | ⟨t, φ, c, ⟨x, -⟩ | ⟨-, x⟩, e⟩ | ⟨c, x, -⟩ | ⟨t, φ, u, ψ, x, -, -, -, e⟩ | e := add_cases (Grid.form.V t 0 0) a
    any_goals (rw [n] at x; cases x)
    iterate 2 (rw [e, form?_form] at k; rw [form?_form] at x; cases k; cases x; rfl)
    obtain ⟨y, l, e'⟩ := form?_some k
    have := (List.cons.inj (congrArg Tensor.V.terms (e.symm.trans e'))).1
    obtain rfl := (Prod.mk.inj (List.cons.inj (TermOf.mk.inj this).2).1).1; cases l; rfl
  simpa using (((Has.form h (coef := 0) (c := 0) (by simp)).add (.self G)).of_form k).2.2 η r
theorem form?_run (w : first + n ≤ t.table.width) : ∃ φ, Tensor.form?.V (t.run first n) = some (t, φ) ∧ φ.coefs.map (·.1) = List.range' first n := by
  refine ⟨_, form?_form, ?_⟩
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le w
  rw [List.filter_map, List.map_map, e, List.range_add, List.range_add, List.filter_append, List.filter_append, List.filter_eq_nil_iff.2 (by simp; omega),
    List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp)]
  simp [List.range'_eq_map_range, Function.comp_def]
theorem length_run (w : first + n ≤ t.table.width) : (Tensor.form?.V (t.run first n)).get!.2.coefs.length = n := by
  obtain ⟨φ, e, k⟩ := form?_run w; simpa [e] using congrArg List.length k
theorem slice_run (w : first + n ≤ t.table.width) : Tensor.slice.V (t.run first n) low high = t.run (first + low) (min high n - low) := by
  obtain ⟨φ, e, k⟩ := form?_run w
  simp only [Tensor.slice.V, e, Option.get!_some, k]; congr 1
  rcases le_total high n with l | l <;> simp [List.take_range'_of_length_le, List.take_range'_of_length_ge, List.drop_range', l]
theorem plane_run (w : first + n ≤ t.table.width) (h : low < n) : Tensor.plane.V (t.run first n) low = t.run (first + low) 1 :=
  (slice_run w).trans (by congr; omega)
theorem axes_run : (t.run first n).axes = Grid.axes.V t := rfl
end Readable.Direct.Dy
