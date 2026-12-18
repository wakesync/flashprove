-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The values of sums, products and sums over axes of tensors, and of forms. -/
import Direct.TensorInner
noncomputable section
namespace Readable
open Direct Finset TermOf
local notation "𝔽" => Direct.F
def Proper (A : Axes) : Prop := A.Nodup ∧ Bare A ∧ ∀ v ∈ A, 0 < v.size
theorem Proper.of_sub {A B : Axes} (h : Proper A) (n : B.Nodup) (s : B ⊆ A) : Proper B := ⟨n, fun v m => h.2.1 v (s m), fun v m => h.2.2 v (s m)⟩
theorem Proper.union {A B : Axes} (h : Proper A) (g : Proper B) : Proper (A ++ B).eraseDups :=
  ⟨nodup_eraseDups, fun v m => (List.mem_append.1 (List.mem_eraseDups.1 m)).elim (h.2.1 v) (g.2.1 v),
    fun v m => (List.mem_append.1 (List.mem_eraseDups.1 m)).elim (h.2.2 v) (g.2.2 v)⟩
theorem Proper.volume_pos {A : Axes} (h : Proper A) : 0 < volume A := List.prod_pos (List.forall_mem_map.2 h.2.2)
/-- The new name of a variable. -/
def newName (A B : Axes) (v : Axis) : Axis := ((A.zip B).lookup v).getD v
theorem newName_cases (A B v) : newName A B v = v ∨ (v, newName A B v) ∈ A.zip B := by
  unfold newName; cases e : (A.zip B).lookup v with
  | none => exact .inl rfl
  | some w => obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e; simp [e]
theorem Direct.InRange.newName {A B η} (r : InRange η) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) : InRange (η ∘ newName A B) := fun v p =>
  have e : (Readable.newName A B v).size = v.size := (newName_cases A B v).elim (congrArg _) fun m => (s _ m).symm
  e ▸ r _ (e ▸ p)
variable [Setting] {θ θ' : Tabs 𝔽} {η ξ : Place} {a b : Tensor.V} {t u : Grid.V} {A B : Axes} {n first low high : ℕ} {x : Atom.V}

/-- Summed variables are copies. -/
structure Tensor.V.Fair (a : Tensor.V) : Prop where
  (axes : Proper a.axes) (terms : ∀ s ∈ a.terms, s.Good)
  free : ∀ s ∈ a.terms, ∀ f ∈ s.factors, ∀ v ∈ f.2, v.copy = 0 → v ∈ a.axes
/-- A term has the mask on the free variable. -/
def Tensor.V.Bears (a : Tensor.V) (v : Axis) (m : Mask) : Prop := v.copy = 0 ∧ ∃ s ∈ a.terms, Marks s.factors v m
/-- All terms with the variable have it. -/
def Tensor.V.Shares (a : Tensor.V) (v : Axis) (m : Mask) : Prop := a.Bears v m ∧ ∀ s ∈ a.terms, v ∈ vars.V s → Marks s.factors v m
/-- All its masks are 1. -/
def Tensor.V.Lit (a : Tensor.V) (η : Place) : Prop := ∀ v m, a.Bears v m → m.On (η v)
structure Tensor.V.Good (a : Tensor.V) : Prop extends a.Fair where
  plain : ∀ v m, ¬a.Bears v m
structure Grid.V.Fair (t : Grid.V) : Prop where
  (axes : Proper (Grid.axes.V t)) (masks : Fitted (Grid.sized.V t)) (lanes : volume t.lanes = 32)
  sizes : t.table.J1 = volume t.j1 ∧ t.table.A = volume t.along ∧ t.table.J2 * t.table.slots = volume (t.j2 ++ t.slots)
  plain : t.table.zeros = 0 ∧ t.table.coded = [] ∧ t.table.aside = false
  align : 0 < t.table.align
  paged : (∀ η, InRange η → ind (Alive (Grid.sized.V t) η) = t.table.liveAt (index (t.j1 ++ t.j2) η)) ∧
    ∀ x ∈ t.table.paged, x.bounds.prod = volume (t.j1 ++ t.j2) ∧ t.table.slots = volume t.slots
  placed : ∀ v ∈ Grid.sized.V t, ∀ m ∈ v.masks, 1 < v.size ∧
    ({ v with masks := [] } ∈ t.j1 ++ t.j2 ∨ { v with masks := [] } ∈ t.along ∧ m.switch.isSome)
/-- A table as the function declares it. -/
structure Grid.V.Good (t : Grid.V) : Prop where
  (axes : Proper (Grid.axes.V t)) (masks : ∀ m ∈ t.masks, m = []) (lanes : volume t.lanes = 32)
  sizes : t.table.J1 = volume t.j1 ∧ t.table.A = volume t.along ∧ t.table.J2 * t.table.slots = volume (t.j2 ++ t.slots)
  plain : t.table.paged = none ∧ t.table.zeros = 0 ∧ t.table.coded = [] ∧ t.table.aside = false
  align : 0 < t.table.align
theorem Grid.V.Good.fair (h : t.Good) : t.Fair := have u : Unmasked (Grid.sized.V t) := unmasked_masked h.masks
  { h with masks := u.fitted, plain := h.plain.2, paged := ⟨fun _ _ => by rw [ind_pos u.alive, Table.V.liveAt, h.plain.1]; rfl, by simp [h.plain.1]⟩
           placed v k m c := by simp [u v k] at c }
def Grid.V.live (t : Grid.V) (η : Place) : Prop := Alive (Grid.sized.V t) η
theorem Grid.V.Good.live (h : t.Good) : t.live η := (unmasked_masked h.masks).alive
def Grid.V.at (t : Grid.V) (θ : Tabs 𝔽) (η : Place) (k : ℕ) : 𝔽 := t.bit θ ((Grid.axes.V t).map η) k
/-- The number on n planes from first on. -/
def Grid.V.run (t : Grid.V) (first n : ℕ) : Tensor.V := Grid.number.V t (List.range' first n)
/-- a is in order and has these values. -/
def Has (a : Tensor.V) (θ : Tabs 𝔽) (f : Place → 𝔽) : Prop := a.Good ∧ ∀ η, InRange η → a.val θ η = f η
/-- The same with masks. -/
def Val (a : Tensor.V) (θ : Tabs 𝔽) (f : Place → 𝔽) : Prop := a.Fair ∧ ∀ η, InRange η → a.val θ η = f η
/-- Where P holds, a is alive and has these values. -/
def HasOn (P : Place → Prop) (a : Tensor.V) (θ : Tabs 𝔽) (f : Place → 𝔽) : Prop := a.Fair ∧ ∀ η, InRange η → P η → a.Lit η ∧ a.val θ η = f η
variable {f g : Place → 𝔽} {P Q : Place → Prop} {v : Axis} {m : Mask}
theorem Tensor.V.Good.lit (h : a.Good) : a.Lit η := fun v m k => (h.plain v m k).elim
theorem Has.val (h : Has a θ f) : Val a θ f := ⟨h.1.toFair, h.2⟩
theorem Has.on (h : Has a θ f) : HasOn P a θ f := ⟨h.1.toFair, fun η r _ => ⟨h.1.lit, h.2 η r⟩⟩
theorem Val.has (h : Val a θ f) (p : ∀ v m, ¬a.Bears v m) : Has a θ f := ⟨⟨h.1, p⟩, h.2⟩
theorem Val.self (h : a.Fair) : Val a θ (a.val θ) := ⟨h, fun _ _ => rfl⟩
theorem Val.congr (h : Val a θ f) (e : ∀ η, InRange η → f η = g η) : Val a θ g := ⟨h.1, fun η r => (h.2 η r).trans (e η r)⟩
theorem Val.on (h : Val a θ f) (e : ∀ η, InRange η → P η → a.Lit η ∧ f η = g η) : HasOn P a θ g :=
  ⟨h.1, fun η r p => (e η r p).imp_right (h.2 η r).trans⟩
theorem HasOn.mono (h : HasOn P a θ f) (e : ∀ η, InRange η → Q η → P η ∧ f η = g η) : HasOn Q a θ g :=
  ⟨h.1, fun η r q => (h.2 η r (e η r q).1).imp_right (·.trans (e η r q).2)⟩
theorem HasOn.congr (h : HasOn P a θ f) (e : ∀ η, InRange η → P η → f η = g η) : HasOn P a θ g := h.mono fun η r p => ⟨p, e η r p⟩

theorem flat_map (rest) : flat.V A (A.map η ++ rest) = index A η := by
  have (k : ℕ) : ((A.map η ++ rest).zip (sizes A)).foldl (fun high d => d.2 * high + d.1) k = volume A * k + index A η := by
    induction A generalizing k with
    | nil => simp [sizes]
    | cons a A ih => simp only [sizes, List.map_cons, List.cons_append, List.zip_cons_cons, List.foldl_cons, volume_cons, index] at ih ⊢; rw [ih]; ring
  exact (this 0).trans (zero_add _)
theorem flat_map' : flat.V A (A.map η) = index A η := by simpa using flat_map (A := A) []
theorem Grid.V.Fair.at_eq (h : t.Fair) (k) : t.at θ η k = θ t.table.id [η t.card, index t.j1 η, index t.along η,
    Table.rows.V t.table * (index (t.j2 ++ t.slots) η / t.table.slots) + t.table.width * (index (t.j2 ++ t.slots) η % t.table.slots) + k,
    index t.lanes η] := by
  have n : ¬t.Abreast := fun x => x.2.ne h.sizes.1
  have e := flat_map (A := t.j2 ++ t.slots) (η := η) (t.lanes.map η)
  simp only [List.map_append, List.append_assoc] at e
  simp [Grid.V.at, Grid.V.bit, n, Grid.axes.V, Grid.place.V, flat_map, flat_map', add_comm 1, add_right_comm _ 1, ← List.drop_drop, e]
theorem Grid.V.Good.at_eq (h : t.Good) (k) : t.at θ η k = θ t.table.id [η t.card, index t.j1 η, index t.along η,
    Table.rows.V t.table * (index (t.j2 ++ t.slots) η / t.table.slots) + t.table.width * (index (t.j2 ++ t.slots) η % t.table.slots) + k,
    index t.lanes η] := h.fair.at_eq k

/-! ## Tensors as sums of terms -/
theorem Tensor.V.Fair.within (h : a.Fair) : ∀ s ∈ a.terms, s.Within a.axes := fun s m =>
  ⟨h.terms s m, fun v k => let ⟨f, x, y⟩ := mem_vars.1 k; h.free s m f x v y⟩
theorem Tensor.V.Fair.val_eq (h : a.Fair) : a.val θ η = (a.terms.map (·.closed θ η)).sum := by
  rw [Tensor.V.val, sumVal_eq, List.map_congr_left fun s m => val_closed h.axes.2.1 (h.within s m).2]
theorem Val.intro {ts} (p : Proper A) (w : ∀ s ∈ ts, s.Within B) (s : B ⊆ A) (e : ∀ η, InRange η → (ts.map (·.closed θ η)).sum = f η) :
    Val ⟨A, ts⟩ θ f :=
  have G : Tensor.V.Fair ⟨A, ts⟩ := ⟨p, fun s m => (w s m).1, fun y m f k v l z => s ((w y m).2 v (mem_vars.2 ⟨f, k, l⟩) z)⟩
  ⟨G, fun η r => G.val_eq.trans (e η r)⟩
theorem Val.sum (h : Val a θ f) (r : InRange η) : (a.terms.map (·.closed θ η)).sum = f η := h.1.val_eq.symm.trans (h.2 η r)
theorem Has.congr (h : Has a θ f) (e : ∀ η, InRange η → f η = g η) : Has a θ g := ⟨h.1, fun η r => (h.2 η r).trans (e η r)⟩
theorem val_congr (e : ∀ v ∈ a.axes, η v = ξ v) : a.val θ η = a.val θ ξ := by
  simp only [Tensor.V.val, sumVal_eq]; exact congrArg _ (List.map_congr_left fun s _ => reads_val _ _ fun v m => e v m.2)
theorem Tensor.V.Fair.val_congr (_ : a.Fair) (e : ∀ v ∈ a.axes, η v = ξ v) : a.val θ η = a.val θ ξ := Readable.val_congr e
theorem mem_reads {i} : i ∈ Tensor.reads.V a ↔ ∃ s ∈ a.terms, ∃ f ∈ s.factors, i ∈ f.1.reads := by simp [Tensor.reads.V]
theorem Tensor.V.Fair.sumVal_reads (h : a.Fair) (e : ∀ i ∈ Tensor.reads.V a, θ i = θ' i) : sumVal θ A a.terms η = sumVal θ' A a.terms η := by
  simp only [sumVal_eq]
  exact congrArg _ (List.map_congr_left fun s m => congrFun ((h.terms s m).val_reads fun f k i l => e i (mem_reads.2 ⟨s, m, f, k, l⟩)) η)
theorem Tensor.V.Fair.val_reads (h : a.Fair) (e : ∀ i ∈ Tensor.reads.V a, θ i = θ' i) : a.val θ η = a.val θ' η := h.sumVal_reads e
theorem sumVal_assign {ts} : sumVal θ A ts (assign ξ (A.zip (A.map η))) = sumVal θ A ts η := by
  simp only [sumVal_eq]; exact congrArg _ (List.map_congr_left fun s _ => reads_val _ _ fun v m => assign_zip_map m.2)
theorem val_single : Tensor.V.val θ ⟨A, [⟨1, [(x, A)]⟩]⟩ η = x.val θ (A.map η) := by
  have : (vars.V (⟨1, [(x, A)]⟩ : TermV)).removeAll A = [] := by simp [List.removeAll, mem_vars]
  simp [Tensor.V.val, sumVal_eq, val_eq, this, sumOn, prodVal_eq]
theorem val_atom : (x : Tensor.V).val θ η = x.val θ (x.axes.map η) := val_single
theorem fair_atom : (x : Tensor.V).Fair ↔ x.Good ∧ ∀ v ∈ x.axes, v.copy = 0 := by
  refine ⟨fun h => ⟨(h.terms _ List.mem_cons_self).atoms _ List.mem_cons_self, fun v m => (h.axes.2.1 v m).1⟩, fun ⟨h, c⟩ => ?_⟩
  have F := (Atom.V.good_iff.1 h).1
  exact ⟨⟨F.nodup, fun v m => ⟨c v m, (F.axes v m).2⟩, fun v m => (F.axes v m).1⟩,
    List.forall_mem_singleton.2 ⟨⟨by simp, by simpa using fun v m => (F.axes v m).2⟩, by simpa⟩, by simp +contextual⟩
/-- The mask is on the axis that v stands for. -/
def Bounds' (A : Axes) (v : Axis) (m : Mask) : Prop := ∃ w ∈ A, { w with masks := [] } = v ∧ m ∈ w.masks
theorem alive_iff : Alive A η ↔ ∀ v m, Bounds' A v m → m.On (η v) :=
  ⟨fun h _ m ⟨w, a, b, c⟩ => b ▸ h w a m c, fun h w a m c => h _ m ⟨w, a, rfl, c⟩⟩
omit [Setting] in
theorem Unmasked.bounds (h : Unmasked A) : ¬Bounds' A v m := fun ⟨w, a, _, c⟩ => by simp [h w a] at c
omit [Setting] in
theorem lookup_masked (p : Proper A) {ms : List (List Mask)} : (∃ l ∈ (A.zip ms).lookup v, m ∈ l) ↔ Bounds' (masked A ms) v m := by
  induction A generalizing ms with
  | nil => simp [Bounds', masked]
  | cons w A ih =>
    have q := p.of_sub p.1.of_cons (List.subset_cons_self ..); have := ih q (ms := ms.tail)
    rw [masked_cons, Bounds', List.exists_mem_cons_iff, ← Bounds', ← this, unmask (p.2.1 w (.head _)).2]
    obtain _ | ⟨l, ms⟩ := ms; · simp
    by_cases e : v = w
    · subst e; simp; exact fun _ k => ((List.nodup_cons.1 p.1).1 (List.of_mem_zip (mem_of_lookup k)).1).elim
    · simp [List.lookup_cons, beq_false_of_ne e, Ne.symm e]
theorem bears_single (p : Proper A) : Tensor.V.Bears ⟨B, [⟨1, [(x, A)]⟩]⟩ v m ↔ ¬x.Numbers ∧ Bounds' (masked A x.masks) v m := by
  simp only [Tensor.V.Bears, marks_iff, List.mem_singleton, exists_eq_left, ← lookup_masked p]
  exact and_iff_right_of_imp fun ⟨_, _, k, _⟩ => (p.2.1 v (List.of_mem_zip (mem_of_lookup k)).1).1
theorem bears_atom (p : Proper x.axes) : (x : Tensor.V).Bears v m ↔ ¬x.Numbers ∧ Bounds' (Atom.sized.V x) v m := bears_single p
theorem lit_atom (p : Proper x.axes) (h : Alive (Atom.sized.V x) η) : (x : Tensor.V).Lit η := fun v m k => alive_iff.1 h v m ((bears_atom p).1 k).2
theorem good_atom : (x : Tensor.V).Good ↔ x.Good ∧ (∀ v ∈ x.axes, v.copy = 0) ∧ (x.Numbers ∨ Unmasked (Atom.sized.V x)) := by
  rw [← and_assoc, ← fair_atom]
  exact ⟨fun h => ⟨h.1, or_iff_not_imp_left.2 fun n w k => List.eq_nil_iff_forall_not_mem.2 fun m c => h.plain _ m ((bears_atom h.axes).2 ⟨n, w, k, rfl, c⟩)⟩,
    fun h => ⟨h.1, fun v m k => let k := (bears_atom h.1.axes).1 k; h.2.elim k.1 (·.bounds k.2)⟩⟩
theorem Val.atom (p : Proper A) (e : x.axes = A) (F : (∀ v ∈ x.axes, 0 < v.size ∧ v.masks = []) → x.Fine) (G : ∀ s ∈ x.parts, s.Good)
    (b : ∀ y ∈ x.beside, y.Good) (v : ∀ η, InRange η → ind (Opened (x.kind.Whole x.name) (Atom.sized.V x) ((bare (Atom.sized.V x)).map η)) *
      x.kind.val θ A (A.map η) (sumVal θ A x.parts η) = f η) : Val ⟨A, [⟨1, [(x, A)]⟩]⟩ θ f := by
  subst e
  exact ⟨fair_atom.2 ⟨Atom.V.good_iff.2 ⟨F fun v k => ⟨p.2.2 v k, (p.2.1 v k).2⟩, G, b⟩, fun v k => (p.2.1 v k).1⟩,
    fun η r => by rw [← v η r, val_single, atom_val_eq, sumVal_assign, Atom.sized.V, bare_masked, p.2.1.unmasked.bare]⟩
theorem Has.atom (p : Proper A) (e : x.axes = A) (F : (∀ v ∈ x.axes, 0 < v.size ∧ v.masks = []) → x.Fine) (G : ∀ s ∈ x.parts, s.Good)
    (b : x.beside = [] ∧ Unmasked (Atom.sized.V x))
    (v : ∀ η, InRange η → x.kind.val θ A (A.map η) (sumVal θ A x.parts η) = f η) : Has ⟨A, [⟨1, [(x, A)]⟩]⟩ θ f :=
  (Val.atom p e F G (by simp [b.1]) fun η r => by rw [ind_pos b.2.opened, one_mul, v η r]).has fun _ _ k =>
    b.2.bounds (by have := ((bears_single p).1 k).2; rwa [← e] at this)
theorem Tensor.V.Good.on (_ : a.Good) (b : ∀ v ∈ A, v.masks = []) : Tensor.on.V a A = a := by
  have : Unmasked (among A a.axes) := fun v m => b v (List.mem_filter.1 m).1
  simp [Tensor.on.V, confined_eq this]
theorem Tensor.V.Bears.mem (k : a.Bears v m) (h : a.Fair) : v ∈ a.axes := let ⟨z, s, i, j⟩ := k; (h.within s i).2 v j.mem z
theorem bare_sized {all} : bare (Tensor.sized.V a all) = bare a.axes := List.map_map
theorem Tensor.V.Fair.bare (h : a.Fair) {all} : bare (Tensor.sized.V a all) = a.axes := bare_sized.trans h.axes.2.1.unmasked.bare
theorem Tensor.V.Fair.bounds (h : a.Fair) {all} : Bounds' (Tensor.sized.V a all) v m ↔ if all then a.Bears v m else a.Shares v m := by
  have k : m ∈ (sizedBy.V (a.terms.flatMap (·.factors)) v).masks ↔ ∃ s ∈ a.terms, Marks s.factors v m :=
    marks_iff.trans (by simp only [marks_iff, List.mem_flatMap]; tauto)
  have e : Bounds' (Tensor.sized.V a all) v m ↔ v ∈ a.axes ∧ (∃ s ∈ a.terms, Marks s.factors v m) ∧ (all ∨ ∀ s ∈ a.terms, v ∈ vars.V s → Marks s.factors v m) := by
    simp only [Bounds', Tensor.sized.V, List.mem_map, exists_exists_and_eq_and, ← k]
    refine ⟨fun ⟨w, i, j, l⟩ => ?_, fun ⟨i, l⟩ => ⟨v, i, unmask (h.axes.2.1 v i).2, by simpa [Marks, or_iff_not_imp_left] using l⟩⟩
    obtain rfl := (unmask (h.axes.2.1 w i).2).symm.trans j; exact ⟨i, by simpa [Marks, or_iff_not_imp_left] using l⟩
  have z : v ∈ a.axes ∧ (∃ s ∈ a.terms, Marks s.factors v m) ↔ a.Bears v m := ⟨.imp_left fun i => (h.axes.2.1 v i).1, fun i => ⟨i.mem h, i.2⟩⟩
  rw [e, ← and_assoc, z]; cases all <;> simp [Tensor.V.Shares]
theorem Tensor.V.Fair.bears (h : a.Fair) {all} (k : Bounds' (Tensor.sized.V a all) v m) : a.Bears v m := by
  rw [h.bounds] at k; split at k; exacts [k, k.1]
theorem Tensor.V.Fair.lit_iff (h : a.Fair) : a.Lit η ↔ Alive (Tensor.sized.V a true) η := by simp only [alive_iff, h.bounds, if_true, Tensor.V.Lit]
theorem Tensor.V.Lit.alive (l : a.Lit η) (h : a.Fair) {all} : Alive (Tensor.sized.V a all) η := alive_iff.2 fun v m k => l v m (h.bears k)
theorem Tensor.V.Fair.fitted (h : a.Fair) {all} : Fitted (Tensor.sized.V a all) := fun w i m j =>
  let ⟨_, s, k, l⟩ := h.bears ⟨w, i, rfl, j⟩; l.fits (h.terms s k).goods
theorem Tensor.V.Good.sized (h : a.Good) (all) : Tensor.sized.V a all = a.axes :=
  (Unmasked.bare fun w i => List.eq_nil_iff_forall_not_mem.2 fun m j => h.plain _ m (h.bears ⟨w, i, rfl, j⟩)).symm.trans h.bare
/-- **The tensor where these axes are live.** -/
theorem Val.within (h : Val a θ f) (u : Fitted A) : Val (Tensor.on.V a A) θ fun η => ind (Alive (many (among A a.axes)) η) * f η := by
  have s w (i : w ∈ among A a.axes) : { w with masks := [] } ∈ a.axes := by simpa using (List.mem_filter.1 i).2
  have w {η} y i := within_confined (θ := θ) (η := η) (h.1.within y i) h.1.axes.2.1
    ((u.sub (List.filter_subset_self _)).fitting fun w i => (h.1.axes.2.2 _ (s w i) :)) (by rw [zip_bare]; exact List.forall_mem_map.2 fun w i _ => s w i)
  refine intro h.1.axes (List.forall_mem_map.2 fun y i => (w (η := 0) y i).1) (List.Subset.refl _) fun η r => ?_
  rw [← h.sum r, ← List.sum_map_mul_left, List.map_map, ← opened_false]; exact congrArg _ (List.map_congr_left fun y i => (w y i).2)
theorem bears_on (k : (Tensor.on.V a A).Bears v m) : a.Bears v m ∨ Bounds' (among A a.axes) v m := by
  obtain ⟨z, _, o, k⟩ := k; obtain ⟨s, i, rfl⟩ := List.mem_map.1 o
  refine (confined_marks.1 k).imp (⟨z, s, i, ·⟩) fun ⟨w, j, l⟩ => ?_
  rw [zip_bare] at j; obtain ⟨_, q, ⟨⟩⟩ := List.mem_map.1 j; exact ⟨_, q, rfl, l⟩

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
theorem val_form (p : Proper (Grid.axes.V t)) (m : Fitted (Grid.sized.V t)) {coef : ℕ → ℚ} {c : ℚ} (d : (c.den : 𝔽) ≠ 0 ∧ ∀ p, ((coef p).den : 𝔽) ≠ 0) :
    Val (Grid.form.V t coef c) θ fun η => ind (t.live η) * (c + ∑ p ∈ range t.table.width, coef p * t.at θ η p) := by
  refine Val.atom p rfl (fun k => ⟨p.1, k, m, rfl, le_rfl, fun h => absurd rfl h, fun θ θ' e => ?_,
    ⟨rfl, rfl, d.1, fun q => ?_⟩, fun h => absurd rfl h, fun _ => trivial⟩) nofun nofun fun η _ => ?_
  · funext is; simp only [atom_val_eq, Kind.V.val, Grid.V.bit, e _ List.mem_cons_self]
  · rw [coef_form]; split; exacts [d.2 q, by simp]
  · rw [opened_true (by trivial)]
    exact congrArg (fun z : 𝔽 => _ * (_ + z)) (sum_congr rfl fun q k => by rw [coef_form, if_pos (mem_range.1 k)]; rfl)
theorem bears_form (p : Proper (Grid.axes.V t)) {coef c} : (Grid.form.V t coef c).Bears v m ↔ Bounds' (Grid.sized.V t) v m :=
  (bears_single p).trans (and_iff_right nofun)
theorem has_form (p : Proper (Grid.axes.V t)) (m : ∀ m ∈ t.masks, m = []) {coef : ℕ → ℚ} {c : ℚ} (d : (c.den : 𝔽) ≠ 0 ∧ ∀ p, ((coef p).den : 𝔽) ≠ 0) :
    Has (Grid.form.V t coef c) θ fun η => c + ∑ p ∈ range t.table.width, coef p * t.at θ η p := have u := unmasked_masked m
  ((val_form p u.fitted d).congr fun _ _ => by rw [ind_pos (by exact u.alive), one_mul]).has fun _ _ k => u.bounds ((bears_form p).1 k)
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
theorem Val.of_form {φ} (h : Val a θ f) (k : Tensor.form?.V a = some (t, φ)) : (Proper (Grid.axes.V t) ∧ Fitted (Grid.sized.V t)) ∧
    ((φ.const.den : 𝔽) ≠ 0 ∧ ∀ p, ((φ.coef p).den : 𝔽) ≠ 0) ∧ (∀ v m, a.Bears v m ↔ Bounds' (Grid.sized.V t) v m) ∧
    ∀ η, InRange η → f η = ind (t.live η) * (φ.const + ∑ p ∈ range t.table.width, φ.coef p * t.at θ η p) := by
  obtain ⟨x, e, rfl⟩ := form?_some k
  have G := ((h.1.terms _ List.mem_cons_self).atoms _ List.mem_cons_self).fine; have F := G.kind; have M := G.masks
  simp only [e] at F; simp only [Atom.sized.V, F.1, F.2.1] at M
  refine ⟨⟨h.1.axes, M⟩, F.2.2, fun v m => by rw [bears_single h.1.axes, F.2.1]; exact and_iff_right (by simp [Atom.V.Numbers, e]), fun η r => ?_⟩
  rw [← h.2 η r, val_single, atom_val_eq, e, Grid.V.live, ← opened_true trivial, F.1, F.2.1, Grid.sized.V, bare_masked, h.1.axes.2.1.unmasked.bare]; rfl
/-- A form is 0 where its table is dead, and alive just where its table is. -/
theorem Tensor.V.Fair.form_dead {φ} (h : a.Fair) (k : Tensor.form?.V a = some (t, φ)) (r : InRange η) (dead : ¬t.live η) : a.val θ η = 0 := by
  rw [((Val.self h).of_form k).2.2.2 η r, ind_neg dead, zero_mul]
theorem Tensor.V.Fair.form_lit {φ} (h : a.Fair) (k : Tensor.form?.V a = some (t, φ)) : a.Lit η ↔ t.live η := by
  simp only [Tensor.V.Lit, ((Val.self (θ := 0) h).of_form k).2.2.1, Grid.V.live, alive_iff]
theorem closed_number {c : ℚ} : closed ⟨c, []⟩ θ η = c := by simp [closed, copies, vars.V, variablesOf.V, sumOn, body, prodVal_eq]
theorem Val.of_number {c} (h : Val a θ f) (k : Tensor.number?.V a = some c) : a.axes = [] ∧ (c.den : 𝔽) ≠ 0 ∧ ∀ η, InRange η → f η = c := by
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
    (∃ t φ u ψ, Tensor.form?.V a = some (t, φ) ∧ Tensor.form?.V b = some (u, ψ) ∧ a.axes = b.axes ∧ (Grid.cut.V t = Grid.cut.V u ∧ t.masks = u.masks) ∧
      a + b = Grid.form.V t (fun p => φ.coef p + ψ.coef p) (φ.const + ψ.const)) ∨
    a + b = ⟨(a.axes ++ b.axes).eraseDups, a.terms ++ b.terms⟩ := by
  rw [show a + b = Tensor.add.V a b from rfl, Tensor.add.V]
  rcases Tensor.form?.V a with _ | ⟨t, φ⟩ <;> rcases Tensor.form?.V b with _ | ⟨u, ψ⟩ <;> rcases Tensor.number?.V a with _ | c <;>
    rcases Tensor.number?.V b with _ | d
  all_goals first
    | exact .inl ⟨_, _, rfl, rfl, rfl⟩ | exact .inr (.inl ⟨_, _, _, .inl ⟨rfl, rfl⟩, rfl⟩) | exact .inr (.inl ⟨_, _, _, .inr ⟨rfl, rfl⟩, rfl⟩)
    | exact .inr (.inr (.inl ⟨_, rfl, rfl⟩)) | exact .inr (.inr (.inr (.inr rfl))) | skip
  by_cases e : a.axes = b.axes ∧ Grid.cut.V t = Grid.cut.V u ∧ t.masks = u.masks
  · exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, e.1, e.2, by simp [e]⟩)))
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
theorem summed_bare : Tensor.summed.V a A = Tensor.summed.V a (bare A) := by simp [Tensor.summed.V]
theorem rename_bare : Tensor.rename.V a A B = Tensor.rename.V a (bare A) (bare B) := by simp [Tensor.rename.V]
omit [Setting] in
theorem bare_bare' (h : ∀ v ∈ A, v.copy = 0) : Bare (bare A) := List.forall_mem_map.2 fun v m => ⟨h v m, rfl⟩
theorem mem_axes_add (_ : a.Good) (_ : b.Good) {v} : v ∈ (a + b).axes ↔ v ∈ a.axes ∨ v ∈ b.axes := mem_add
theorem mem_axes_mul (_ : a.Good) (_ : b.Good) {v} : v ∈ (a * b).axes ↔ v ∈ a.axes ∨ v ∈ b.axes := mem_mul

/-- The terms on other axes, which have all of a's with several indices. -/
theorem Val.sumVal (h : Val a θ f) (p : Bare A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A) (r : InRange η) : sumVal θ A a.terms η = f η := by
  rw [sumVal_eq, ← h.sum r]
  refine congrArg _ (List.map_congr_left fun y m => val_eq_sumOn r (nodup_copies.filter _) fun v k => mem_copies.trans (and_congr_right fun l => ?_))
  exact ⟨mt fun z => (p v z).1, mt fun z => s v ((h.1.within y m).2 v l z) k⟩
theorem val_named (h : Val a θ f) (p : Proper (bare A)) (u : Fitted A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ bare A) {name stored id} {tag : TagV}
    (k : tag.number ≠ none → tag.meant = (Tensor.named.V a name A stored).core) (l : tag.number = none → stored = false ∧ id = 0) :
    Val ({ Tensor.named.V a name A stored with id, tag } : Atom.V) θ fun η => ind (Alive (many A) η) * f η := by
  simp only [Tensor.named.V, Atom.laid.V] at k ⊢
  refine Val.atom p rfl (fun w => ⟨p.1, w, by simpa [Atom.sized.V], rfl, le_rfl,
    fun _ θ η _ => sum_val unmasked_bare (.inl ⟨_, rfl⟩), fun θ θ' e => ?_, trivial, fun z => (k z).trans ?_, fun z => ?_⟩) h.1.terms nofun
    fun η r => by simp only [Atom.sized.V, masked_bare, Kind.V.Whole, opened_false, Kind.V.val, h.sumVal p.2.1 s r]
  · funext is; simp only [atom_val_eq, Kind.V.val, h.1.sumVal_reads e]
  · funext c is; simp only [Atom.V.core, atom_val_eq]
  · obtain ⟨rfl, rfl⟩ := l z; rfl
theorem bears_named (p : Proper (bare A)) {name stored id tag} :
    Tensor.V.Bears ({ Tensor.named.V a name A stored with id, tag } : Atom.V) v m ↔ Bounds' A v m :=
  (bears_single p).trans (by simp [Tensor.named.V, Atom.laid.V, Atom.V.Numbers])
theorem has_named (h : Has a θ f) (p : Proper A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A) {name stored id} {tag : TagV}
    (k : tag.number ≠ none → tag.meant = (Tensor.named.V a name A stored).core) (l : tag.number = none → stored = false ∧ id = 0) :
    Has ({ Tensor.named.V a name A stored with id, tag } : Atom.V) θ f := have u := p.2.1.unmasked; have q := u.bare.symm ▸ p
  ((val_named h.val q u.fitted (u.bare.symm ▸ s) k l).congr fun _ _ => by rw [ind_pos u.alive.many, one_mul]).has fun _ _ k => u.bounds ((bears_named q).1 k)
theorem bears_number {c} (h : Tensor.number?.V a = some c) : ¬a.Bears v m := by
  obtain rfl | ⟨rfl, -⟩ := number?_some h <;> simp [Tensor.V.Bears, marks_iff]
theorem number?_number {c} : Tensor.number?.V (Tensor.number.V c) = some c := by unfold Tensor.number.V; split <;> simp [Tensor.number?.V, *]
theorem bears_append {ts ts'} : Tensor.V.Bears ⟨A, ts ++ ts'⟩ v m ↔ Tensor.V.Bears ⟨A, ts⟩ v m ∨ Tensor.V.Bears ⟨A, ts'⟩ v m := by
  simp only [Tensor.V.Bears, List.mem_append, or_and_right, exists_or, and_or_left]
/-- A number that joins a form counts where the table is live. -/
def Tensor.V.Counts (a b : Tensor.V) (η : Place) : Prop := Tensor.number?.V a ≠ none → ∀ q ∈ Tensor.form?.V b, q.1.live η
/-- A secret sum in a product of secrets counts where its common masks are 1. -/
def Tensor.V.Stays (a y z : Tensor.V) (η : Place) : Prop :=
  a.terms.length > 1 ∧ Tensor.reads.V y ≠ [] ∧ Tensor.reads.V z ≠ [] → Alive (many (Tensor.sized.V a false)) η
namespace Val
theorem number {c : ℚ} (h : (c.den : 𝔽) ≠ 0) : Val (Tensor.number.V c) θ fun _ => c := by
  refine intro (B := []) ⟨.nil, nofun, nofun⟩ ?_ (List.Subset.refl _) fun η _ => ?_
  · split; · simp
    exact List.forall_mem_singleton.2 ⟨⟨⟨h, nofun⟩, nofun⟩, by simp [mem_vars]⟩
  · split <;> simp [closed_number, *]
theorem named (h : Val a θ f) (p : Proper (bare A)) (u : Fitted A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ bare A) {name} :
    Val (Tensor.named.V a name A false) θ fun η => ind (Alive (many A) η) * f η := val_named h p u s (fun z => absurd rfl z) fun _ => ⟨rfl, rfl⟩
theorem named' (h : Val a θ f) {name all} : Val (Tensor.named.V a name (Tensor.sized.V a all) false) θ fun η =>
    ind (Alive (many (Tensor.sized.V a all)) η) * f η := h.named (h.1.bare.symm ▸ h.1.axes) h.1.fitted fun _ m _ => h.1.bare.symm ▸ m
theorem append (h : Val a θ f) (h' : Val b θ g) (p : Proper A) (s : a.axes ++ b.axes ⊆ A) : Val ⟨A, a.terms ++ b.terms⟩ θ fun η => f η + g η :=
  intro p (List.forall_mem_append.2 ⟨fun y m => (h.1.within y m).imp_right fun k v l z => List.mem_append_left _ (k v l z),
    fun y m => (h'.1.within y m).imp_right fun k v l z => List.mem_append_right _ (k v l z)⟩) s fun η r => by simp [h.sum r, h'.sum r]
theorem shifted {φ c} (h : Val a θ f) (h' : Val b θ g) (x : Tensor.form?.V a = some (t, φ)) (y : Tensor.number?.V b = some c) :
    (Val (Grid.form.V t φ.coef (φ.const + c)) θ fun η => f η + ind (t.live η) * g η) ∧
    Val (Grid.form.V t (c * φ.coef ·) (c * φ.const)) θ fun η => f η * g η := by
  obtain ⟨⟨e, m⟩, d, -, k⟩ := h.of_form x; obtain ⟨-, d', k'⟩ := h'.of_number y
  exact ⟨(val_form e m ⟨den_add_ne d.1 d', d.2⟩).congr fun η r => by rw [k η r, k' η r, Rat.cast_add_of_ne_zero d.1 d']; ring,
    (val_form e m ⟨den_mul_ne d' d.1, fun p => den_mul_ne d' (d.2 p)⟩).congr fun η r => by
      simp only [k η r, k' η r, Rat.cast_mul_of_ne_zero d' d.1, Rat.cast_mul_of_ne_zero d' (d.2 _), mul_assoc, ← mul_sum]; ring⟩
/-- **A sum.** -/
theorem add (h : Val a θ f) (h' : Val b θ g) : Val (a + b) θ fun η => ind (a.Counts b η) * f η + ind (b.Counts a η) * g η := by
  have no {a : Tensor.V} {c} (y : Tensor.number?.V a = some c) : Tensor.form?.V a = none := by
    cases e : Tensor.form?.V a; exacts [rfl, by simp [number?_form e] at y]
  have one : ∀ q ∈ Tensor.form?.V a, ∀ c ∈ Tensor.number?.V b, a + b = Grid.form.V q.1 q.2.coef (q.2.const + c) := fun q x c y => by
    rw [show a + b = Tensor.add.V a b from rfl, Tensor.add.V, x, y, number?_form x]
  have two : ∀ q ∈ Tensor.form?.V b, ∀ c ∈ Tensor.number?.V a, a + b = Grid.form.V q.1 q.2.coef (q.2.const + c) := fun q x c y => by
    rw [show a + b = Tensor.add.V a b from rfl, Tensor.add.V, x, y, number?_form x, no y]
  by_cases x : ∃ q c, Tensor.form?.V a = some q ∧ Tensor.number?.V b = some c
  · obtain ⟨q, c, x, y⟩ := x; rw [one q x c y]; exact (h.shifted h' x y).1.congr (by simp [Tensor.V.Counts, x, y, no y])
  by_cases y : ∃ q c, Tensor.form?.V b = some q ∧ Tensor.number?.V a = some c
  · obtain ⟨q, c, x, y⟩ := y; rw [two q x c y]; exact (h'.shifted h x y).1.congr (by simp [Tensor.V.Counts, x, y, no y, add_comm])
  refine congr (f := fun η => f η + g η) ?_ fun η _ => by
    rw [ind_pos (p := a.Counts b η) fun n q k => (y ⟨q, _, k, (Option.ne_none_iff_exists'.1 n).choose_spec⟩).elim,
      ind_pos (p := b.Counts a η) fun n q k => (x ⟨q, _, k, (Option.ne_none_iff_exists'.1 n).choose_spec⟩).elim, one_mul, one_mul]
  obtain ⟨c, d, x, y, e⟩ | ⟨t, φ, c, k | k, e⟩ | ⟨c, y, e⟩ | ⟨t, φ, u, ψ, x, y, z, w, e⟩ | e := add_cases a b <;> rw [e]
  · obtain ⟨-, d, k⟩ := h.of_number x; obtain ⟨-, d', k'⟩ := h'.of_number y
    exact (number (den_add_ne d d')).congr fun η r => by rw [k η r, k' η r, Rat.cast_add_of_ne_zero d d']
  · exact (x ⟨_, _, k⟩).elim
  · exact (y ⟨_, _, k⟩).elim
  · exact (h'.append h h'.1.axes (by simp [axes_of_number y])).congr fun _ _ => add_comm ..
  · obtain ⟨⟨e, m⟩, d, -, k⟩ := h.of_form x; obtain ⟨-, d', -, k'⟩ := h'.of_form y
    replace z := (axes_of_form x).symm.trans (z.trans (axes_of_form y))
    obtain ⟨l, l'⟩ := at_of_cut (θ := θ) z w.1
    exact (val_form e m ⟨den_add_ne d.1 d'.1, fun p => den_add_ne (d.2 p) (d'.2 p)⟩).congr fun η r => by
      simp only [k η r, k' η r, Rat.cast_add_of_ne_zero d.1 d'.1, Rat.cast_add_of_ne_zero (d.2 _) (d'.2 _), add_mul, sum_add_distrib, l, l',
        Grid.V.live, Grid.sized.V, z, w.2]; ring
  · exact h.append h' (h.1.axes.union h'.1.axes) fun _ => List.mem_eraseDups.2
theorem united (h : Val a θ f) (y z) : (Val (united y z a) θ fun η => ind (a.Stays y z η) * f η) ∧ (united y z a).axes = a.axes := by
  unfold Readable.united Tensor.V.Stays; split <;> rename_i k 
  exacts [⟨h.named'.congr fun _ _ => by rw [forall_prop_of_true k], h.1.bare⟩, ⟨h.congr fun _ _ => by rw [ind_pos (by exact (absurd · k)), one_mul], rfl⟩]
/-- **A product.** -/
theorem mul (h : Val a θ f) (h' : Val b θ g) : Val (a * b) θ fun η => ind (a.Stays a b η) * f η * (ind (b.Stays a b η) * g η) := by
  have no {a : Tensor.V} {c} (y : Tensor.number?.V a = some c) : Tensor.reads.V a = [] := by obtain rfl | ⟨rfl, -⟩ := number?_some y <;> rfl
  obtain ⟨t, φ, c, ⟨x, y⟩ | ⟨x, y⟩, e⟩ | e := mul_cases a b <;> rw [e]
  · exact (h.shifted h' x y).2.congr (by simp [Tensor.V.Stays, no y])
  · exact (h'.shifted h x y).2.congr (by simp [Tensor.V.Stays, no y, mul_comm])
  obtain ⟨k, e⟩ := h.united a b; obtain ⟨k', e'⟩ := h'.united a b
  have w {η} s m s' m' := within_times (θ := θ) (η := η) (e ▸ k.1.within s m) (e' ▸ k'.1.within s' m') h'.1.axes.2.1
  refine intro (h.1.axes.union h'.1.axes) (List.forall_mem_flatMap.2 fun s m => List.forall_mem_map.2 fun s' m' => (w (η := 0) s m s' m').1)
    (fun _ => List.mem_eraseDups.2) fun η r => ?_
  rw [← k.sum r, ← k'.sum r, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← List.sum_map_mul_right]
  refine congrArg _ (List.map_congr_left fun s m => ?_)
  rw [Function.comp, List.map_map, ← List.sum_map_mul_left]; exact congrArg _ (List.map_congr_left fun s' m' => (w s m s' m').2)
theorem add' (h : Val a θ f) (h' : Val b θ g) (x : Tensor.number?.V a = none ∨ Tensor.form?.V b = none)
    (y : Tensor.number?.V b = none ∨ Tensor.form?.V a = none) : Val (a + b) θ fun η => f η + g η :=
  (h.add h').congr fun _ _ => by rcases x with x | x <;> rcases y with y | y <;> simp [Tensor.V.Counts, x, y]
theorem mul' (h : Val a θ f) (h' : Val b θ g) (x : Tensor.reads.V a = [] ∨ Tensor.reads.V b = [] ∨ a.terms.length ≤ 1 ∧ b.terms.length ≤ 1) :
    Val (a * b) θ fun η => f η * g η := (h.mul h').congr fun _ _ => by
  simp only [← not_lt] at x; rw [ind_pos (by intro; tauto), ind_pos (by intro; tauto), one_mul, one_mul]
theorem neg (h : Val a θ f) : Val (-a) θ fun η => -f η := (h.mul' (number (by simp)) (.inr (.inl rfl))).congr (by simp)
theorem scaled {c : ℚ} (h : Val a θ f) (d : (c.den : 𝔽) ≠ 0) : Val (Tensor.scaled.V c a) θ fun η => c * f η := by
  refine intro h.1.axes ?_ (List.Subset.refl _) fun η r => ?_
  · split; · simp
    exact List.forall_mem_map.2 fun s m => ⟨(h.1.terms s m).sub (den_mul_ne d (h.1.terms s m).coef) (List.Subset.refl _), (h.1.within s m).2⟩
  · split; · simp [*]
    rw [← h.sum r, List.map_map, ← List.sum_map_mul_left]
    exact congrArg _ (List.map_congr_left fun s m => closed_coef (Rat.cast_mul_of_ne_zero d (h.1.terms s m).coef))
theorem div (h : Val a θ f) (z : (n : 𝔽) ≠ 0) : Val (a / n) θ fun η => f η / n := by
  have p : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at z)
  refine (h.scaled (c := 1 / n) (by rwa [one_div, Rat.inv_natCast_den_of_pos p])).congr fun η _ => ?_
  rw [one_div, Rat.cast_inv_nat, div_eq_inv_mul]
/-- **A sum over axes** runs where the common masks are 1. -/
theorem summed (h : Val a θ f) (n : A.Nodup) (b : Bare A) :
    Val (Tensor.summed.V a A) θ (sumOn A fun η => ind (Alive (many (among (Tensor.sized.V a false) A)) η) * f η) := by
  set S := among (Tensor.sized.V a false) A; set L := S ++ A.removeAll a.axes
  have e : bare L = a.axes.filter (· ∈ A) ++ A.removeAll a.axes := by
    rw [bare_append, Unmasked.bare (A := A.removeAll _) fun v k => (b v (mem_remove.1 k).1).2, ← h.1.bare (all := false), bare, bare, List.filter_map]; rfl
  have own v : v ∈ bare L ↔ v ∈ A := by rw [e]; by_cases m : v ∈ a.axes <;> simp [List.removeAll, m]
  have d : (bare L).Nodup := e ▸ (h.1.axes.1.filter _).append (n.filter _) fun v i j => (mem_remove.1 j).2 (List.mem_filter.1 i).1
  have S' {w} (i : w ∈ L) (j : w.masks ≠ []) : w ∈ S := (List.mem_append.1 i).resolve_right fun k => j (b w (mem_remove.1 k).1).2
  have ax {w} (i : w ∈ S) : { w with masks := [] } ∈ a.axes := h.1.bare ▸ mem_bare (List.mem_filter.1 i).1
  have c {η} s m := within_confined (θ := θ) (η := η) (A := lacks s L) (L := bare (lacks s L)) (h.1.within s m) h.1.axes.2.1 (by
    rw [FitsOn, zip_bare]; exact List.forall_mem_map.2 fun w i j => have k := S' (mem_lacks.1 i).1 j
      ⟨h.1.fitted w (List.mem_filter.1 k).1, (h.1.axes.2.2 _ (ax k) :), rfl, rfl⟩)
    (by rw [zip_bare]; exact List.forall_mem_map.2 fun w i j => ax (S' (mem_lacks.1 i).1 j))
  have w {η} s m := within_summed (θ := θ) (η := η) (c (η := 0) s m).1 n b own (unused_pos (t := s)) fun v k => (confined_vars.1 k).elim lt_unused
    fun ⟨_, i, _⟩ => (b v ((own v).1 (List.map_subset _ (fun _ j => (mem_lacks.1 j).1) (List.of_mem_zip i).2))).1 ▸ unused_pos
  simp only [← spread_confined d] at w
  simp only [Tensor.summed.V, b.unmasked.bare]
  refine intro (h.1.axes.of_sub (h.1.axes.1.filter _) List.filter_sublist.subset) (List.forall_mem_map.2 fun s m => (w (η := 0) s m).1)
    (List.Subset.refl _) fun η r => ?_
  rw [List.map_map, Function.comp_def, List.map_congr_left fun s m => (w s m).2, ← sumOn_listSum]
  refine sumOn_congr r fun ξ k _ => ?_
  rw [← h.sum k, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun s m => (c s m).2.trans (ind_congr fun z => opened_false.trans ⟨fun l w i μ j => ?_, fun l w i μ j => ?_⟩))
  · obtain ⟨i, big⟩ := List.mem_filter.1 i
    by_cases y : { w with masks := [] } ∈ vars.V s; swap; · exact l w (List.mem_filter.2 ⟨mem_lacks.2 ⟨List.mem_append_left _ i, y⟩, big⟩) μ j
    have q : a.Shares _ μ := h.1.bounds.1 ⟨w, (List.mem_filter.1 i).1, rfl, j⟩
    exact by_contra fun off => z ((q.2 s m y).closed (h.1.terms s m) q.1.1 (by simpa using big) off)
  · obtain ⟨i, big⟩ := List.mem_filter.1 i; exact l w (List.mem_filter.2 ⟨S' (mem_lacks.1 i).1 (List.ne_nil_of_mem j), big⟩) μ j
/-- The same, if the tensor is 0 where it is dead. -/
theorem summed' (h : Val a θ f) (n : A.Nodup) (b : Bare A) (z : ∀ η, InRange η → ∀ v ∈ A, 1 < v.size → ∀ m, a.Shares v m → ¬m.On (η v) → f η = 0) :
    Val (Tensor.summed.V a A) θ (sumOn A f) := (h.summed n b).congr fun η r => sumOn_congr r fun ξ k _ => ind_mul fun o => by
  simp only [Alive, many, among, List.mem_filter, not_forall, decide_eq_true_eq] at o
  obtain ⟨w, ⟨⟨i, j⟩, big⟩, m, l, off⟩ := o; exact z ξ k _ j big m (h.1.bounds.1 ⟨w, i, rfl, l⟩) off
/-- So it is if all terms have the variable. -/
theorem dead (h : Val a θ f) (r : InRange η) (z : v.copy = 0) (big : 1 < v.size) (all : ∀ s ∈ a.terms, Marks s.factors v m) (off : ¬m.On (η v)) : f η = 0 := by
  rw [← h.sum r]; exact List.sum_eq_zero (List.forall_mem_map.2 fun s k => (all s k).closed (h.1.terms s k) z big off)
theorem rename (h : Val a θ f) (x : Bare A) (y : Bare B) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) :
    Val (Tensor.rename.V a A B) θ fun η => f (η ∘ newName A B) := by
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
  · rw [List.map_map, ← h.sum (η := η ∘ newName A B) (r.newName s)]
    exact congrArg _ (List.map_congr_left fun s m => (w s m).2)
theorem run (h : t.Fair) (w : first + n ≤ t.table.width) :
    Val (t.run first n) θ fun η => ind (t.live η) * ∑ k ∈ range n, 2 ^ k * t.at θ η (first + k) := by
  refine (val_form h.axes h.masks ⟨by simp, fun p => by split <;> simp⟩).congr fun η _ => congrArg _ ?_
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le w
  rw [e, sum_range_add, sum_range_add, sum_eq_zero fun p k => by simp [(mem_range.1 k).not_ge], sum_eq_zero (s := range m) fun p k => by simp]
  simp only [Rat.cast_zero, zero_add, add_zero]
  refine sum_congr rfl fun k l => ?_
  have l := mem_range.1 l
  have : (List.range' first n).idxOf (first + k) = k := by
    have := (List.nodup_range' (s := first) (n := n)).idxOf_getElem k (by simpa); rwa [List.getElem_range', one_mul] at this
  rw [if_pos (by simpa), this, show (2 ^ k : ℚ) = (2 ^ k : ℕ) by simp, Rat.cast_natCast]; simp
end Val

/-! ## Which masks a tensor bears -/
theorem bears_add (h : a.Fair) (h' : b.Fair) : (a + b).Bears v m ↔ a.Bears v m ∨ b.Bears v m := by
  have F {a : Tensor.V} {t φ} (h : a.Fair) (x : Tensor.form?.V a = some (t, φ)) := (Val.self (θ := 0) h).of_form x
  obtain ⟨c, d, x, y, e⟩ | ⟨t, φ, c, ⟨x, y⟩ | ⟨x, y⟩, e⟩ | ⟨c, y, e⟩ | ⟨t, φ, u, ψ, x, y, z, w, e⟩ | e := add_cases a b <;> rw [e]
  · simp [bears_number x, bears_number y, bears_number number?_number]
  · simp [bears_number y, bears_form (F h x).1.1, (F h x).2.2.1]
  · simp [bears_number y, bears_form (F h' x).1.1, (F h' x).2.2.1]
  · exact bears_append.trans or_comm
  · rw [bears_form (F h x).1.1, (F h x).2.2.1, (F h' y).2.2.1, Grid.sized.V, Grid.sized.V, ← axes_of_form x, ← axes_of_form y, z, w.2, or_self]
  · exact bears_append
theorem bears_united (h : a.Fair) {y z} : (a.Shares v m → (united y z a).Bears v m) ∧ ((united y z a).Bears v m → a.Bears v m) ∧
    (a.terms ≠ [] → (united y z a).terms ≠ []) ∧ (Tensor.reads.V y = [] ∨ Tensor.reads.V z = [] → united y z a = a) := by
  unfold united; split
  · have := (bears_named (a := a) (v := v) (m := m) (name := "sum") (stored := false) (id := 0) (tag := ⟨none, 0⟩) (h.bare.symm ▸ h.axes)).trans (h.bounds (all := false))
    exact ⟨this.2, fun k => (this.1 k).1, fun _ => nofun, by tauto⟩
  · exact ⟨And.left, id, id, fun _ => rfl⟩
theorem bears_product (h : a.Fair) (h' : b.Fair) : ((a * b).Bears v m → a.Bears v m ∨ b.Bears v m) ∧
    (b.terms ≠ [] → (united a b a).Bears v m → (a * b).Bears v m) ∧ (a.terms ≠ [] → (united a b b).Bears v m → (a * b).Bears v m) := by
  have F {a : Tensor.V} {t φ} (h : a.Fair) (x : Tensor.form?.V a = some (t, φ)) := (Val.self (θ := 0) h).of_form x
  have p := bears_united (v := v) (m := m) h (y := a) (z := b); have q := bears_united (v := v) (m := m) h' (y := a) (z := b)
  obtain ⟨t, φ, c, ⟨x, y⟩ | ⟨x, y⟩, e⟩ | e := mul_cases a b <;> rw [e]
  · rw [bears_form (F h x).1.1, ← (F h x).2.2.1]; exact ⟨.inl, fun _ => p.2.1, fun _ k => (bears_number y (q.2.1 k)).elim⟩
  · rw [bears_form (F h' x).1.1, ← (F h' x).2.2.1]; exact ⟨.inr, fun _ k => (bears_number y (p.2.1 k)).elim, fun _ => q.2.1⟩
  obtain ⟨k, e⟩ := (Val.self (θ := 0) h').united a b
  have w s s' i := marks_times (s := s) (v := v) (m := m) (e ▸ k.1.within s' i) h'.axes.2.1
  refine ⟨fun ⟨z, _, i, j⟩ => ?_, fun n ⟨z, s, i, j⟩ => ?_, fun n ⟨z, s', i', j⟩ => ?_⟩
  · obtain ⟨s, o, i'⟩ := List.mem_flatMap.1 i; obtain ⟨s', l, rfl⟩ := List.mem_map.1 i'
    exact ((w s s' l z).1 j).imp (p.2.1 ⟨z, s, o, ·⟩) (q.2.1 ⟨z, s', l, ·⟩)
  · obtain ⟨s', i'⟩ := List.exists_mem_of_ne_nil _ (q.2.2.1 n)
    exact ⟨z, _, List.mem_flatMap.2 ⟨s, i, List.mem_map_of_mem i'⟩, (w s s' i' z).2 (.inl j)⟩
  · obtain ⟨s, i⟩ := List.exists_mem_of_ne_nil _ (p.2.2.1 n)
    exact ⟨z, _, List.mem_flatMap.2 ⟨s, i, List.mem_map_of_mem i'⟩, (w s s' i' z).2 (.inr j)⟩
theorem bears_mul (h : a.Fair) (h' : b.Fair) (k : (a * b).Bears v m) : a.Bears v m ∨ b.Bears v m := (bears_product h h').1 k
theorem Tensor.V.Shares.mul (k : a.Shares v m) (h : a.Fair) (h' : b.Fair) (n : b.terms ≠ []) : (a * b).Bears v m ∧ (b * a).Bears v m :=
  ⟨(bears_product h h').2.1 n ((bears_united h).1 k), (bears_product h' h).2.2 n ((bears_united h).1 k)⟩
theorem Tensor.V.Bears.mul (k : a.Bears v m) (h : a.Fair) (h' : b.Fair) (n : b.terms ≠ []) (r : Tensor.reads.V a = [] ∨ Tensor.reads.V b = []) :
    (a * b).Bears v m ∧ (b * a).Bears v m := ⟨(bears_product h h').2.1 n (((bears_united (v := v) (m := m) h).2.2.2 r).symm ▸ k),
  (bears_product h' h).2.2 n (((bears_united (v := v) (m := m) h).2.2.2 r.symm).symm ▸ k)⟩
theorem bears_neg (h : a.Fair) : (-a).Bears v m ↔ a.Bears v m := have n := (Val.number (θ := 0) (c := -1) (by simp)).1
  ⟨fun k => (bears_mul h n k).resolve_right (bears_number number?_number), fun k => (k.mul h n (by simp [Tensor.number.V]) (.inr rfl)).1⟩
theorem bears_sub (h : a.Fair) (h' : b.Fair) : (a - b).Bears v m ↔ a.Bears v m ∨ b.Bears v m :=
  (bears_add h (Val.self (θ := 0) h').neg.1).trans (or_congr_right (bears_neg h'))
theorem bears_scaled {c} : (Tensor.scaled.V c a).Bears v m ↔ c ≠ 0 ∧ a.Bears v m := by
  by_cases e : c = 0 <;> simp [Tensor.scaled.V, Tensor.V.Bears, e]
theorem bears_summed (b : Bare A) : (Tensor.summed.V a A).Bears v m ↔ a.Bears v m ∧ v ∉ A := by
  simp only [Tensor.summed.V, b.unmasked.bare, Tensor.V.Bears, List.mem_map, exists_exists_and_eq_and]
  simp only [and_assoc, ← exists_and_right]
  refine and_congr_right fun z => exists_congr fun s => and_congr_right fun _ => ⟨fun k => ?_, fun ⟨k, n⟩ => ?_⟩ <;> have p := unused_pos (t := s)
  · obtain ⟨w, rfl, q⟩ := marks_renamed k
    have n : w ∉ A := fun i => by simp [i] at z; omega
    rw [if_neg n]; refine ⟨(confined_marks.1 q).resolve_right fun ⟨u, i, j⟩ => ?_, n⟩
    rw [zip_bare] at i; obtain ⟨_, o, ⟨⟩⟩ := List.mem_map.1 i
    exact (List.mem_append.1 (mem_lacks.1 o).1).elim (fun i => n (by simpa using (List.mem_filter.1 i).2)) fun i => by simp [(b _ (mem_remove.1 i).1).2] at j
  · simpa [n] using Marks.renamed (t := spread.V s _) (σ := fun v => if v ∈ A then { v with copy := unused.V s } else v) (confined_marks.2 (.inl k)) fun w _ e => by
      simp only [n, if_false] at e; split at e; exacts [by have := congrArg Axis.copy e; simp at this; omega, e]
theorem bears_rename (x : Bare A) (y : Bare B) (k : (Tensor.rename.V a A B).Bears v m) : ∃ w, newName A B w = v ∧ a.Bears w m := by
  simp only [Tensor.rename.V, x.unmasked.bare, y.unmasked.bare] at k
  obtain ⟨z, _, i, k⟩ := k; obtain ⟨s, j, rfl⟩ := List.mem_map.1 i; obtain ⟨w, e, k⟩ := marks_renamed k
  exact ⟨w, e, (newName_cases A B w).elim (fun q => (q.symm.trans e).symm ▸ z) fun q => (x w (List.of_mem_zip q).1).1, s, j, k⟩
theorem lit_add (h : a.Fair) (h' : b.Fair) : (a + b).Lit η ↔ a.Lit η ∧ b.Lit η := by simp only [Tensor.V.Lit, bears_add h h', or_imp, forall_and]
theorem lit_sub (h : a.Fair) (h' : b.Fair) : (a - b).Lit η ↔ a.Lit η ∧ b.Lit η := by simp only [Tensor.V.Lit, bears_sub h h', or_imp, forall_and]
theorem Tensor.V.Lit.counts (l : b.Lit η) (h : b.Fair) : a.Counts b η := fun _ _ k => (h.form_lit k).1 l
theorem Tensor.V.Lit.stays (l : a.Lit η) (h : a.Fair) {y z} : a.Stays y z η := fun _ => (l.alive h).many
theorem mul_zero_of (h : a.Fair) (h' : b.Fair) (r : InRange η) (z : a.val θ η = 0 ∨ b.val θ η = 0) : (a * b).val θ η = 0 := by
  rw [((Val.self h).mul (.self h')).2 η r]; rcases z with z | z <;> simp [z]
theorem add_zero_of (h : a.Fair) (h' : b.Fair) (r : InRange η) (y : a.val θ η = 0) (z : b.val θ η = 0) : (a + b).val θ η = 0 := by
  rw [((Val.self h).add (.self h')).2 η r]; simp [y, z]
theorem pow_succ_eq : a ^ (n + 1) = a ^ n * a := by simp only [HPow.hPow, List.replicate_succ', List.foldl_append]; rfl
namespace HasOn
theorem self (h : a.Fair) : HasOn a.Lit a θ (a.val θ) := ⟨h, fun _ _ l => ⟨l, rfl⟩⟩
theorem form (h : t.Fair) {coef : ℕ → ℚ} {c : ℚ} (d : (c.den : 𝔽) ≠ 0 ∧ ∀ p, ((coef p).den : 𝔽) ≠ 0) :
    HasOn t.live (Grid.form.V t coef c) θ fun η => c + ∑ p ∈ range t.table.width, coef p * t.at θ η p := have k := val_form (θ := θ) h.axes h.masks d
  k.on fun _ _ l => ⟨(k.1.form_lit form?_form).2 l, by rw [ind_pos l, one_mul]⟩
theorem run (h : t.Fair) (w : first + n ≤ t.table.width) : HasOn t.live (t.run first n) θ fun η => ∑ k ∈ range n, 2 ^ k * t.at θ η (first + k) :=
  have k := Val.run (θ := θ) h w; k.on fun _ _ l => ⟨(k.1.form_lit form?_form).2 l, by rw [ind_pos l, one_mul]⟩
theorem named (h : HasOn P a θ f) (p : Proper (bare A)) (u : Fitted A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ bare A)
    (l : ∀ η, InRange η → P η → Alive A η) {name} : HasOn P (Tensor.named.V a name A false) θ f :=
  ((Val.self h.1).named p u s).on fun η r q => ⟨fun v m k => alive_iff.1 (l η r q) v m ((bears_named p).1 k), by rw [ind_pos (l η r q).many, one_mul, (h.2 η r q).2]⟩
theorem named' (h : HasOn P a θ f) {name all} : HasOn P (Tensor.named.V a name (Tensor.sized.V a all) false) θ f :=
  h.named (h.1.bare.symm ▸ h.1.axes) h.1.fitted (fun _ m _ => h.1.bare.symm ▸ m) fun η r q => (h.2 η r q).1.alive h.1
theorem add (h : HasOn P a θ f) (h' : HasOn P b θ g) : HasOn P (a + b) θ fun η => f η + g η :=
  ((Val.self h.1).add (.self h'.1)).on fun η r p => let ⟨x, y⟩ := h.2 η r p; let ⟨z, w⟩ := h'.2 η r p
    ⟨(lit_add h.1 h'.1).2 ⟨x, z⟩, by rw [ind_pos (x.counts h.1), ind_pos (z.counts h'.1), y, w, one_mul, one_mul]⟩
theorem mul (h : HasOn P a θ f) (h' : HasOn P b θ g) : HasOn P (a * b) θ fun η => f η * g η :=
  ((Val.self h.1).mul (.self h'.1)).on fun η r p => let ⟨x, y⟩ := h.2 η r p; let ⟨z, w⟩ := h'.2 η r p
    ⟨fun v m k => (bears_mul h.1 h'.1 k).elim (x v m) (z v m), by rw [ind_pos (x.stays h.1), ind_pos (z.stays h'.1), y, w, one_mul, one_mul]⟩
theorem neg (h : HasOn P a θ f) : HasOn P (-a) θ fun η => -f η :=
  (Val.self h.1).neg.on fun η r p => (h.2 η r p).imp (fun l v m k => l v m ((bears_neg h.1).1 k)) (congrArg _)
theorem sub (h : HasOn P a θ f) (h' : HasOn P b θ g) : HasOn P (a - b) θ fun η => f η - g η := (h.add h'.neg).congr fun _ _ _ => (sub_eq_add_neg ..).symm
theorem scaled {c : ℚ} (h : HasOn P a θ f) (d : (c.den : 𝔽) ≠ 0) : HasOn P (Tensor.scaled.V c a) θ fun η => c * f η :=
  ((Val.self h.1).scaled d).on fun η r p => (h.2 η r p).imp (fun l v m k => l v m (bears_scaled.1 k).2) (congrArg _)
theorem div (h : HasOn P a θ f) (z : (n : 𝔽) ≠ 0) : HasOn P (a / n) θ fun η => f η / n :=
  ((Val.self h.1).div z).on fun η r p => (h.2 η r p).imp (fun l v m k => l v m (bears_scaled.1 k).2) (congrArg (· / _))
theorem rename (h : HasOn P a θ f) (x : Bare A) (y : Bare B) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) :
    HasOn (fun η => P (η ∘ newName A B)) (Tensor.rename.V a A B) θ fun η => f (η ∘ newName A B) :=
  ((Val.self h.1).rename x y s).on fun η r p => (h.2 _ (r.newName s) p).imp_left fun l v m k => let ⟨w, e, k⟩ := bears_rename x y k; e ▸ l w m k
/-- Entries along A at which P fails are 0. -/
theorem summed (h : HasOn P a θ f) (n : A.Nodup) (b : Bare A) (lit : ∀ η, InRange η → Q η → ∀ v ∉ A, ∀ m, a.Bears v m → m.On (η v))
    (dead : ∀ η ξ, Q η → InRange ξ → (∀ v ∉ A, ξ v = η v) → ¬P ξ → a.val θ ξ = 0) :
    HasOn Q (Tensor.summed.V a A) θ (sumOn A fun η => ind (P η) * f η) :=
  ((Val.self h.1).summed n b).on fun η r q => ⟨fun v m k => let k := (bears_summed b).1 k; lit η r q v k.2 m k.1, sumOn_congr r fun ξ s e => by
    by_cases p : P ξ
    · rw [ind_pos p, ind_pos (((h.2 ξ s p).1.alive h.1).sub (B := among _ A) (List.filter_subset_self _)).many, (h.2 ξ s p).2]
    · rw [ind_neg p, dead η ξ q s e p, zero_mul, mul_zero]⟩
/-- One live entry along A shows that the other masks are 1. -/
theorem lit_off (h : HasOn P a θ f) (r : InRange ξ) (p : P ξ) (e : ∀ v ∉ A, ξ v = η v) : ∀ v ∉ A, ∀ m, a.Bears v m → m.On (η v) :=
  fun v n m k => e v n ▸ (h.2 ξ r p).1 v m k
theorem has (h : HasOn (fun _ => True) a θ f) (p : ∀ v m, ¬a.Bears v m) : Has a θ f := ⟨⟨h.1, p⟩, fun η r => (h.2 η r trivial).2⟩
end HasOn
namespace Has
theorem self (h : a.Good) : Has a θ (a.val θ) := ⟨h, fun _ _ => rfl⟩
theorem «sum» (h : Has a θ f) (r : InRange η) : (a.terms.map (·.closed θ η)).sum = f η := h.val.sum r
theorem sumVal (h : Has a θ f) (p : Bare A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A) (r : InRange η) : sumVal θ A a.terms η = f η := h.val.sumVal p s r
theorem number {c : ℚ} (h : (c.den : 𝔽) ≠ 0) : Has (Tensor.number.V c) θ fun _ => c := (Val.number h).has fun _ _ => bears_number number?_number
theorem form (h : t.Good) {coef : ℕ → ℚ} {c : ℚ} (d : (c.den : 𝔽) ≠ 0 ∧ ∀ p, ((coef p).den : 𝔽) ≠ 0) :
    Has (Grid.form.V t coef c) θ fun η => c + ∑ p ∈ range t.table.width, coef p * t.at θ η p := has_form h.axes h.masks d
theorem named (h : Has a θ f) (p : Proper A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A) {name} : Has (Tensor.named.V a name A false) θ f :=
  has_named h p s (fun z => absurd rfl z) fun _ => ⟨rfl, rfl⟩
theorem add (h : Has a θ f) (h' : Has b θ g) : Has (a + b) θ fun η => f η + g η :=
  (h.on.add h'.on).has fun v m k => ((bears_add h.1.1 h'.1.1).1 k).elim (h.1.plain v m) (h'.1.plain v m)
theorem mul (h : Has a θ f) (h' : Has b θ g) : Has (a * b) θ fun η => f η * g η :=
  (h.on.mul h'.on).has fun v m k => (bears_mul h.1.1 h'.1.1 k).elim (h.1.plain v m) (h'.1.plain v m)
theorem scaled {c : ℚ} (h : Has a θ f) (d : (c.den : 𝔽) ≠ 0) : Has (Tensor.scaled.V c a) θ fun η => c * f η :=
  (h.val.scaled d).has fun v m k => h.1.plain v m (bears_scaled.1 k).2
theorem natCast : Has (n : Tensor.V) θ fun _ => n := (number (by simp)).congr (by simp)
theorem intCast {z : ℤ} : Has (z : Tensor.V) θ fun _ => z := (number (by simp)).congr (by simp)
theorem ofNat : Has (OfNat.ofNat n) θ fun _ => n := natCast
theorem neg (h : Has a θ f) : Has (-a) θ fun η => -f η := (h.mul (number (by simp))).congr (by simp)
theorem sub (h : Has a θ f) (h' : Has b θ g) : Has (a - b) θ fun η => f η - g η := (h.add h'.neg).congr fun _ _ => (sub_eq_add_neg ..).symm
theorem pow (h : Has a θ f) : Has (a ^ n) θ fun η => f η ^ n := by
  induction n with
  | zero => exact (ofNat (n := 1)).congr (by simp)
  | succ n ih => rw [pow_succ_eq]; exact (ih.mul h).congr fun _ _ => (pow_succ ..).symm
theorem div (h : Has a θ f) (z : (n : 𝔽) ≠ 0) : Has (a / n) θ fun η => f η / n := (h.val.div z).has fun v m k => h.1.plain v m (bears_scaled.1 k).2
theorem summed (h : Has a θ f) (n : A.Nodup) (b : Bare A) : Has (Tensor.summed.V a A) θ (sumOn A f) :=
  (h.val.summed' n b fun _ _ v _ _ m k => (h.1.plain v m k.1).elim).has fun v m k => h.1.plain v m ((bears_summed b).1 k).1
theorem rename (h : Has a θ f) (x : Bare A) (y : Bare B) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) :
    Has (Tensor.rename.V a A B) θ fun η => f (η ∘ newName A B) :=
  (h.val.rename x y s).has fun _ m k => let ⟨w, _, k⟩ := bears_rename x y k; h.1.plain w m k
theorem run (h : t.Good) (w : first + n ≤ t.table.width) : Has (t.run first n) θ fun η => ∑ k ∈ range n, 2 ^ k * t.at θ η (first + k) :=
  ⟨(form (θ := θ) h ⟨by simp, fun p => by split <;> simp⟩).1, fun η r => ((HasOn.run h.fair w).2 η r h.live).2⟩
end Has
theorem HasOn.pow (h : HasOn P a θ f) : HasOn P (a ^ n) θ fun η => f η ^ n := by
  induction n with
  | zero => exact ((Has.ofNat (n := 1)).congr (by simp)).on
  | succ n ih => rw [pow_succ_eq]; exact (ih.mul h).congr fun _ _ _ => (pow_succ ..).symm
theorem val_of_form' {φ} (h : t.Fair) (G : a.Fair) (k : Tensor.form?.V (Grid.form.V t 0 0 + a) = some (u, φ)) (r : InRange η) (l : t.live η) :
    a.val θ η = φ.const + ∑ p ∈ range t.table.width, φ.coef p * t.at θ η p := by
  have n := number?_form (form?_form (t := t) (coef := 0) (c := 0))
  obtain rfl : u = t := by
    obtain ⟨c, d, x, -⟩ | ⟨t, φ, c, ⟨x, -⟩ | ⟨-, x⟩, e⟩ | ⟨c, x, -⟩ | ⟨t, φ, u, ψ, x, -, -, -, e⟩ | e := add_cases (Grid.form.V t 0 0) a
    any_goals (rw [n] at x; cases x)
    iterate 2 (rw [e, form?_form] at k; rw [form?_form] at x; cases k; cases x; rfl)
    obtain ⟨y, l, e'⟩ := form?_some k
    have := (List.cons.inj (congrArg Tensor.V.terms (e.symm.trans e'))).1
    obtain rfl := (Prod.mk.inj (List.cons.inj (TermOf.mk.inj this).2).1).1; cases l; rfl
  simpa [Tensor.V.Counts, form?_form, l] using (((val_form h.axes h.masks (coef := 0) (c := 0) (by simp)).add (.self G)).of_form k).2.2.2 η r
theorem val_of_form {φ} (h : t.Good) (G : a.Good) (k : Tensor.form?.V (Grid.form.V t 0 0 + a) = some (u, φ)) (r : InRange η) :
    a.val θ η = φ.const + ∑ p ∈ range t.table.width, φ.coef p * t.at θ η p := val_of_form' h.fair G.1 k r h.live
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
end Readable
