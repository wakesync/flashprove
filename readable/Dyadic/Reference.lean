-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What prescribed tables have to be, given the weights and the hashed tables (spec/SECURITY.md, section 4.5). -/
import Dyadic.Planned
import Dyadic.SiteForms
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct.Dy
open KL KL.Spec List Readable.Bfloat Bfloat Function
variable [Setting]
section
variable (all : List Site.V) (y : Ruled.V) (θ : Tabs F)
def Settles (strict : Bool) (η : Place) : Prop :=
  y.At θ false η ∧ ∀ x ∈ Site.on.V all y.toGrid, if strict then x.Strict θ η else x.Loose θ η
def Column (strict : Bool) (is : List ℕ) (c : ℕ → F) : Prop := ∃ T η, InRange η ∧ (Grid.axes.V y.toGrid).map η = is ∧
  Settles all y (update θ y.id T) strict η ∧ c = y.toGrid.at (update θ y.id T) η
/-- At each entry the strict setting, or else a loose one, or else 0. -/
def setting : List ℕ → F := y.toGrid.fill fun η k c => let is := (Grid.axes.V y.toGrid).map η
  ∃ h : ∃ c, Column all y θ (∃ c, Column all y θ true is c) is c, c = h.choose k
def settledTo (ys : List Ruled.V) : ℕ → Tabs F
  | 0 => θ
  | k + 1 => update (settledTo ys k) k ((ys.find? fun y => y.id = k ∧ !y.hashed).elim (θ k) (setting all · (settledTo ys k)))
/-- **The reference**: θ with the settings of the prescribed tables, the oldest first. -/
def reference (ys : List Ruled.V) : Tabs F := fun i => settledTo all θ ys (i + 1) i
end
variable [Bfloat] {all : List Site.V} {ys : List Ruled.V} {y : Ruled.V} {θ θ' : Tabs F} {η ξ : Place} {i first : ℕ} {a : Tensor.V} {honest : Bool}
theorem Bit.whole {c : F} (h : Bit c) : ∃ z : ℤ, c = z := h.elim (⟨0, by simp [·]⟩) (⟨1, by simp [·]⟩)
theorem Tame.whole (h : Tame θ) (t : Grid.V) (η) : t.Whole θ η := fun _ _ => (h _ _ rfl).whole
theorem settled_eq {k} : settledTo all θ ys k i = if i < k then reference all θ ys i else θ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases e : i = k; · subst e; simp [reference]
    rw [settledTo, update_of_ne e, ih]; exact if_congr (by omega) rfl rfl
theorem reference_off (h : ∀ y ∈ ys, y.id = i → y.hashed) : reference all θ ys i = θ i := by
  rw [reference, settledTo, update_self, find?_eq_none.2 (by simpa using h)]; rfl
theorem setting_bit (l) : Bit (setting all y θ l) := by
  unfold setting Grid.V.fill; split; swap; · exact .inl rfl
  rename_i h; obtain ⟨_, -, k, lt, -, u, e⟩ := h.choose_spec; obtain ⟨T, ξ, -, -, s, c⟩ := u.choose_spec
  rw [e, c]; exact s.1.bits k lt
theorem Tame.reference (h : Tame θ) : Tame (reference all θ ys) := fun i l e => by
  rw [Dy.reference, settledTo, update_self]; cases ys.find? _; exacts [h i l e, setting_bit l]
theorem Akin.refl : Akin all θ θ := ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
theorem Bfloat.Site.V.Laid.output {x : Site.V} (h : x.Laid) : ∀ a ∈ x.outputs, ∃ f, x.Reads a f := by
  simpa [Site.V.outputs] using And.intro ⟨_, h.value⟩ (And.intro ⟨_, h.highest⟩ ⟨_, h.masked⟩)
theorem Akin.update (h : Akin all θ θ') (G : ∀ x ∈ all, x.Good) (T) : Akin all (update θ i T) (update θ' i T) := by
  refine ⟨fun j u => by simp only [update_apply, h.1 j u], fun x m a k η r => ?_⟩
  obtain ⟨_, g, e, -⟩ := (G x m).output a k
  by_cases c : x.id = i; · exact g.val_reads fun j u => by simp [e j u, c]
  have (θ : Tabs F) : (a : Tensor.V).val (Function.update θ i T) η = (a : Tensor.V).val θ η := g.val_reads fun j u => by simp [e j u, c]
  rw [this, this, h.2 x m a k η r]
theorem sumVal_factors {ts A} (r : InRange η) (h : ∀ t ∈ ts, ∀ f ∈ t.factors, ∀ ξ, InRange ξ → (∀ v ∈ A, ξ v = η v) →
    f.1.val θ (f.2.map ξ) = f.1.val θ' (f.2.map ξ)) : sumVal θ A ts η = sumVal θ' A ts η := by
  rw [sumVal_eq, sumVal_eq]; refine congrArg _ (map_congr_left fun t m => ?_)
  rw [val_eq, val_eq]; refine sumOn_congr r fun ξ s u => ?_
  rw [prodVal_eq, prodVal_eq, map_congr_left fun f k => h t m f k ξ s fun v p => u v (by simp [removeAll, p])]
theorem Akin.terms (h : Akin all θ θ') (G : ∀ x ∈ all, x.Good) {n ts A} (g : ∀ t ∈ ts, t.Good) (b : blind.V all n ts) (r : InRange η) :
    sumVal θ A ts η = sumVal θ' A ts η := by
  induction n generalizing ts A η with
  | zero => cases b
  | succ n ih =>
    refine sumVal_factors r fun t m f k ξ s _ => ?_
    have G₁ := (g t m).atoms f k; obtain ⟨F₁, G₂⟩ := Atom.V.good_iff.1 G₁
    obtain ⟨ζ, z, e⟩ := exists_place F₁.nodup (is := f.2.map ξ) (by
      have p : ∀ n ∈ sizes f.2, 0 < n := ((g t m).vars f k).1 ▸ forall_mem_map.2 fun v u => (F₁.axes v u).1
      rw [← ((g t m).vars f k).1, sizes, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]
      exact fun v u => s v (p _ (mem_map_of_mem u)))
    rw [e]; simp only [blind.V, all_eq_true, Bool.or_eq_true, any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at b
    obtain (c | ⟨x, u, o, p, q⟩) | ⟨c, d⟩ := b t m f k
    · exact congrFun (F₁.reads _ _ fun i p => h.1 i fun x u e => (c x u).resolve_right (· (e ▸ p :))) _
    · obtain ⟨_, w, -⟩ := (G x u).output o p; have w := (good_atom.1 w).1
      rw [← (w.alike G₁ q).2, ← (w.alike G₁ q).2, ← (w.alike (θ := θ) G₁ q).1, ← val_atom, ← val_atom, h.2 x u o p ζ z]
    · rw [atom_val_eq, atom_val_eq, sumVal_at, sumVal_at, ih G₂ d z]; unfold Atom.V.named at c
      generalize f.1.kind = K at c ⊢; cases K <;> first | rfl | cases c
theorem Akin.blind (h : Akin all θ θ') (G : ∀ x ∈ all, x.Good) (g : a.Good) {n} (b : blind.V all n a.terms) (r : InRange η) :
    a.val θ η = a.val θ' η := h.terms G g.terms b r
theorem mem_on {x t} : x ∈ Site.on.V all t ↔ x ∈ all ∧ x.id = t.table.id := by simp [Site.on.V, mem_sortBy]
namespace Bfloat.Site.V
variable {x : Site.V} (G : x.Good)
theorem frame (h : Site.liesIn.V x y) : (∀ θ η, x.table.at θ η = y.toGrid.at θ η) ∧ x.table.table.width = y.toGrid.table.width ∧
    Grid.axes.V x.table = Grid.axes.V y.toGrid ∧ x.hashed = y.hashed := by
  obtain ⟨e, u, -⟩ := of_decide_eq_true h
  refine ⟨fun _ _ => (at_frame e).1, (at_frame (θ := 0) (η := 0) e).2.1, ?_, u⟩
  simp only [Grid.frame.V, Prod.mk.injEq, cons.injEq] at e; simp only [Grid.axes.V, Grid.place.V, e]
include G
theorem Good.sums : ∀ a ∈ x.sums, a.Good := forall_mem_cons.2 ⟨G.S.1, fun a m => G.mask a (Option.mem_toList.1 m)⟩
theorem Good.alike (e : ∀ k < x.table.table.width, x.table.at θ η k = x.table.at θ' ξ k) : Bf16.Alike (x.bits θ η) (x.bits θ' ξ) 0 x.entry.width :=
  fun k _ u => by have := G.table.2.2; rw [bits, bits, e _ (by omega)]
variable (r : InRange η) (s : InRange ξ) (w : x.table.Whole θ η) (w' : x.table.Whole θ' ξ)
include r s w w'
theorem Good.shared (e : let c := x.entry.cell; ∀ f ∈ [c.E1, c.E2, c.size, c.rate, c.highest, c.masked, c.F2], f.val (x.bits θ' ξ) = f.val (x.bits θ η)) :
    ∀ a ∈ x.outputs, (a : Tensor.V).val θ η = (a : Tensor.V).val θ' ξ := by
  have k {a f} (h : x.Reads a f) (e : f (x.bits θ' ξ) = f (x.bits θ η)) : a.val θ η = a.val θ' ξ :=
    Dya.rat_inj ((h.2.2.2 θ η r w).trans (e.symm.trans (h.2.2.2 θ' ξ s w').symm))
  simp only [forall_mem_cons] at e
  simpa [outputs] using And.intro (k G.value (by simp [Bf16.Entry.part, lookup, Bf16.Entry.squared, Bf16.Entry.value, Bf16.Entry.scale, e]))
    (And.intro (k G.highest (by simp [e])) (k G.masked (by simp [e])))
variable (e : ∀ k < x.table.table.width, x.table.at θ η k = x.table.at θ' ξ k)
include e
theorem Good.same : ∀ a ∈ x.outputs, (a : Tensor.V).val θ η = (a : Tensor.V).val θ' ξ :=
  G.shared r s w w' fun f m => Bf16.Entry.forms_congr G.entry (G.alike e) f (by revert f; simp [Bf16.Entry.forms])
variable (u : ∀ a ∈ x.sums, a.val θ η = a.val θ' ξ)
include u
theorem Good.masks (h : x.Masked θ η) : x.Masked θ' ξ := fun a m => by
  rw [← G.same r s w w' e _ (by simp [outputs]), h a m, u a (.tail _ (Option.mem_toList.2 m))]
theorem Good.settles {b : Bool} (h : if b then x.Strict θ η else x.Loose θ η) : if b then x.Strict θ' ξ else x.Loose θ' ξ := by
  have v : x.S.rat θ η = x.S.rat θ' ξ := congrArg _ (u _ (.head _))
  cases b <;> exact ⟨v ▸ h.1.congr G.entry (G.alike e), G.masks r s w w' e u h.2⟩
theorem Good.at (h : x.At θ honest η) : x.At θ' honest ξ := by
  have v : x.S.rat θ η = x.S.rat θ' ξ := congrArg _ (u _ (.head _)); have k := Bf16.Entry.values_congr G.entry (G.alike e)
  refine ⟨by rw [G.psi.2.2 _ _ s w', k.2.1, ← v, ← G.psi.2.2 _ _ r w]; exact h.1, G.masks r s w w' e u h.2.1, fun c => v ▸ ?_⟩
  exact ⟨k.2.1 ▸ (h.2.2 c).1, k.2.2.1 ▸ (h.2.2 c).2.1, fun d => ((h.2.2 c).2.2 d).congr G.entry (G.alike e)⟩
end Bfloat.Site.V
theorem Ruled.V.At.move {b} (h : y.At θ honest η) (n : y.rules = []) (e : ∀ k < y.toGrid.table.width, y.toGrid.at θ η k = y.toGrid.at θ' ξ k) :
    y.At θ' b ξ := ⟨fun k u => e k u ▸ h.bits k u, fun q m => ruleAt_congr q e ▸ h.entries q m, by simp [n]⟩
theorem Settles.loose {b} (h : Settles all y θ b η) : Settles all y θ false η :=
  ⟨h.1, fun x m => by have := h.2 x m; cases b; exacts [this, ⟨this.1.toLoose, this.2⟩]⟩
/-- θ and θ' agree on all that the sums on y read beside y. -/
def Agree (all : List Site.V) (y : Ruled.V) (θ θ' : Tabs F) : Prop := ∀ x ∈ Site.on.V all y.toGrid, ∀ i ∈ x.reads, i ≠ y.id → θ i = θ' i
theorem Agree.update (h : Agree all y θ θ') {T T'} : Agree all y (update θ y.id T) (update θ' y.id T') :=
  fun x m i k n => by rw [update_of_ne n, update_of_ne n, h x m i k n]
theorem exists_run {ws : List ℕ} {j n} (h : j < n + ws.sum) (g : n ≤ j) : ∃ q ∈ (starts ws n).zip ws, q.1 ≤ j ∧ j < q.1 + q.2 := by
  induction ws generalizing n with
  | nil => simp at h; omega
  | cons w ws ih =>
    rw [show starts (w :: ws) n = n :: starts ws (n + w) by cases ws <;> simp [starts], zip_cons_cons, exists_mem_cons_iff]
    exact (lt_or_ge j (n + w)).imp (⟨g, ·⟩) (ih (by rwa [add_assoc, ← sum_cons]))
variable (P : Plated first all ys)
include P
namespace Plated
theorem good : ∀ x ∈ all, x.Good := fun x m => (P.sites x m).1
theorem low (h : i < first) : reference all θ ys i = θ i := reference_off fun y m e => absurd (e ▸ (P.tables y m).2.1) h.not_ge
theorem off (h : i ∉ ids (ys.filter (!·.hashed))) : reference all θ ys i = θ i :=
  reference_off fun y m e => by_contra fun c => h (mem_map.2 ⟨y, mem_filter.2 ⟨m, by simpa using c⟩, e⟩)
variable (m : y ∈ ys)
include m
theorem exists_site (h : y.hashed = false) : ∃ x ∈ all, x.id = y.id ∧ x.hashed = false := by
  obtain ⟨-, -, -, l, c | c⟩ := P.tables y m; · simp [h] at c
  obtain ⟨x, u⟩ := exists_mem_of_ne_nil _ (mt map_eq_nil_iff.2 c.1)
  exact ⟨x, (mem_on.1 u).1, (mem_on.1 u).2, (Site.V.frame (l x u)).2.2.2.trans h⟩
theorem whole {b x} (h : y.At θ b η) (u : x ∈ Site.on.V all y.toGrid) : x.table.Whole θ η := fun k lt => by
  have f := Site.V.frame ((P.tables y m).2.2.2.1 x u); rw [f.1]; exact (h.bits k (f.2.1 ▸ lt)).whole
/-- Sums read their table in place. -/
theorem sums {x} (u : x ∈ Site.on.V all y.toGrid) (r : InRange η) (e : Agree all y θ θ') (p : ∀ v ∈ Grid.axes.V y.toGrid, η v = ξ v)
    (v : ∀ z ∈ Site.on.V all y.toGrid, z.first < x.first → (z.value : Tensor.V).val θ η = (z.value : Tensor.V).val θ' ξ) :
    ∀ a ∈ x.sums, a.val θ η = a.val θ' ξ := fun a k => by
  have f z (u : z ∈ _) := (Site.V.frame ((P.tables y m).2.2.2.1 z u)).2.2.1
  obtain ⟨G, -, O, -⟩ := P.sites x (mem_on.1 u).1; have g := G.sums a k
  refine .trans (sumVal_factors r fun t i c j ζ _ q => ?_) (val_congr fun w i => p w (f x u ▸ (O.blind a k).2 i))
  have G₁ := (g.terms t i).atoms c j
  obtain d | ⟨d, s, z, n, id, lt, b⟩ := O.own a k t i c j
  · exact congrFun ((Atom.V.good_iff.1 G₁).1.reads _ _ fun l o => e x u l (mem_flatMap.2 ⟨a, k, mem_reads.2 ⟨t, i, c, j, o⟩⟩)
      fun n => d (((mem_on.1 u).2.trans n.symm).symm ▸ o)) _
  have o := mem_on.2 ⟨n, id.trans (mem_on.1 u).2⟩; have Z := P.good z n; have w := (good_atom.1 Z.value.1).1
  have := v z o lt; rw [val_atom, val_atom, Z.axes _ (.head _), f z o, ← map_congr_left p] at this
  rw [map_congr_left fun w i => q w (s i), d, f x u, ← (w.alike G₁ b).2, ← (w.alike G₁ b).2, this]
theorem move {b} (h : Settles all y θ b η) (r : InRange η) (s : InRange ξ) (e : Agree all y θ θ') (p : ∀ v ∈ Grid.axes.V y.toGrid, η v = ξ v)
    (c : ∀ k < y.toGrid.table.width, y.toGrid.at θ η k = y.toGrid.at θ' ξ k) : Settles all y θ' b ξ := by
  have g := h.1.move (b := false) (P.tables y m).2.2.1 c
  have f z (u : z ∈ Site.on.V all y.toGrid) : ∀ k < z.table.table.width, z.table.at θ η k = z.table.at θ' ξ k := by
    have f := Site.V.frame ((P.tables y m).2.2.2.1 z u); rwa [f.1, f.1, f.2.1]
  exact ⟨g, fun x u => (P.good x (mem_on.1 u).1).settles r s (P.whole m h.1 u) (P.whole m g u) (f x u) (P.sums m u r e p fun z v _ =>
    (P.good z (mem_on.1 v).1).same r s (P.whole m h.1 v) (P.whole m g v) (f z v) _ (.head _)) (h.2 x u)⟩
theorem setting_congr (e : Agree all y θ θ') : setting all y θ = setting all y θ' := by
  have k {θ θ'} (e : Agree all y θ θ') b is c : Column all y θ b is c → Column all y θ' b is c := fun ⟨T, η, r, u, s, v⟩ =>
    have a := at_congr (θ := update θ y.id T) (θ' := update θ' y.id T) (fun _ _ => rfl) (by simp)
    ⟨T, η, r, u, P.move m s r r e.update (fun _ _ => rfl) fun _ _ => congrFun a _, v.trans a⟩
  rw [setting, show Column all y θ = Column all y θ' from funext₃ fun b is c => propext ⟨k e b is c, k (fun x u i p n => (e x u i p n).symm) b is c⟩]; rfl
variable (h : y.hashed = false)
include h
theorem older {z x} (n : z ∈ ys) (c : z.hashed = false) (u : x ∈ Site.on.V all y.toGrid) (k : z.id ∈ x.reads) : z.id ≤ y.id := by
  obtain ⟨w, a, b, d⟩ := P.exists_site n c
  exact b ▸ (((P.sites x (mem_on.1 u).1).2.2.1.older w a (b ▸ k)).resolve_left
    (by simp [(Site.V.frame ((P.tables y m).2.2.2.1 x u)).2.2.2.trans h]) |>.resolve_left (by simp [d])).trans_eq (mem_on.1 u).2
theorem prescribed : reference all θ ys y.id = setting all y (reference all θ ys) := by
  rw [reference, settledTo, update_self]
  cases e : ys.find? _ with
  | none => simpa [h] using find?_eq_none.1 e y m
  | some z =>
    obtain rfl := inj_on_of_nodup_map P.nodup (mem_of_find?_eq_some e) m (by have := find?_some e; exact (of_decide_eq_true this).1)
    refine P.setting_congr m fun x u i p ne => settled_eq.trans (ite_eq_left_iff.2 fun n => (reference_off ?_).symm)
    rintro w a rfl; exact by_contra fun c => by have := P.older m h a (by simpa using c) u p; omega
/-- If there is such a setting, the reference has one. -/
theorem settles {b T} (r : InRange η) (s : Settles all y (update (reference all θ ys) y.id T) b η) : Settles all y (reference all θ ys) b η := by
  generalize e : reference all θ ys = R at s ⊢; have fill := P.prescribed (θ := θ) m h; rw [e] at fill
  have c : Column all y R b _ _ := ⟨T, η, r, rfl, s, rfl⟩
  have x : ∃ c, Column all y R (∃ c, Column all y R true ((Grid.axes.V y.toGrid).map η) c) ((Grid.axes.V y.toGrid).map η) c := by
    by_cases d : ∃ c, Column all y R true ((Grid.axes.V y.toGrid).map η) c; · rwa [decide_eq_true d]
    rw [decide_eq_false d]; exact ⟨_, T, η, r, rfl, s.loose, rfl⟩
  obtain ⟨U, ξ, q, p, t, v⟩ := x.choose_spec
  have := P.move m (θ' := R) t q r (fun _ _ _ _ n => update_of_ne n ..) (map_inj_left.1 p) fun k lt => by
    obtain ⟨ζ, -, u, w⟩ := fill_at (P.tables y m).1.grid fill r lt ⟨x, rfl⟩
    rw [← map_congr_left u] at w; obtain ⟨_, w⟩ := w; rw [w, ← v]
  cases b; exacts [this.loose, by rwa [decide_eq_true ⟨_, c⟩] at this]
/-- **One setting.** -/
theorem one (r : InRange η) (e : Agree all y θ θ') (s : Settles all y θ false η) (s' : Settles all y θ' false η) {x} (u : x ∈ Site.on.V all y.toGrid) :
    (∀ a ∈ x.outputs, (a : Tensor.V).val θ η = (a : Tensor.V).val θ' η) ∧
    (x.Strict θ η → x.Strict θ' η → Bf16.Alike (x.bits θ η) (x.bits θ' η) 0 x.entry.width) := by
  induction k : x.first using Nat.strong_induction_on generalizing x with | _ k' ih =>
  subst k
  have v := P.sums m u r e (fun _ _ => rfl) fun z a b => (ih _ b a rfl).1 _ (.head _)
  obtain ⟨G, n, O, -⟩ := P.sites x (mem_on.1 u).1; have w := P.whole m s.1 u; have w' := P.whole m s'.1 u
  have S : x.S.rat θ η = x.S.rat θ' η := congrArg _ (v _ (.head _)); have a : x.Loose θ η := s.2 x u; have b : x.Loose θ' η := s'.2 x u
  have := a.1.one (Bf16.entries_ok _ n).1 ((show ∀ E ∈ Bf16.entries, E.shape ≠ .fraction by decide) _ n) (S ▸ b.1) (by
    by_cases c : x.entry.shape = .decay
    · obtain ⟨z, d⟩ := Option.isSome_iff_exists.1 (O.mask.2 ⟨c, (Site.V.frame ((P.tables y m).2.2.2.1 x u)).2.2.2.trans h⟩)
      refine Int.cast_injective (α := ℚ) ((G.masked.2.2.2 _ _ r w').symm.trans (.trans (congrArg Dya.rat ?_) (G.masked.2.2.2 _ _ r w)))
      rw [a.2 z d, b.2 z d, v z (.tail _ (Option.mem_toList.2 d))]
    · revert c; unfold Bf16.Entry.cell; cases x.entry.shape <;> simp <;> rfl)
  exact ⟨G.shared r r w w' this.1, fun c d => this.2 c.1 (S ▸ d.1)⟩
/-- **A strict setting beside tables like the reference is the reference's.** -/
theorem forced (k : Akin all θ' (reference all θ ys)) (r : InRange η) {T} (s : Settles all y (update θ' y.id T) true η) :
    ∀ j < y.toGrid.table.width, y.toGrid.at (update θ' y.id T) η j = y.toGrid.at (reference all θ ys) η j := fun j lt => by
  obtain ⟨-, -, n, l, c | c⟩ := P.tables y m; · simp [h] at c
  have a := at_congr (t := y.toGrid) (η := η) (θ := update θ' y.id T) (θ' := update (reference all θ ys) y.id T) (fun _ _ => rfl) (by simp)
  have g := s.1.move (b := false) n fun _ _ => congrFun a _
  have t : Settles all y _ true η := ⟨g, fun x u => have ⟨G, _, O, _⟩ := P.sites x (mem_on.1 u).1
    G.settles r r (P.whole m s.1 u) (P.whole m g u) (fun _ _ => by simp only [(Site.V.frame (l x u)).1, a])
      (fun b v => (k.update P.good T).blind P.good (G.sums b v) (O.blind b v).1 r) (s.2 x u)⟩
  have t' := P.settles m h r t
  obtain ⟨q, u, v, w⟩ := exists_run (n := 0) (by rwa [c.2.2, zero_add]) j.zero_le
  rw [← c.2.1, zip_map', mem_map] at u; obtain ⟨x, u, rfl⟩ := u
  have := (P.one m h r (fun _ _ _ _ n => update_of_ne n ..) t.loose t'.loose u).2 (t.2 x u) (t'.2 x u) (j - x.first) (Nat.zero_le _) (by omega)
  obtain ⟨z, p⟩ := (g.bits j lt).whole; obtain ⟨z', p'⟩ := (t'.1.bits j lt).whole
  simp only [Site.V.bits, Nat.add_sub_cancel' v, (Site.V.frame (l x u)).1, p, p', map_intCast, Int.floor_intCast] at this
  rw [a, p, p', this]
omit m h
/-- The reference reads no later tables than the function's. -/
theorem below {n} (k : ∀ x ∈ all, ∀ j ∈ x.reads, j < n) (e : ∀ i < n, θ i = θ' i) : ∀ i < n, reference all θ ys i = reference all θ' ys i := fun i lt => by
  suffices ∀ j, ∀ i < n, settledTo all θ ys j i = settledTo all θ' ys j i from this _ i lt
  intro j; induction j with
  | zero => exact e
  | succ j ih =>
    intro i lt; simp only [settledTo, update_apply]; split; swap; · exact ih i lt
    subst i; cases c : ys.find? _; · exact e _ lt
    exact P.setting_congr (mem_of_find?_eq_some c) fun x u l p _ => ih l (k x (mem_on.1 u).1 l p)
variable {weights integers rooted loose : List ℕ} {x : Plan.V} (S : Staged first all ys weights integers rooted loose x)
include S
theorem free (m : i ∈ x.prescribed ++ x.loose) : i ∈ ids (ys.filter (!·.hashed)) :=
  (mem_append.1 m).elim (ids_filter S.closes ·) (S.free ·)
theorem bound (m : i ∈ weights ++ x.roots rooted) : i ∉ ids (ys.filter (!·.hashed)) := fun c => by
  obtain ⟨y, a, rfl⟩ := mem_map.1 c; obtain ⟨a, b⟩ := mem_filter.1 a
  rcases mem_append.1 m with m | m; · exact (S.low _ m).not_ge (P.tables y a).2.1
  obtain ⟨z, d, e⟩ := mem_map.1 ((mem_append.1 (S.roots.subset m)).elim (ids_filter S.closes ·) (S.stays ·))
  obtain rfl := inj_on_of_nodup_map P.nodup (mem_filter.1 d).1 a e; simp [(mem_filter.1 d).2] at b
theorem mem_here : i ∈ x.here weights ↔ i ∈ weights ++ x.roots rooted ∨ i ∈ x.prescribed ++ x.loose := by
  simp only [Plan.V.here, Plan.V.left, mem_append, S.roots.mem_iff]; tauto
/-- What a stage reads is fixed by weights and roots. -/
theorem fixed (e : ∀ i ∈ weights ++ x.roots rooted, θ i = θ' i) : ∀ i ∈ x.here weights, reference all θ ys i = reference all θ' ys i := fun i => by
  have old i (m : i ∈ weights ++ x.roots rooted) : reference all θ ys i = reference all θ' ys i := by rw [P.off (P.bound S m), P.off (P.bound S m), e i m]
  induction i using Nat.strong_induction_on with | _ i ih =>
  refine fun m => ((P.mem_here S).1 m).elim (old i) fun m => ?_
  obtain ⟨y, a, rfl⟩ := mem_map.1 (P.free S m); obtain ⟨a, b⟩ := mem_filter.1 a; replace b : y.hashed = false := by simpa using b
  rw [P.prescribed a b, P.prescribed a b]; refine P.setting_congr a fun z u j p n => ?_
  have q : j ∈ x.here weights := mem_append_right _ ((mem_cons.1 (S.sums z (mem_on.1 u).1 ((mem_on.1 u).2 ▸ m) p)).resolve_left ((mem_on.1 u).2 ▸ n))
  refine ((P.mem_here S).1 q).elim (old j) fun c => ih j ?_ q
  obtain ⟨w, d, rfl⟩ := mem_map.1 (P.free S c); exact (P.older a b (mem_filter.1 d).1 (by simpa using (mem_filter.1 d).2) u p).lt_of_ne n
theorem due (e : ∀ i ∈ weights ++ x.roots rooted, θ i = θ' i) (m : a ∈ x.due) : a.val θ η = a.val θ' η :=
  (S.good a (mem_append_left _ m)).val_reads fun i k => e i (mem_append.2 ((mem_append.1 (S.due a (mem_append_left _ m) k)).imp_left (S.whole ·)))
theorem met (t : Tame θ) (t' : Tame θ') (e : ∀ i ∈ x.here weights, θ i = θ' i) (h : x.Met θ honest) : x.Met θ' honest := by
  refine ⟨fun y m η r => (h.1 y m η r).move (S.closing y m).2.1 fun _ _ => congrFun (at_congr (fun _ _ => rfl) (e _ ?_)) _,
    fun a m η r => P.due S (fun i k => e i ((P.mem_here S).2 (.inl k))) m ▸ h.2 a m η r,
    fun a m η r => (S.good a (mem_append_right _ m)).val_reads (fun i k => e i ((S.exact a m).2 k)) ▸ h.3 a m η r, fun y m η r => ?_⟩
  · refine mem_append_left _ (mem_append.2 ?_); cases c : y.hashed <;> [right; left] <;> exact mem_map_of_mem (mem_filter.2 ⟨m, by simp [c]⟩)
  have G := P.good y (S.among m)
  refine G.at r r (t.whole _ _) (t'.whole _ _) (fun _ _ => congrFun (at_congr (fun _ _ => rfl) (e _ ((P.mem_here S).2 ?_))) _)
    (fun a k => (G.sums a k).val_reads fun i u => e i ((S.sites y m).2 (mem_flatMap.2 ⟨a, k, u⟩))) (h.4 y m η r)
  exact (mem_append.1 (S.sites y m).1).imp (mem_append_right _) (mem_append_left _)
/-- **Tables that meet a stage's constraints are like the reference, which meets them too.** -/
theorem sound (G : Grids first all θ) (t : Tame θ) (t' : Tame θ') (e : ∀ i ∉ x.prescribed, θ' i = reference all θ ys i) (h : x.Met θ' false) :
    Akin all θ' (reference all θ ys) ∧ x.Met (reference all θ ys) false := by
  have old i (m : i ∈ _) := e i fun c => P.bound S m (P.free S (mem_append_left _ c))
  have key y (m : y ∈ x.closing) (c : y.hashed = false) η (r : InRange η) : Settles all y (reference all θ ys) false η ∧
      ∀ z ∈ Site.on.V all y.toGrid, ∀ a ∈ z.outputs, (a : Tensor.V).val θ' η = (a : Tensor.V).val (reference all θ ys) η := by
    have p : y.id ∈ x.prescribed := mem_map_of_mem (mem_filter.2 ⟨m, by simp [c]⟩)
    have A : Agree all y θ' (reference all θ ys) := fun z u i k n => e i fun d => (nodup_append.1 S.nodup).2.2 i (mem_append_right _ d) i
      ((mem_cons.1 (S.sums z (mem_on.1 u).1 ((mem_on.1 u).2 ▸ mem_append_left _ p) k)).resolve_left ((mem_on.1 u).2 ▸ n)) rfl
    have s : Settles all y θ' false η := ⟨h.1 y m η r, fun z u => by
      have ⟨a, b⟩ := mem_on.1 u; have Z := P.good z a; have q := h.4 z (S.checked z a (b ▸ p)) η r
      refine ⟨⟨Site.V.laid_of Z ((S.closing y m).2.2.2.1 z u) (h.1 y m η r), (G θ' t' (fun i lt => (e i fun d => ?_).trans (P.low lt)) z a η r).sub
        (Bf16.Entry.boundary_grid Z.entry), Z.psi.2.2 _ _ r (t'.whole _ _) ▸ q.1⟩, q.2.1⟩
      obtain ⟨w, o, rfl⟩ := mem_map.1 d; exact lt.not_ge (P.tables w (S.closes (mem_filter.1 o).1)).2.1⟩
    have s' := P.settles (S.closes m) c r (T := θ' y.id) (P.move (S.closes m) s r r (fun z u i k n => by rw [update_of_ne n, A z u i k n]) (fun _ _ => rfl)
      fun _ _ => congrFun (at_congr (fun _ _ => rfl) (by simp)) _)
    exact ⟨s', fun z u => (P.one (S.closes m) c r A s s' u).1⟩
  have by_id z (m : z ∈ all) (c : z.id ∈ x.prescribed) : ∃ y ∈ x.closing, y.hashed = false ∧ z ∈ Site.on.V all y.toGrid := by
    obtain ⟨y, d, k⟩ := mem_map.1 c; exact ⟨y, (mem_filter.1 d).1, by simpa using (mem_filter.1 d).2, mem_on.2 ⟨m, k.symm⟩⟩
  have K : Akin all θ' (reference all θ ys) := ⟨fun i u => e i fun d => by
      obtain ⟨y, o, rfl⟩ := mem_map.1 d; obtain ⟨z, a, b, c⟩ := P.exists_site (S.closes (mem_filter.1 o).1) (by simpa using (mem_filter.1 o).2)
      simp [u z a b] at c, fun z m a k η r => by
    by_cases c : z.id ∈ x.prescribed; · obtain ⟨y, b, c, d⟩ := by_id z m c; exact (key y b c η r).2 z d a k
    obtain ⟨_, g, u, -⟩ := (P.good z m).output a k; exact g.val_reads fun i v => e i (u i v ▸ c)⟩
  refine ⟨K, fun y m η r => ?_, fun a m η r => P.due S old m ▸ h.2 a m η r,
    fun a m η r => K.blind P.good (S.good a (mem_append_right _ m)) (S.exact a m).1 r ▸ h.3 a m η r, fun z m η r => ?_⟩
  · cases c : y.hashed; · exact (key y m c η r).1.1
    exact (h.1 y m η r).move (S.closing y m).2.1 fun _ _ => congrFun (at_congr (fun _ _ => rfl) (old _ (mem_append_right _
      (S.roots.symm.subset (mem_append_left _ (mem_map_of_mem (mem_filter.2 ⟨m, c⟩))))))) _
  obtain ⟨Z, -, O, -⟩ := P.sites z (S.among m)
  by_cases c : z.id ∈ x.prescribed
  · obtain ⟨y, b, c, d⟩ := by_id z (S.among m) c; have : z.Loose _ η := (key y b c η r).1.2 z d
    exact ⟨Z.psi.2.2 _ _ r (t.reference.whole _ _) ▸ this.1.near, this.2, nofun⟩
  exact Z.at r r (t'.whole _ _) (t.reference.whole _ _) (fun _ _ => congrFun (at_congr (fun _ _ => rfl) (e _ c)) _)
    (fun a k => K.blind P.good (Z.sums a k) (O.blind a k).1 r) (h.4 z m η r)
end Plated
end Readable.Direct.Dy
