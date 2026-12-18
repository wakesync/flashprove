-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums at the places that a link leads to. -/
import Dyadic.Twins.Copy
import Dyadic.Site
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open List Bfloat TermOf
variable [Setting]
def Grid.V.seat (t : Grid.V) : Axes := t.card :: Grid.place.V t
section
variable (link : Atom.V) (t source : Grid.V) (far : Axes) (σ : List ℕ → List ℕ)
/-- The axes far of the source are at the place that the copy's seat holds. -/
def Led (η : Place) : Prop := InRange η ∧ far.map η = σ (t.seat.map η)
open Classical in
/-- The link leads from each seat of the copy t to a place of the source. -/
structure Leads : Prop where
  (good : (link : Tensor.V).Good) (axes : link.axes = t.seat ++ far) (proper : Proper (t.seat ++ far ++ t.slots ++ t.lanes))
  (its : Grid.axes.V source = t.card :: far ++ t.slots ++ t.lanes) (masks : ∀ m ∈ t.masks, m = []) (flat : t.j2 = [])
  width : source.table.width ≤ t.table.width
  range : ∀ η, InRange η → ∃ ξ, Led t far σ ξ ∧ ∀ v ∉ far, ξ v = η v
  val : ∀ θ η, InRange η → (link : Tensor.V).val θ η = if Led t far σ η then 1 else 0
/-- θ' is θ but for the source, which has the copy's entries at the place that η's seat holds. -/
structure Beside (θ θ' : Tabs F) (η : Place) : Prop where
  (led : Led t far σ η) (off : ∀ i ≠ source.table.id, θ i = θ' i) (whole : ∀ ξ, t.Whole θ ξ ∧ source.Whole θ' ξ)
  bits : ∀ ξ, Led t far σ ξ → t.seat.map ξ = t.seat.map η → ∀ k < source.table.width, t.at θ ξ k = source.at θ' ξ k
/-- b is the copy's form of these values. -/
def Instead (f : Tabs F → Place → F) (b : Tensor.V) : Prop :=
  b.Good ∧ b.axes = Grid.axes.V t ∧ ∀ θ θ' η, Beside t source far σ θ θ' η → b.val θ η = f θ' η
def Owned (own : List (Atom.V × Atom.V)) : Prop :=
  ∀ q ∈ own, q.1.Good ∧ q.1.axes = Grid.axes.V source ∧ Instead t source far σ (q.1 : Tensor.V).val q.2
abbrev CopyingV := StateT (List (Atom.V × Atom.V)) V
def Keeps {α} (m : CopyingV α) (P : α → Prop) : Prop :=
  ∀ own, Owned t source far σ own → Makes (m own) fun y => Owned t source far σ y.2 ∧ P y.1
def Restricts (m : List TermV → CopyingV Tensor.V) : Prop := ∀ ts, (∀ x ∈ ts, x.Good) →
  Keeps t source far σ (m ts) (Instead t source far σ (sumVal · (Grid.axes.V source) ts))
end
variable {link : Atom.V} {t source : Grid.V} {far : Axes} {σ : List ℕ → List ℕ} {θ θ' : Tabs F} {η ξ : Place}
theorem Beside.congr (h : Beside t source far σ θ θ' η) (r : InRange ξ) (e : ∀ v ∈ t.seat ++ far, ξ v = η v) : Beside t source far σ θ θ' ξ := by
  have a : t.seat.map ξ = t.seat.map η := map_congr_left fun v m => e v (mem_append_left _ m)
  exact ⟨⟨r, a ▸ (map_congr_left fun v m => e v (mem_append_right _ m)).trans h.led.2⟩, h.off, h.whole, a ▸ h.bits⟩
namespace Keeps
variable {α β : Type} {m : CopyingV α} {k : α → CopyingV β} {P : α → Prop} {Q : β → Prop}
theorem pure {a} (h : P a) : Keeps t source far σ (pure a) P := fun _ o => .pure ⟨o, h⟩
theorem bind (h : Keeps t source far σ m P) (g : ∀ a, P a → Keeps t source far σ (k a) Q) : Keeps t source far σ (m >>= k) Q :=
  fun own o => (h own o).bind fun y p => g y.1 p.2 y.2 p.1
theorem made {m : V α} (h : Makes m P) (g : ∀ a, P a → Keeps t source far σ (k a) Q) : Keeps t source far σ (StateT.lift m >>= k) Q :=
  fun own o => h.bind fun a p => g a p own o
theorem get {k} (g : ∀ own, Owned t source far σ own → Keeps t source far σ (k own) Q) : Keeps t source far σ (StateT.get >>= k) Q :=
  fun own o => g own o own o
theorem push {more k} (h : Owned t source far σ more) (g : Keeps t source far σ (k ⟨⟩) Q) :
    Keeps t source far σ ((StateT.modifyGet fun s => (PUnit.unit, more ++ s)) >>= k) Q := fun _ o => g _ (forall_mem_append.2 ⟨h, o⟩)
theorem mapM {l : List α} {R : α → β → Prop} (h : ∀ a ∈ l, Keeps t source far σ (k a) (R a)) : Keeps t source far σ (l.mapM k) (Forall₂ R l) := by
  induction l with
  | nil => exact pure .nil
  | cons a l ih => rw [mapM_cons]; exact (h a (.head _)).bind fun _ x => (ih fun a m => h a (.tail _ m)).bind fun _ y => pure (.cons x y)
theorem flatMapM {k : α → CopyingV (List β)} {l : List α} {R} (h : ∀ a ∈ l, Keeps t source far σ (k a) (R a)) :
    Keeps t source far σ (l.flatMapM k) fun ys => ∃ parts, Forall₂ R l parts ∧ ys = parts.flatten := by
  induction l with
  | nil => exact pure ⟨[], .nil, rfl⟩
  | cons a l ih =>
    rw [flatMapM_cons]; exact (h a (.head _)).bind fun _ x => (ih fun a m => h a (.tail _ m)).bind fun _ ⟨_, y, e⟩ => pure ⟨_, .cons x y, e ▸ rfl⟩
end Keeps
structure Swapped (t source : Grid.V) (far : Axes) (σ : List ℕ → List ℕ) (f g : FactorV) : Prop where
  (good : Goods [g]) (vars : ∀ v ∉ t.seat ++ far, (v ∈ g.2 ↔ v ∈ f.2))
  val : ∀ θ θ' η, Beside t source far σ θ θ' η → g.1.val θ (g.2.map η) = f.1.val θ' (f.2.map η)
theorem swapped_all {fs gs} (h : Forall₂ (Swapped t source far σ) fs gs) : Goods gs ∧
    (∀ v ∉ t.seat ++ far, (v ∈ variablesOf.V gs ↔ v ∈ variablesOf.V fs)) ∧
    ∀ θ θ' η, Beside t source far σ θ θ' η → prodVal θ gs η = prodVal θ' fs η := by
  induction h with
  | nil => exact ⟨goods_iff.2 nofun, fun _ _ => .rfl, fun _ _ _ _ => by simp [prodVal_eq]⟩
  | cons p _ ih => exact ⟨goods_append.2 ⟨p.good, ih.1⟩, fun v n => by simpa [mem_variablesOf] using or_congr (p.vars v n) (ih.2.1 v n),
      fun θ θ' η B => by simpa only [prodVal_eq, map_cons, prod_cons] using congrArg₂ (· * ·) (p.val θ θ' η B) (ih.2.2 θ θ' η B)⟩
theorem exists_renamed {A B : Axes} (n : A.Nodup) (s : sizes B = sizes A) (r : InRange η) :
    ∃ ξ, InRange ξ ∧ A.map ξ = B.map η ∧ ∀ v ∉ A, ξ v = η v := by
  have e := map_lookup_zip n (B := B) (by simpa [sizes] using congrArg length s.symm) id
  refine ⟨η ∘ newName A B, fun v p => ?_, by rw [← map_map]; exact congrArg _ e,
    fun v m => congrArg η ((newName_cases A B v).resolve_right fun k => m (of_mem_zip k).1)⟩
  have z := (newName_cases A B v).elim (congrArg Axis.size ·.symm) (size_of_zip s.symm)
  exact z ▸ r _ (z ▸ p)
namespace Leads
variable (L : Leads link t source far σ)
include L
theorem place : queried.V link t = far := by rw [queried.V, L.axes, add_comm]; exact drop_left (l₁ := t.seat)
theorem apart : far.Nodup ∧ (t.slots ++ t.lanes).Nodup ∧ (∀ v ∈ t.seat, v ∉ far) ∧ ∀ v ∈ t.seat ++ far, v ∉ t.slots ++ t.lanes := by
  obtain ⟨a, b, c⟩ := nodup_append.1 (append_assoc .. ▸ L.proper.1)
  exact ⟨a.of_append_right, b, fun v m k => (nodup_append.1 a).2.2 v m v k rfl, fun v m k => c v m v k rfl⟩
theorem own : Proper (Grid.axes.V t) := have s : (Grid.axes.V t).Sublist _ := ((sublist_append_left t.seat far).append_right _).append_right _
  L.proper.of_sub (s.nodup L.proper.1) s.subset
theorem bare : Bare (t.seat ++ far) ∧ Bare (Grid.axes.V source) :=
  ⟨fun v m => L.proper.2.1 v (by simp only [mem_append] at *; tauto), fun v m => L.proper.2.1 v (by
    simp only [L.its, Grid.V.seat, mem_append, mem_cons, cons_append] at *; tauto)⟩
theorem picks (l : Led t far σ η) (f : Place → F) : sumOn far (fun ξ => f ξ * (link : Tensor.V).val θ ξ) η = f η := by
  classical
  rw [sumOn_congr (g := fun ξ => if ∀ v ∈ far, ξ v = η v then f ξ else 0) l.1 fun ξ r e => ?_,
    sumOn_single L.apart.1 η fun v m => l.1 v (L.proper.2.2 v (by simp [m]))]
  · simp
  simp [L.val θ ξ r, Led, r, map_congr_left fun v m => e v (L.apart.2.2.1 v m), ← l.2]
theorem swap {own a vs} (o : Owned t source far σ own) (G : Goods [(a, vs)]) {q} (e : own.find? (·.1 == a) = some q)
    (h : vs.take (t.card :: far).length = t.card :: far) :
    Swapped t source far σ (a, vs) (q.2, t.seat ++ vs.drop (t.card :: far).length) := by
  obtain ⟨g, ax, b, bx, val⟩ := o q (mem_of_find?_eq_some e); obtain ⟨ga, sz, um⟩ := goods_iff.1 G _ (.head _)
  have alike θ := g.alike (θ := θ) ga (by simpa using find?_some e)
  have cut := take_append_drop (t.card :: far).length vs; rw [h] at cut; generalize vs.drop _ = u at cut ⊢; subst cut
  replace bx : q.2.axes = t.seat ++ (t.slots ++ t.lanes) := bx.trans (append_assoc ..)
  replace ax := ax.trans (L.its.trans (append_assoc ..))
  have su : sizes u = sizes (t.slots ++ t.lanes) := by rw [← (alike 0).1, ax] at sz; simpa [sizes] using sz
  refine ⟨goods_iff.2 (forall_mem_singleton.2 ⟨(good_atom.1 b).1, by simpa [bx, sizes] using su, forall_mem_append.2
    ⟨fun v m => (L.bare.1 v (mem_append_left _ m)).2, fun v m => um v (mem_append_right _ m)⟩⟩), fun v n => ?_, fun θ θ' η B => ?_⟩
  · simp only [Grid.V.seat, mem_append, mem_cons] at n ⊢; tauto
  obtain ⟨ξ, r, x, y⟩ := exists_renamed L.apart.2.1 su B.led.1
  have z v m := y v (L.apart.2.2.2 v m)
  have := val θ θ' ξ (B.congr r z); dsimp only at this
  rwa [val_atom, val_atom, bx, ax, map_append, map_append (l₁ := _ :: _), x, map_congr_left fun v m => z v (mem_append_left _ m),
    map_congr_left (l := _ :: far) fun v m => z v (by simp only [Grid.V.seat, mem_append, mem_cons] at m ⊢; tauto), ← map_append, ← map_append,
    (alike θ').2] at this
variable {kept deeper} (h : Restricts t source far σ deeper)
include h
theorem factor {a vs} (G : Goods [(a, vs)]) :
    Keeps t source far σ (restrictFactor.V link t source.table.id kept deeper a vs) (Swapped t source far σ (a, vs)) := by
  have ga := (goods_iff.1 G _ (.head _)).1
  have same (n : source.table.id ∉ a.reads) {θ θ' η} (B : Beside t source far σ θ θ' η) : a.val θ = a.val θ' :=
    ga.fine.reads _ _ fun i m => B.off i (ne_of_mem_of_not_mem m n)
  unfold restrictFactor.V; rw [L.place]; extract_lets head jp store
  have J r : Keeps t source far σ (jp r) (Swapped t source far σ (a, vs)) := .get fun own o => by
    cases e : own.find? _ with
    | none => exact .made .require fun _ p => .pure ⟨G, fun _ _ => .rfl, fun _ _ _ B => congrFun (same (of_decide_eq_true p) B) _⟩
    | some q => exact .made .require fun _ p => .pure (L.swap o G e (of_decide_eq_true p))
  refine .get fun own _ => ?_
  cases own.find? _; swap; · exact J ()
  obtain _ | whole := kept.lookup _; · exact J ()
  refine .made .require fun _ p => ?_
  obtain ⟨ax, parts, n⟩ := of_decide_eq_true p; replace ax := ax.trans L.its.symm
  have S x (g : x.Good) (v : ∀ θ θ' η, Beside t source far σ θ θ' η → x.val θ η = (a : Tensor.V).val θ' η) :
      Keeps t source far σ (store x) (Swapped t source far σ (a, vs)) :=
    .made (fun _ => (gives_stored L.own.2.1).mono fun _ _ _ q => And.intro q.1.1 q.2.2) fun b q => .push (more := [_]) (forall_mem_singleton.2
      ⟨ga, ax, (q.2 0 _ (.self g)).1, q.1, fun θ θ' η B => ((q.2 θ _ (.self g)).2 η B.led.1).trans (v θ θ' η B)⟩) (J ())
  cases whole
  · exact (h _ (Atom.V.good_iff.1 ga).2).bind fun x p => S x p.1 fun θ θ' η B => (p.2.2 θ θ' η B).trans (by
      rw [val_atom, named_val ga (.inr (.inr (by simpa using parts))) B.led.1, ax])
  have H θ := ((Has.self (θ := θ) L.good).mul (.self (good_atom.2 ⟨ga, fun v m => (L.bare.2 v (ax ▸ m)).1⟩))).summed L.apart.1
    fun v m => L.bare.1 v (mem_append_right _ m)
  exact S _ (H 0).1 fun θ θ' η B => ((H θ).2 η B.led.1).trans (by
    simp only [mul_comm (Tensor.V.val θ link _)]; rw [L.picks B.led, val_atom, val_atom, same n B])
theorem restricts : Restricts t source far σ (restrict.V link t source.table.id kept deeper) := fun ts G => by
  unfold restrict.V; simp only [L.place, ← L.its]
  have P : (∀ x ∈ ts.flatMap (expanded.V · (Grid.axes.V source)), x.Good) ∧ ∀ θ η, InRange η →
      sumVal θ (Grid.axes.V source) (ts.flatMap (expanded.V · (Grid.axes.V source))) η = sumVal θ (Grid.axes.V source) ts η := by
    induction ts with
    | nil => simp
    | cons x ts ih =>
      have p := expanded_parts (free := Grid.axes.V source) (G x (.head _)); have q := ih fun y m => G y (.tail _ m)
      exact ⟨forall_mem_append.2 ⟨p.1, q.1⟩, fun θ η r => by rw [flatMap_cons, sumVal_append, p.2 θ η r, q.2 θ η r, sumVal]⟩
  generalize ts.flatMap _ = us at P
  refine (Keeps.flatMapM (R := fun x ys => (∀ y ∈ ys, y.Within (Grid.axes.V t)) ∧ ∀ θ θ' η, Beside t source far σ θ θ' η →
    (ys.map (·.closed θ η)).sum = x.val θ' (Grid.axes.V source) η) fun x m => ?_).bind ?_; swap
  · rintro _ ⟨parts, F, rfl⟩
    have : (∀ y ∈ parts.flatten, y.Within (Grid.axes.V t)) ∧ ∀ θ θ' η, Beside t source far σ θ θ' η →
        (parts.flatten.map (·.closed θ η)).sum = sumVal θ' (Grid.axes.V source) us η := by
      clear P; induction F with
      | nil => simp [sumVal_eq]
      | cons p _ ih => exact ⟨forall_mem_append.2 ⟨p.1, ih.1⟩, fun θ θ' η B => by
          rw [flatten_cons, map_append, sum_append, p.2 θ θ' η B, ih.2 θ θ' η B, sumVal]⟩
    have H θ := Has.intro (θ := θ) L.own this.1 (fun _ => id) fun _ _ => rfl
    exact .pure ⟨(H 0).1, rfl, fun θ θ' η B => ((H θ).2 η B.led.1).trans ((this.2 θ θ' η B).trans (P.2 θ' η B.led.1))⟩
  have g := P.1 x m
  refine .made .require fun _ p => (Keeps.mapM fun f k => L.factor h (goods_iff.2 (forall_mem_singleton.2 (goods_iff.1 g.goods f k)))).bind
    fun gs F => .pure ?_
  replace p v m z := (of_decide_eq_true (all_eq_true.1 p v m)).resolve_left (not_not.2 z)
  obtain ⟨a, b, c⟩ := swapped_all F
  have w : Within ⟨x.coef, gs⟩ (link.axes ++ t.slots ++ t.lanes) := ⟨a.sub g.coef fun _ => id, fun v m z => by
    have := fun n => p v ((b v n).1 m) z
    simp only [L.axes, L.its, Grid.V.seat, mem_append, mem_cons, cons_append] at this ⊢; tauto⟩
  have own v (m : v ∈ link.axes ++ t.slots ++ t.lanes) (n : v ∉ far) : v ∈ Grid.axes.V t := by
    simp only [L.axes, Grid.axes.V, Grid.V.seat, mem_append, mem_cons, cons_append] at m ⊢; tauto
  have val θ θ' η (B : Beside t source far σ θ θ' η) : closed ⟨x.coef, gs⟩ θ η = x.val θ' (Grid.axes.V source) η := by
    rw [val_closed L.bare.2 p, closed, closed, sumOn_same nodup_copies (nodup_copies (t := x)) fun v => by
      rw [mem_copies, mem_copies]; exact and_congr_left fun z => b v fun k => z (L.bare.1 v k).1]
    exact sumOn_congr B.led.1 fun ξ r e => congrArg _ (c θ θ' ξ (B.congr r fun v k => e v fun u => (mem_copies.1 u).2 (L.bare.1 v k).1))
  split
  · have far' : Bare far := fun v m => L.bare.1 v (mem_append_right _ m)
    have H θ := ((Has.intro (θ := θ) (f := closed ⟨x.coef, gs⟩ θ) (L.axes ▸ L.proper) (forall_mem_singleton.2 w) (fun _ => id)
      fun _ _ => by simp).mul (.self L.good)).summed L.apart.1 far'
    exact ⟨fun y k => ⟨((H 0).1.within y k).1, fun v i z => have := (mem_summed far').1 (((H 0).1.within y k).2 v i z)
      own v ((mem_mul.1 this.1).elim id fun e => by simp [show v ∈ link.axes from e]) this.2⟩,
      fun θ θ' η B => ((H θ).sum B.led.1).trans ((L.picks B.led _).trans (val θ θ' η B))⟩
  · rename_i n
    exact ⟨forall_mem_singleton.2 ⟨w.1, fun v i z => own v (w.2 v i z) fun k => n (any_eq_true.2 ⟨v, k, decide_eq_true i⟩)⟩,
      fun θ θ' η B => by simpa using val θ θ' η B⟩
end Leads
end Readable.Direct.Dy
