-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Logs read event by event. -/
import Direct.Relation
noncomputable section
namespace Readable.Direct
open KL KL.Spec
set_option linter.unusedSectionVars false
variable [Setting] [Booked]
def Both.Zero (x : Both) (z : Spec.Ex) : Prop := ∀ e, Ok e → Spec.prime ∣ z.val x.W e
def Both.Bits (x : Both) (q : Spec.Cell × ℕ) : Prop := ∀ e, Ok e → Spec.Bits (q.1.bits x.W e) q.2
def Both.Within (x : Both) (q : Nm × List Spec.Ix × ℤ × ℤ) : Prop :=
  ∀ e, Ok e → q.2.2.1 ≤ x.W q.1 (vals e q.2.1) ∧ x.W q.1 (vals e q.2.1) ≤ q.2.2.2
theorem Both.hold_iff (x : Both) (R : Rules) : R.Hold x.W ↔ (∀ z ∈ R.zero, x.Zero z) ∧ (∀ q ∈ R.bits, x.Bits q) ∧ ∀ q ∈ R.within, x.Within q :=
  ⟨fun h => ⟨fun z m e o => (h e o).zero z m, fun z m e o => (h e o).bits z m, fun z m e o => (h e o).within z m⟩,
    fun h e o => ⟨fun z m => h.1 z m e o, fun z m => h.2.1 z m e o, fun z m => h.2.2 z m e o⟩⟩
theorem at_iff {R : Rules} {W e} : R.At W e ↔ (∀ z ∈ R.zero, Spec.prime ∣ z.val W e) ∧ (∀ q ∈ R.bits, Spec.Bits (q.1.bits W e) q.2) ∧
    ∀ q ∈ R.within, q.2.2.1 ≤ W q.1 (vals e q.2.1) ∧ W q.1 (vals e q.2.1) ≤ q.2.2.2 := ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
/-- The tensor is in order and has that name. -/
def Named (x : Both) (n : Nm) (g : List Axes) (a : Tensor.V) : Prop := a.Good ∧ Called x n g a
theorem Named.is {x n g a D ixs} (h : Named x n g a) (s : Spells D ixs g) : Is x D a ((Spec.Ex.leaf n ixs).val x.W) := .called h.1 h.2 s
/-- The log says R, and post holds behind it. -/
def Tells (H : Known) (l : Log) (names : List Nm) (R : Known) (tabs : List Tab) (post : Known) : Prop :=
  Says H l names R tabs ∧ ∀ x, H.after l x → post x
/-- Entry constraints of t, which are these rules on its cell. -/
structure Enters (t : Grid.V) (l : Log) (rules : Spec.Cell → List Spec.Ex) : Prop where
  only : ∀ v ∈ l, (∃ p, v = .entry t p) ∨ ∃ a b, v = .clamps a b
  good : t.Good → ∀ v ∈ l, v.Good
  means : ∀ x D c η e, Sits x D t c → Match D η e → ((∀ v ∈ l, v.At x η) ↔ ∀ z ∈ rules c, Spec.prime ∣ z.val x.W e)
variable {H K P R R' post post' : Known} {l l' : Log} {names names' : List Nm} {tabs tabs' : List Tab} {D : Dict} {t : Grid.V}
  {a b : Tensor.V} {y : Atom.V} {n : Nm} {g : List Axes} {ixs : List Spec.Ix} {v : Event}
theorem Enters.own {r x c η e} (h : Enters t l r) (s : Sits x D t c) (m : Match D η e) (o : ∀ v ∈ l, v.owner = t.table.id → v.At x η) :
    ∀ z ∈ r c, Spec.prime ∣ z.val x.W e := (h.means x D c η e s m).1 fun v k => by
  obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := h.only v k; exacts [o _ k rfl, trivial]
theorem Enters.append {r r'} (h : Enters t l r) (h' : Enters t l' r') : Enters t (l ++ l') fun c => r c ++ r' c :=
  ⟨List.forall_mem_append.2 ⟨h.only, h'.only⟩, fun G => List.forall_mem_append.2 ⟨h.good G, h'.good G⟩, fun x D c η e s m => by
    rw [List.forall_mem_append, List.forall_mem_append, h.means x D c η e s m, h'.means x D c η e s m]⟩
theorem Enters.congr {r r'} (h : Enters t l r) (s : ∀ c W e, (∀ z ∈ r c, Spec.prime ∣ z.val W e) ↔ ∀ z ∈ r' c, Spec.prime ∣ z.val W e) :
    Enters t l r' := ⟨h.only, h.good, fun x D c η e u m => (h.means x D c η e u m).trans (s ..)⟩
theorem Enters.nil : Enters t [] fun _ => [] := ⟨nofun, fun _ => nofun, by simp⟩
theorem Enters.clamps {a b} : Enters t [.clamps a b] fun _ => [] := ⟨by simp, by simp [Event.Good], by simp [Event.At]⟩
theorem sits_zero (G : t.Good) : ∃ x c, Sits x [] t c :=
  ⟨⟨0, 0, false, by simp [Spec.prime]⟩, ⟨⟨.cell, 0, ""⟩, []⟩, G, fun _ _ _ _ _ => by simp [Grid.V.at, Grid.V.bit, Cell.bits]⟩
theorem Enters.product {z : Spec.Cell → Spec.Ex}
    (h : ∀ x D c, Sits x D t c → ∃ f f', Is x D a f ∧ Is x D b f' ∧ ∀ e, f e * f' e = (z c).val x.W e) : Enters t [.entry t [(a, b)]] ([z ·]) :=
  ⟨by simp, fun G => by obtain ⟨x, c, s⟩ := sits_zero G; obtain ⟨_, _, p, q, -⟩ := h x _ c s; simpa [Event.Good] using ⟨G.fair, p.1.1, q.1.1⟩,
    fun x D c η e s m => by obtain ⟨_, _, p, q, u⟩ := h x D c s; simpa [Event.At, -mul_eq_zero, u] using p.product_at q m⟩
theorem Enters.flatMap {α} {L : List α} {f : α → Log} {r : α → Spec.Cell → List Spec.Ex} (h : ∀ y ∈ L, Enters t (f y) (r y)) :
    Enters t (L.flatMap f) fun c => L.flatMap (r · c) := by
  induction L with
  | nil => exact .nil
  | cons y L ih => exact (h y (by simp)).append (ih fun z m => h z (by simp [m]))
theorem Prescribed.weaken (h : Prescribed H tabs l) (s : ∀ x, K x → H x) : Prescribed K tabs l := h.mono s fun _ => id
theorem holds_iff {x} (k : v.Kept x) (l : ∀ η, v.live η) : v.Holds x ↔ ∀ η, InRange η → v.At x η := by simp only [Event.Holds, k, l, true_and, true_imp_iff]
theorem bound_eq (r : y.reach = 92) : y.bound = 94 := if_pos r
/-- Finds that a table has no masks. -/
syntax "good_grid" : tactic
macro_rules | `(tactic| good_grid) => `(tactic| first | exact Fields.good ($(Lean.mkIdent `Readable.Direct.ByToken.toFields) (by assumption)) | assumption | exact Fields.good (by assumption))
namespace Tells
theorem nil (h : ∀ x, H x → post x) : Tells H [] [] (fun _ => True) tabs post := ⟨.nil, fun x k => h x k.1⟩
theorem mono (h : Tells H l names R tabs post) (s : ∀ x, K x → H x) (p : names.Perm names') (r : ∀ x, K x → (R x ↔ R' x))
    (u : tabs ⊆ tabs') : Tells K l names' R' tabs' post := ⟨h.1.mono s p r u, fun x k => h.2 x ⟨s x k.1, k.2⟩⟩
theorem know (P : Known) (s : ∀ x, H x → P x) (h : Tells (fun x => H x ∧ P x) l names R tabs post) : Tells H l names R tabs post :=
  h.mono (fun x k => ⟨k, s x k⟩) .rfl (fun _ _ => .rfl) fun _ => id
/-- A part that was read before, and the rest. -/
theorem append (h : Tells K l names R tabs' P) (s : ∀ x, H x → K x) (u : tabs' ⊆ tabs)
    (h' : Tells (fun x => H x ∧ P x) l' names' R' tabs post) : Tells H (l ++ l') (names ++ names') (fun x => R x ∧ R' x) tabs post :=
  have k x (m : H.after l x) : H x ∧ P x := ⟨m.1, h.2 x ⟨s x m.1, m.2⟩⟩
  ⟨(h.1.mono s .rfl (fun _ _ => .rfl) u).append (h'.1.mono k .rfl (fun _ _ => .rfl) fun _ => id),
    fun x m => have m := Known.after_append.1 m; h'.2 x ⟨k x m.1, m.2⟩⟩
theorem cons (laid : v.Laid) (good : ∀ x, H x → v.Good) (all : ∀ x, H x → v.Given x → (v.Holds x ↔ R x))
    (s : ∀ x, H x → v.Given x → v.Kept x → K x) (h : Tells K l names R' tabs post)
    (one : ∀ t n g, v = .table t n g → t.table.hashed = false → Pins (fun x => H x ∧ ∀ u ∈ v :: l, u.Given x) tabs t n g (v :: l)) :
    Tells H (v :: l) (v.name.toList ++ names) (fun x => R x ∧ R' x) tabs post := by
  have k x (m : H.after (v :: l) x) : K.after l x := by
    simp only [Known.after, List.forall_mem_cons] at m; exact ⟨s x m.1 m.2.1.1 m.2.2.1, m.2.1.2, m.2.2.2⟩
  refine ⟨⟨?_, List.forall_mem_cons.2 ⟨laid, h.1.laid⟩, fun x m => List.forall_mem_cons.2 ⟨good x m.1, h.1.good x (k x m)⟩, fun x m u => ?_,
    one, h.1.one.weaken fun x m => ?_⟩, fun x m => h.2 x (k x m)⟩
  · rw [List.filterMap_cons]; cases v.name; exacts [h.1.names, h.1.names.cons _]
  · rw [List.forall_mem_cons] at u ⊢; rw [← all x m u.1]; exact and_congr_right fun w => h.1.all x (s x m u.1 w.1) u.2
  · have := List.forall_mem_cons.1 m.1.2; exact ⟨s x m.1.1 this.1 m.2, this.2⟩
theorem rule (V : D.Valid) (z : Spec.Ex) (s : ∀ x, H x → Is x D a (z.val x.W)) (h : Tells H l names R tabs post) :
    Tells H (.rule a :: l) names (fun x => x.Zero z ∧ R x) tabs post :=
  cons trivial (fun x k => (s x k).1) (fun x k _ => (holds_iff (v := .rule a) trivial fun _ => trivial).trans ((s x k).zero V)) (fun _ k _ _ => k) h nofun
theorem own (V : D.Valid) (z : Spec.Ex) (s : ∀ x, H x → Is x D a (z.val x.W)) (h : Tells H l names R tabs post)
    (G : t.Good := by good_grid) : Tells H (.own t a :: l) names (fun x => x.Zero z ∧ R x) tabs post :=
  cons trivial (fun x k => (s x k).1.1) (fun x k _ => (holds_iff (v := .own t a) trivial fun _ => G.live).trans ((s x k).zero V)) (fun _ k _ _ => k) h nofun
/-- The table sits at its cell from here on. A prescribed one owes its tab. -/
theorem table (V : D.Valid) (s : Spells D ixs g) (G : t.Good) (laid : Covers g (Grid.axes.V t)) {w} (width : t.table.width = w)
    (h : Tells (fun x => H x ∧ Spread x n g t ∧ Sits x D t ⟨n, ixs⟩) l names R tabs post)
    (one : t.table.hashed = false → Owns (fun x => H x ∧ ∀ u ∈ .table t n g :: l, u.Given x) tabs t n g (.table t n g :: l)) :
    Tells H (.table t n g :: l) (n :: names) (fun x => x.Bits (⟨n, ixs⟩, w) ∧ R x) tabs post :=
  cons (v := .table t n g) laid (fun _ _ => trivial) (fun x _ k => (holds_iff (v := .table t n g) (fun _ _ d => (d G.live).elim) fun _ => G.live).trans
    (width ▸ V.forall_iff fun _ _ m => (Spread.sits k G s).bits_at m)) (fun _ k u _ => ⟨k, u, Spread.sits u G s⟩) h
    (by rintro _ _ _ ⟨⟩; exact (one · |>.pins))
theorem kept' (laid : Covers g y.axes) (s : ∀ x, H x → (y : Tensor.V).Good ∧ (Called x n g y ↔ R x))
    (h : Tells (fun x => H x ∧ Named x n g y) l names R' tabs post) : Tells H (.kept y n g :: l) (n :: names) (fun x => R x ∧ R' x) tabs post :=
  cons (v := .kept y n g) laid (fun x k => (s x k).1.1) (fun x k _ => (and_iff_left fun _ _ _ => trivial).trans (s x k).2)
    (fun x k _ u => ⟨k, (s x k).1, u⟩) h nofun
theorem kept (V : D.Valid) (p : Spells D ixs g) (laid : Covers g y.axes) (z : Spec.Ex) (s : ∀ x, H x → Is x D y (z.val x.W))
    (h : Tells (fun x => H x ∧ Named x n g y) l names R tabs post) :
    Tells H (.kept y n g :: l) (n :: names) (fun x => x.Zero (.leaf n ixs - z) ∧ R x) tabs post :=
  kept' laid (fun x k => ⟨(s x k).1, by simpa only [Both.Zero, Ex.val_sub, Ex.val_leaf] using (s x k).called_iff V p⟩) h
theorem weight (G : Plainly y) (b : Booked.has y.name n g) (h : Tells (fun x => H x ∧ Named x n g y) l names R tabs post) :
    Tells H (.weight y :: l) names R tabs post :=
  (cons (v := .weight y) (R := fun _ => True) trivial (fun _ _ => trivial) (fun _ _ _ => iff_true_intro ⟨trivial, fun _ _ _ => trivial⟩)
    (fun _ k u _ => ⟨k, G n g b, u n g (.inl b)⟩) h nofun).mono (fun _ => id) .rfl (fun _ _ => and_iff_right trivial) fun _ => id
theorem whole (V : D.Valid) {k} (le : k ≤ 94) (s : ∀ x, H x → Is x D y ((Spec.Ex.leaf n ixs).val x.W)) (h : Tells H l names R tabs post)
    (G : t.Good := by good_grid) (r : y.reach = 92 := by assumption) : Tells H (.whole t y k :: l) names
      (fun x => (x.Within (n, ixs, -2 ^ 94, 2 ^ 94) ∧ (x.honest → x.Within (n, ixs, -2 ^ k, 2 ^ k))) ∧ R x) tabs post :=
  cons (v := .whole t y k) trivial (fun x k => (s x k).1.1) (fun x m _ => (holds_iff (v := .whole t y k) trivial fun _ => G.live).trans <|
    (V.forall_iff fun _ _ u => (s x m).small_at u (by rw [bound_eq r]; split <;> omega)).trans <| by
      have := two_pow_le le; rw [bound_eq r]; cases x.honest <;> simp only [Both.Within, if_true, if_false, Bool.false_eq_true, false_imp_iff, and_true, true_imp_iff]
      exact (and_iff_right_of_imp fun w e o => by have := w e o; omega).symm) (fun _ k _ _ => k) h nofun
/-- An event that asks nothing. -/
theorem skip (p : v.name = none ∧ v.Laid ∧ v.Good ∧ ∀ x, v.Holds x) (h : Tells H l names R tabs post) : Tells H (v :: l) names R tabs post :=
  (cons (R := fun _ => True) p.2.1 (fun _ _ => p.2.2.1) (fun x _ _ => iff_true_intro (p.2.2.2 x)) (fun _ k _ _ => k) h
    (by rintro _ _ _ rfl; cases p.1)).mono (fun _ => id) (by simp [p.1]) (fun _ _ => and_iff_right trivial) fun _ => id
theorem enters {r c} (E : Enters t l r) (V : D.Valid) (s : ∀ x, H x → Sits x D t c) (h : Tells H l' names R tabs post) :
    Tells H (l ++ l') names (fun x => (∀ z ∈ r c, x.Zero z) ∧ R x) tabs post := by
  have q {p : Event → Prop} (a : ∀ u, p (.entry t u)) (b : ∀ u w, p (.clamps u w)) : ∀ v ∈ l, p v := fun v m => by
    obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := E.only v m; exacts [a _, b ..]
  have one {l : Log} (u : ∀ v ∈ l, v.name = none) (K) : Prescribed K tabs l := by
    induction l generalizing K with
    | nil => trivial
    | cons v l ih => exact ⟨(by rintro _ _ _ rfl; cases u _ List.mem_cons_self), ih (fun w m => u w (by simp [m])) _⟩
  have nm := q (p := (·.name = none)) (fun _ => rfl) fun _ _ => rfl
  refine append (K := H) (P := fun _ => True) (names := []) ⟨⟨by rw [List.filterMap_eq_nil_iff.2 nm], q (fun _ => trivial) fun _ _ => trivial,
    fun x k => E.good (s x k.1).1, fun x k _ => ?_, one nm _⟩, fun _ _ => trivial⟩ (fun _ => id) (fun _ => id)
    (h.mono (fun _ => And.left) .rfl (fun _ _ => .rfl) fun _ => id)
  have := V.forall_iff fun η e => E.means x D c η e (s x k)
  exact ⟨fun w z m e o => this.1 (fun η r v u => (w v u).2 η r (q (p := (·.live η)) (fun _ => (s x k).1.live) (fun _ _ => trivial) v u)) e o z m,
    fun w v u => ⟨q (p := (·.Kept x)) (fun _ => trivial) (fun _ _ => trivial) v u, fun η r _ => this.2 (fun e o z m => w z m e o) η r v u⟩⟩
theorem entry {r c p} (E : Enters t [.entry t p] r) (V : D.Valid) (s : ∀ x, H x → Sits x D t c) (h : Tells H l' names R tabs post) :
    Tells H (.entry t p :: l') names (fun x => (∀ z ∈ r c, x.Zero z) ∧ R x) tabs post := enters E V s h
end Tells
end Readable.Direct
