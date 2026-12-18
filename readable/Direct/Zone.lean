-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Values and constraints where a kind of block and the entries of its axes are live. -/
import Direct.Tells
import Direct.Varying
import Direct.Chunks
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Finset Function
/-- Whether a kind is on, and the live entries of Readable.bare axes. -/
structure Zone where
  (up : Prop) (live : Axis → ℕ → Prop)
def Dict.vars (D : Dict) : List Var := D.map (·.1)
variable [Setting] (Z : Zone) (x : Both) (D : Dict)
namespace Zone
def everywhere : Zone := ⟨True, fun _ _ => True⟩
/-- By the masks of these axes. -/
def of (up : Prop) (A : Axes) : Zone := ⟨up, fun v i => ∀ m, Bounds' A v m → m.On i⟩
def and (p : Prop) : Zone := { Z with up := Z.up ∧ p }
def Along (A : Axes) (η : Place) : Prop := ∀ v ∈ A, Z.live v (η v)
def In (η : Place) : Prop := Z.up ∧ Z.Along D.axes η
/-- These masks are 1 in the zone. -/
def Lights (B : Axis → Mask → Prop) : Prop := Z.up → ∀ v m, B v m → ∀ i < v.size, (v ∈ D.axes → Z.live v i) → m.On i
/-- The masks of A mark the zone. -/
def Spans (A : Axes) : Prop := Z.Lights D (Bounds' A) ∧ ∀ η, InRange η → Alive (many A) η → Z.In D η
/-- The masks of these axes are the zone's. -/
class Marks (A : Axes) : Prop where
  sized : Sized A ∧ ∀ a ∈ A, 1 < a.size ∨ a.masks = []
  same : Z.up → ∀ a ∈ A, ∀ i, (0 < a.size → i < a.size) → (Z.live { a with masks := [] } i ↔ ∀ m ∈ a.masks, m.On i)
/-- And they have its switch. -/
def Switched (A : Axes) : Prop := ∀ η, InRange η → Alive A η → Z.up
end Zone
/-- The values of a in the zone. -/
def Eqs (a : Tensor.V) (g : Env → ℤ) : Prop := a.Fair ∧ ∀ η e, Match D η e → Z.In D η → a.val x.θ η = g e
/-- The same, and its masks are 1 there. -/
def Zoned (a : Tensor.V) (g : Env → ℤ) : Prop := Eqs Z x D a g ∧ Z.Lights D a.Bears
/-- a is 0 where P holds. -/
def Off (a : Tensor.V) (P : Place → Prop) : Prop := a.Fair ∧ ∀ η, InRange η → P η → a.val x.θ η = 0
abbrev Dark (a : Tensor.V) (A : Axes) : Prop := Off x a fun η => Z.up ∧ ¬Z.Along A η
/-- γ tells whether the index v on A is live. -/
def Gate (v : Var) (A : Axes) (γ : Env → ℤ) : Prop := Z.up → ∀ η e, Match [(v, A)] η e → γ e = if Z.Along A η then 1 else 0
def SitsOn (t : Grid.V) (c : Spec.Cell) : Prop := (t.Fair ∧ Z.Lights D (Bounds' (Grid.sized.V t))) ∧
  ∀ η e, Match D η e → Z.In D η → ∀ k < t.table.width, t.at x.θ η k = c.bits x.W e k
/-- An atom on the axes A with their masks, and its name. -/
structure NamedOn (n : Nm) (g : List Axes) (A : Axes) (y : Atom.V) : Prop where
  (called : Called x n g y) (bounded : Bordered y A) (off : Off x y fun η => ¬Alive (many A) η)
def ZeroIn (f : Env → ℤ) : Prop := ∀ η e, Match D η e → Z.In D η → Spec.prime ∣ f e
def DeadOut (c : Spec.Cell) (w : ℕ) : Prop := ∀ η e, Match D η e → ¬Z.In D η → ∀ k < w, c.bits x.W e k = 0
/-- c x the tensor is f in the zone, and 0 outside. -/
def Defined (c : ℤ) (n : Nm) (ixs : List Spec.Ix) (f : Env → ℤ) : Prop :=
  ∀ η e, Match D η e → Spec.prime ∣ c * x.W n (vals e ixs) - if Z.In D η then f e else 0
/-- a has all masks of A. -/
def Wears (a : Tensor.V) (A : Axes) : Prop := a.Fair ∧ ∀ v m, Bounds' A v m → a.Bears v m
/-- y is a, where A is alive. -/
def Stores (y : Atom.V) (A : Axes) (a : Tensor.V) : Prop := Bordered y A ∧ ∀ θ f, Val a θ f → Val y θ fun η => ind (Alive (many A) η) * f η
variable {Z x D} {Y : Zone} {E : Dict} {a b : Tensor.V} {f g γ : Env → ℤ} {t : Grid.V} {c : Spec.Cell} {A B : Axes} {v : Var} {y : Atom.V}
  {η : Place} {e : Env} {n : Nm} {groups : List Axes} {ixs : List Spec.Ix} {k first : ℕ} {P Q : Place → Prop} {p : Prop}

theorem zip_bare_sizes (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) : ∀ p ∈ (Readable.bare A).zip (Readable.bare B), p.1.size = p.2.size := by
  simp only [Readable.bare, List.zip_map, List.forall_mem_map]; exact s
theorem _root_.Readable.Tensor.V.Fair.add (h : a.Fair) (h' : b.Fair) : (a + b).Fair := ((Val.self (θ := 0) h).add (.self h')).1
theorem _root_.Readable.Tensor.V.Fair.mul (h : a.Fair) (h' : b.Fair) : (a * b).Fair := ((Val.self (θ := 0) h).mul (.self h')).1
theorem _root_.Readable.Tensor.V.Fair.neg (h : a.Fair) : (-a).Fair := (Val.self (θ := 0) h).neg.1
theorem _root_.Readable.Tensor.V.Fair.sub (h : a.Fair) (h' : b.Fair) : (a - b).Fair := h.add h'.neg
theorem _root_.Readable.Tensor.V.Fair.pow (h : a.Fair) : (a ^ k).Fair := (HasOn.self (θ := 0) h).pow.1
theorem _root_.Readable.Tensor.V.Fair.ofNat : (OfNat.ofNat k : Tensor.V).Fair := (Has.ofNat (θ := 0)).1.1
theorem _root_.Readable.Tensor.V.Fair.natCast : (k : Tensor.V).Fair := (Has.natCast (θ := 0)).1.1
theorem _root_.Readable.Tensor.V.Fair.intCast {z : ℤ} : (z : Tensor.V).Fair := (Has.intCast (θ := 0)).1.1
theorem _root_.Readable.Tensor.V.Fair.scaled (h : a.Fair) : (Tensor.scaled.V (2 ^ k) a).Fair := ((Val.self (θ := 0) h).scaled (by simp)).1
theorem _root_.Readable.Tensor.V.Fair.div (h : a.Fair) : (a / (2 ^ k : ℕ)).Fair := ((Val.self (θ := 0) h).div (by simpa using pow_ne_zero _ two_ne)).1
theorem _root_.Readable.Tensor.V.Fair.summed (h : a.Fair) (p : Proper (Readable.bare A)) : (Tensor.summed.V a A).Fair := summed_bare (a := a) ▸ ((Val.self (θ := 0) h).summed p.1 p.2.1).1
theorem _root_.Readable.Tensor.V.Fair.rename (h : a.Fair) (p : Bare (Readable.bare A)) (q : Bare (Readable.bare B)) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) : (Tensor.rename.V a A B).Fair :=
  rename_bare (a := a) ▸ ((Val.self (θ := 0) h).rename p q (zip_bare_sizes s)).1
theorem _root_.Readable.Tensor.V.Fair.fix (h : a.Fair) (p : Proper (Readable.bare A)) (u : Fitted A) : (Tensor.fix.V a A k).Fair := ((Val.self (θ := 0) h).fix p u).1
theorem _root_.Readable.Tensor.V.Fair.named (h : a.Fair) {name all} : (Tensor.named.V a name (Tensor.sized.V a all) false : Tensor.V).Fair := (Val.self (θ := 0) h).named'.1
theorem _root_.Readable.Tensor.V.Fair.confined (h : a.Fair) (u : Fitted A) : (Tensor.on.V a A).Fair := ((Val.self (θ := 0) h).within u).1
theorem _root_.Readable.Tensor.V.Fair.number (G : t.Fair) {l} : (Grid.number.V t l).Fair := (val_form (θ := 0) G.axes G.masks ⟨by simp, fun p => by split <;> simp⟩).1
theorem _root_.Readable.Tensor.V.Fair.run (G : t.Fair) : (t.run first k).Fair := .number G
theorem _root_.Readable.Tensor.V.Fair.field (G : t.Fair) {key} : (Grid.field.V t key).Fair := .number G
theorem _root_.Readable.Tensor.V.Fair.added {l} (h : ∀ a ∈ l, a.Fair) : (added.V l).Fair := List.foldlRecOn l _ .ofNat fun _ p a m => p.add (h a m)
theorem _root_.Readable.Tensor.V.Fair.weighed {cs : List ℤ} {l} (h : ∀ a ∈ l, a.Fair) : (weighed.V cs l).Fair := .added fun a m => by
  obtain ⟨i, _, rfl⟩ := List.getElem_of_mem m; simpa using Tensor.V.Fair.intCast.mul (h _ (List.getElem_mem _))
theorem _root_.Readable.Tensor.V.Fair.stores (s : Stores y A a) (h : a.Fair) : (y : Tensor.V).Fair := (s.2 0 _ (.self h)).1
theorem _root_.Readable.Tensor.V.Fair.shows {φ} (h : ShowsOn y A φ) : (y : Tensor.V).Fair := (h.2 0).1
theorem _root_.Readable.Tensor.V.Fair.shows' {φ} (h : Shows y A φ) : (y : Tensor.V).Fair := (h.2 0).1.1
namespace Zone
instance : Z.Marks [] := ⟨⟨⟨nofun, nofun⟩, nofun⟩, fun _ => nofun⟩
instance [Z.Marks A] [Z.Marks B] : Z.Marks (A ++ B) := let ⟨⟨⟨a, b⟩, c⟩, d⟩ := ‹Z.Marks A›; let ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := ‹Z.Marks B›
  ⟨⟨⟨fitted_append.2 ⟨a, a'⟩, List.forall_mem_append.2 ⟨b, b'⟩⟩, List.forall_mem_append.2 ⟨c, c'⟩⟩, fun u => List.forall_mem_append.2 ⟨d u, d' u⟩⟩
instance {u w} [Z.Marks [u]] [Z.Marks (w :: A)] : Z.Marks (u :: w :: A) := inferInstanceAs (Z.Marks ([u] ++ w :: A))
instance [Z.Marks A] : (Z.and p).Marks A := let ⟨a, d⟩ := ‹Z.Marks A›; ⟨a, fun u => d u.1⟩
theorem Marks.sub [Z.Marks A] (s : B ⊆ A) : Z.Marks B := let ⟨⟨⟨a, b⟩, c⟩, d⟩ := ‹Z.Marks A›
  ⟨⟨⟨a.sub s, fun v m => b v (s m)⟩, fun v m => c v (s m)⟩, fun u v m => d u v (s m)⟩
theorem Marks.bare (b : Bare A) (l : ∀ v ∈ A, ∀ i, Z.live v i) : Z.Marks A := ⟨⟨b.sized, fun a m => .inr (b a m).2⟩,
  fun _ a m i _ => by rw [unmask (b a m).2]; simp [l a m, (b a m).2]⟩
theorem Marks.of (s : Sized A ∧ ∀ a ∈ A, 1 < a.size ∨ a.masks = []) (n : (Readable.bare A).Nodup) : (Zone.of p A).Marks A :=
  ⟨s, fun _ a k i _ => ⟨fun h m c => h m ⟨a, k, rfl, c⟩, fun h m ⟨w, j, e, c⟩ => h m (List.inj_on_of_nodup_map n j k e ▸ c)⟩⟩
theorem Marks.apart (b : Bare B) (n : ∀ v ∈ B, v ∉ Readable.bare A) : (Zone.of p A).Marks B :=
  .bare b fun v k _ _ ⟨_, j, e, _⟩ => (n v k (e ▸ mem_bare j)).elim
/-- One more mask, which is 1 if the zone is on. -/
theorem Marks.switch {u m} [Z.Marks [u]] (big : 1 < u.size) (fits : m.Fits u.size) (h : Z.up → ∀ i < u.size, m.On i) :
    Z.Marks [{ u with masks := u.masks ++ [m] }] := by
  obtain ⟨⟨⟨a, b⟩, -⟩, d⟩ := ‹Z.Marks [u]›
  refine ⟨⟨⟨List.forall_mem_singleton.2 (List.forall_mem_append.2 ⟨a u (.head _), List.forall_mem_singleton.2 fits⟩), List.forall_mem_singleton.2 (b u (.head _))⟩,
    List.forall_mem_singleton.2 (.inl big)⟩, fun o => List.forall_mem_singleton.2 fun i l => (d o u (.head _) i l).trans ?_⟩
  simp only [List.forall_mem_append, List.forall_mem_singleton]; exact (and_iff_left (h o i (l (Nat.zero_lt_of_lt big)))).symm
theorem Marks.alive [Z.Marks A] : Alive (many A) η ↔ Alive A η := alive_many (Marks.sized Z).2
theorem Marks.along [Z.Marks A] (o : Z.up) (r : InRange η) : Z.Along (Readable.bare A) η ↔ Alive A η :=
  List.forall_mem_map.trans (forall₂_congr fun a k => Marks.same o a k _ (r { a with masks := [] }))
theorem lights [Z.Marks A] (s : ∀ u ∈ Readable.bare A, u ∈ D.axes ∨ ∀ i, Z.live u i) : Z.Lights D (Bounds' A) := by
  rintro o _ m ⟨w, k, rfl, c⟩ i l h; exact (Marks.same o w k i fun _ => l).1 ((s _ (mem_bare k)).elim h (· i)) m c
theorem spans [Z.Marks A] (w : Z.Switched A) (s : ∀ u, (u ∈ Readable.bare A ↔ u ∈ D.axes) ∨ ∀ i, Z.live u i) : Z.Spans D A :=
  ⟨lights fun u k => (s u).imp_left (·.1 k), fun η r h => have h := (Marks.alive (Z := Z)).1 h; have o := w η r h
    ⟨o, fun u k => (s u).elim (fun e => (Marks.along o r).2 h u (e.2 k)) (· _)⟩⟩
theorem spans_perm [Z.Marks A] (w : Z.Switched A) (s : (Readable.bare A).Perm D.axes) : Z.Spans D A := spans w fun _ => .inl s.mem_iff
theorem Switched.mono (h : Z.Switched A) (s : A ⊆ B) : Z.Switched B := fun η r a => h η r (a.sub s)
theorem _root_.Readable.Direct.Dict.axes_mono (s : D ⊆ E) : D.axes ⊆ E.axes := fun _ k => let ⟨q, a, b⟩ := List.mem_flatMap.1 k; List.mem_flatMap.2 ⟨q, s a, b⟩
theorem Lights.mono {C C' : Axis → Mask → Prop} (h : Z.Lights D C) (s : D ⊆ E) (u : ∀ v m, C' v m → C v m) : Z.Lights E C' :=
  fun o v m c i l k => h o v m (u v m c) i l fun j => k (Dict.axes_mono s j)
theorem In.mono (h : Z.In E η) (s : D ⊆ E) : Z.In D η := ⟨h.1, fun v k => h.2 v (Dict.axes_mono s k)⟩
theorem Spans.iff (h : Z.Spans D A) (pos : ∀ v ∈ A, 0 < v.size) (r : InRange η) : (Alive A η ↔ Z.In D η) ∧ (Alive (many A) η ↔ Z.In D η) :=
  have k (i : Z.In D η) : Alive A η := fun w j m c => h.1 i.1 _ m ⟨w, j, rfl, c⟩ _ (r { w with masks := [] } (pos w j)) (i.2 _)
  ⟨⟨fun a => h.2 η r a.many, k⟩, h.2 η r, fun i => (k i).many⟩
theorem Spans.among (h : Z.Spans D A) (s : ∀ u ∈ A, u.masks ≠ [] → { u with masks := [] } ∈ B) : Z.Spans D (among A B) :=
  ⟨h.1.mono (fun _ => id) fun _ _ ⟨w, j, c⟩ => ⟨w, (List.mem_filter.1 j).1, c⟩, fun η r a => h.2 η r fun w j m c => let ⟨j, big⟩ := List.mem_filter.1 j
    a w (List.mem_filter.2 ⟨List.mem_filter.2 ⟨j, by simpa using s w j (List.ne_nil_of_mem c)⟩, big⟩) m c⟩
/-- Y lies in Z, on the axes of D. -/
def Inside (Y Z : Zone) (D : Dict) : Prop := Y.up → Z.up ∧ ∀ v ∈ D.axes, ∀ i < v.size, Y.live v i → Z.live v i
theorem inside_and : (Z.and p).Inside Z D := fun h => ⟨h.1, fun _ _ _ _ => id⟩
end Zone
theorem Gate.free (l : ∀ u ∈ A, ∀ i, Z.live u i) : Gate Z v A fun _ => 1 := fun _ _ _ _ => (if_pos fun u k => l u k _).symm

namespace Off
theorem mono (h : Off x a P) (s : ∀ η, InRange η → Q η → P η) : Off x a Q := ⟨h.1, fun η r q => h.2 η r (s η r q)⟩
theorem or (h : Off x a P) (h' : Off x a Q) : Off x a fun η => P η ∨ Q η := ⟨h.1, fun η r q => q.elim (h.2 η r) (h'.2 η r)⟩
theorem left (h : Off x a P) (G : b.Fair) : Off x (a * b) P := ⟨((Val.self (θ := 0) h.1).mul (.self G)).1, fun η r q => mul_zero_of h.1 G r (.inl (h.2 η r q))⟩
theorem right (G : a.Fair) (h : Off x b P) : Off x (a * b) P := ⟨((Val.self (θ := 0) G).mul (.self h.1)).1, fun η r q => mul_zero_of G h.1 r (.inr (h.2 η r q))⟩
theorem add (h : Off x a P) (h' : Off x b P) : Off x (a + b) P :=
  ⟨((Val.self (θ := 0) h.1).add (.self h'.1)).1, fun η r q => add_zero_of h.1 h'.1 r (h.2 η r q) (h'.2 η r q)⟩
theorem of {φ} (k : Val a x.θ φ) (s : ∀ η, InRange η → P η → φ η = 0) : Off x a P := ⟨k.1, fun η r q => (k.2 η r).trans (s η r q)⟩
theorem neg (h : Off x a P) : Off x (-a) P := of (Val.self h.1).neg fun η r q => by simp [h.2 η r q]
theorem sub (h : Off x a P) (h' : Off x b P) : Off x (a - b) P := h.add h'.neg
theorem scaled (h : Off x a P) : Off x (Tensor.scaled.V (2 ^ k) a) P := of ((Val.self h.1).scaled (by simp)) fun η r q => by simp [h.2 η r q]
theorem added {l} (h : ∀ a ∈ l, Off x a P) : Off x (added.V l) P := by
  have {b} (h' : Off x b P) : Off x (l.foldl (· + ·) b) P := by
    induction l generalizing b with
    | nil => exact h'
    | cons a l ih => exact ih (fun c m => h c (.tail _ m)) (h'.add (h a (.head _)))
  exact this (of (Has.ofNat (n := 0)).val fun _ _ _ => by simp)
theorem summed (h : Off x a P) (p : Proper (Readable.bare A)) (s : ∀ η ξ, (∀ u ∉ Readable.bare A, ξ u = η u) → Q η → P ξ) : Off x (Tensor.summed.V a A) Q :=
  summed_bare ▸ of ((Val.self h.1).summed p.1 p.2.1) fun η r q => (sumOn_congr r fun ξ k e => by rw [h.2 ξ k (s η ξ e q), mul_zero]).trans sumOn_zero
theorem rename (h : Off x a P) (p : Bare (Readable.bare A)) (q : Bare (Readable.bare B)) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) :
    Off x (Tensor.rename.V a A B) fun η => P (η ∘ newName (Readable.bare A) (Readable.bare B)) :=
  have s : ∀ p ∈ (Readable.bare A).zip (Readable.bare B), p.1.size = p.2.size := by rw [Readable.bare, Readable.bare, List.zip_map]; exact List.forall_mem_map.2 s
  rename_bare ▸ of ((Val.self h.1).rename p q s) fun η r k => h.2 _ (r.newName s) k
theorem form {φ} (G : a.Fair) (h : Tensor.form?.V a = some (t, φ)) : Off x a (¬t.live ·) := ⟨G, fun _ r => G.form_dead h r⟩
theorem run (G : t.Fair) (w : first + k ≤ t.table.width) : Off x (t.run first k) (¬t.live ·) := form (Val.run (θ := 0) G w).1 form?_form
theorem shows {φ} (h : ShowsOn y A φ) : Off x y (¬Alive A ·) := of (h.2 _) fun _ _ q => by rw [ind_neg q, zero_mul]
theorem stores (h : Stores y A a) (G : a.Fair) : Off x y (¬Alive (many A) ·) := of (h.2 _ _ (.self G)) fun _ _ q => by rw [ind_neg q, zero_mul]
theorem stores' (h : Stores y A a) (o : Off x a P) : Off x y P := of (h.2 _ _ (.self o.1)) fun η r q => by rw [o.2 η r q, mul_zero]
/-- From masks to the zone: on its axes, and if it is off. -/
theorem dark [Z.Marks A] (h : Off x a (¬Alive (many A) ·)) (s : ∀ u ∈ B, u ∈ Readable.bare A ∨ ∀ i, Z.live u i) : Dark Z x a B :=
  h.mono fun _ r q a => q.2 fun u k => (s u k).elim ((Zone.Marks.along q.1 r).2 ((Zone.Marks.alive (Z := Z)).1 a) u) (· _)
theorem dark' [Z.Marks A] (h : Off x a (¬Alive A ·)) (s : ∀ u ∈ B, u ∈ Readable.bare A ∨ ∀ i, Z.live u i) : Dark Z x a B :=
  dark (h.mono fun _ _ q a => q a.many) s
theorem shut [Z.Marks A] (h : Off x a (¬Alive (many A) ·)) (w : Z.Switched A) : Off x a fun _ => ¬Z.up := h.mono fun η r q a => q (w η r ((Zone.Marks.alive (Z := Z)).1 a))
theorem shut' (h : Off x a (¬Alive A ·)) (w : Z.Switched A) : Off x a fun _ => ¬Z.up := h.mono fun η r q a => q (w η r a)
end Off
theorem Dark.free (G : a.Fair) (l : ∀ u ∈ A, ∀ i, Z.live u i) : Dark Z x a A := ⟨G, fun _ _ q => (q.2 fun u k => l u k _).elim⟩
theorem Dark.append (h : Dark Z x a A) (h' : Dark Z x a B) : Dark Z x a (A ++ B) :=
  (h.or h').mono fun _ _ q => (not_and_or.1 (mt List.forall_mem_append.2 q.2)).imp (⟨q.1, ·⟩) (⟨q.1, ·⟩)
/-- A form of the table. -/
def FormOn (t : Grid.V) (a : Tensor.V) : Prop := ∃ φ, Tensor.form?.V a = some (t, φ)
def Numeral (a : Tensor.V) : Prop := ∃ c, Tensor.number?.V a = some c
theorem Numeral.ofNat : Numeral (OfNat.ofNat k) := ⟨_, number?_number⟩
theorem Numeral.natCast : Numeral (k : Tensor.V) := ⟨_, number?_number⟩
theorem Numeral.intCast {z : ℤ} : Numeral (z : Tensor.V) := ⟨_, number?_number⟩
theorem Numeral.add (h : Numeral a) (h' : Numeral b) : Numeral (a + b) := by
  obtain ⟨c, x⟩ := h; obtain ⟨d, y⟩ := h'
  rw [show a + b = Tensor.add.V a b from rfl, Tensor.add.V, x, y]; exact ⟨_, number?_number⟩
theorem Numeral.mul (h : Numeral a) (h' : Numeral b) : Numeral (a * b) := by
  obtain ⟨c, x⟩ := h; obtain ⟨d, y⟩ := h'
  obtain rfl | ⟨rfl, -⟩ := number?_some x <;> obtain rfl | ⟨rfl, -⟩ := number?_some y <;> exact ⟨_, rfl⟩
theorem Numeral.neg (h : Numeral a) : Numeral (-a) := h.mul ⟨_, number?_number⟩
theorem Numeral.sub (h : Numeral a) (h' : Numeral b) : Numeral (a - b) := h.add h'.neg
theorem Numeral.pow (h : Numeral a) : Numeral (a ^ k) := by
  induction k with
  | zero => exact ⟨_, number?_number⟩
  | succ k ih => rw [pow_succ_eq]; exact ih.mul h
namespace FormOn
theorem run : FormOn t (t.run first k) := ⟨_, form?_form⟩
theorem add (h : FormOn t a) (h' : FormOn t b) : FormOn t (a + b) := by
  obtain ⟨φ, x⟩ := h; obtain ⟨ψ, y⟩ := h'
  rw [show a + b = Tensor.add.V a b from rfl, Tensor.add.V, x, y, number?_form x, number?_form y]
  simp only [axes_of_form x, axes_of_form y, beq_self_eq_true, Bool.and_self, Option.map]; exact ⟨_, form?_form⟩
theorem shift (h : FormOn t a) (h' : Numeral b) : FormOn t (a + b) ∧ FormOn t (b + a) ∧ FormOn t (a - b) ∧ FormOn t (b - a) ∧ FormOn t (a * b) ∧ FormOn t (b * a) := by
  have k {a b} (h : FormOn t a) (h' : Numeral b) : (FormOn t (a + b) ∧ FormOn t (b + a)) ∧ FormOn t (a * b) ∧ FormOn t (b * a) := by
    obtain ⟨φ, x⟩ := h; obtain ⟨c, y⟩ := h'
    have no : Tensor.form?.V b = none := by obtain rfl | ⟨rfl, -⟩ := number?_some y <;> rfl
    rw [show a + b = Tensor.add.V a b from rfl, show b + a = Tensor.add.V b a from rfl, show a * b = Tensor.mul.V a b from rfl,
      show b * a = Tensor.mul.V b a from rfl, Tensor.add.V, Tensor.add.V, Tensor.mul.V, Tensor.mul.V, x, y, number?_form x, no]
    exact ⟨⟨⟨_, form?_form⟩, _, form?_form⟩, ⟨_, form?_form⟩, _, form?_form⟩
  exact ⟨(k h h').1.1, (k h h').1.2, (k h h'.neg).1.1, (k (k h ⟨_, number?_number⟩).2.1 h').1.2, (k h h').2⟩
theorem neg (h : FormOn t a) : FormOn t (-a) := (h.shift ⟨_, number?_number⟩).2.2.2.2.1
theorem sub (h : FormOn t a) (h' : FormOn t b) : FormOn t (a - b) := h.add h'.neg
theorem off (h : FormOn t a) (G : a.Fair) : Off x a (¬t.live ·) := let ⟨_, h⟩ := h; .form G h
theorem wears (h : FormOn t a) (G : a.Fair) : Wears a (Grid.sized.V t) := let ⟨_, h⟩ := h; ⟨G, fun v m => (((Val.self (θ := 0) G).of_form h).2.2.1 v m).2⟩
theorem axes (h : FormOn t a) : a.axes = Grid.axes.V t ∧ a.terms.length = 1 := by
  obtain ⟨_, h⟩ := h; obtain ⟨_, -, rfl⟩ := form?_some h; exact ⟨rfl, rfl⟩
end FormOn
namespace Wears
theorem atom (h : Bordered y A) (G : (y : Tensor.V).Fair) : Wears y A := ⟨G, fun _ _ => h.bears.2⟩
theorem left (h : Wears a A) (G : b.Fair) : Wears (a + b) A ∧ Wears (a - b) A := ⟨⟨h.1.add G, fun v m k => (bears_add h.1 G).2 (.inl (h.2 v m k))⟩, h.1.sub G, fun v m k => (bears_sub h.1 G).2 (.inl (h.2 v m k))⟩
theorem right (G : a.Fair) (h : Wears b A) : Wears (a + b) A ∧ Wears (a - b) A := ⟨⟨G.add h.1, fun v m k => (bears_add G h.1).2 (.inr (h.2 v m k))⟩, G.sub h.1, fun v m k => (bears_sub G h.1).2 (.inr (h.2 v m k))⟩
theorem mul (h : Wears a A) (G : b.Fair) (one : a.terms.length = 1 ∨ Tensor.reads.V a = [] ∨ Tensor.reads.V b = []) (ne : b.terms ≠ []) :
    Wears (a * b) A ∧ Wears (b * a) A := by
  have k v m (k : Bounds' A v m) : (a * b).Bears v m ∧ (b * a).Bears v m := one.elim (fun o => Tensor.V.Shares.mul ⟨h.2 v m k, fun s i _ => by
    obtain ⟨-, s', j, l⟩ := h.2 v m k; obtain ⟨u, e⟩ := List.length_eq_one_iff.1 o
    rw [e, List.mem_singleton] at i j; exact i ▸ j ▸ l⟩ h.1 G ne) ((h.2 v m k).mul h.1 G ne)
  exact ⟨⟨h.1.mul G, fun v m b => (k v m b).1⟩, G.mul h.1, fun v m b => (k v m b).2⟩
theorem summed (h : Wears a A) (p : Proper (Readable.bare B)) (s : ∀ u ∈ A, u.masks ≠ [] → { u with masks := [] } ∉ Readable.bare B) : Wears (Tensor.summed.V a B) A := ⟨h.1.summed p, fun v m k => summed_bare (a := a) ▸ (bears_summed p.2.1).2 ⟨h.2 v m k,
    let ⟨w, i, e, j⟩ := k; e ▸ s w i (List.ne_nil_of_mem j)⟩⟩
theorem append (h : Wears a A) (h' : Wears a B) : Wears a (A ++ B) := ⟨h.1, fun v m ⟨w, i, k⟩ => (List.mem_append.1 i).elim (h.2 v m ⟨w, ·, k⟩) (h'.2 v m ⟨w, ·, k⟩)⟩
theorem mono (h : Wears a A) (s : ∀ v m, Bounds' B v m → Bounds' A v m) : Wears a B := ⟨h.1, fun v m k => h.2 v m (s v m k)⟩
theorem nil (G : a.Fair) (u : Unmasked A) : Wears a A := ⟨G, fun _ _ k => (u.bounds k).elim⟩
theorem sub (h : Wears a A) (s : B ⊆ A) : Wears a B := h.mono fun _ _ ⟨w, i, k⟩ => ⟨w, s i, k⟩
theorem cons {u} (h : Wears a [u]) (h' : Wears a B) : Wears a (u :: B) := h.append h'
theorem neg (h : Wears a A) : Wears (-a) A := ⟨h.1.neg, fun v m k => (bears_neg h.1).2 (h.2 v m k)⟩
theorem scaled (h : Wears a A) : Wears (Tensor.scaled.V (2 ^ k) a) A := ⟨h.1.scaled, fun v m b => bears_scaled.2 ⟨by simp, h.2 v m b⟩⟩
theorem run (G : t.Fair) : Wears (t.run first k) (Grid.sized.V t) := FormOn.run.wears (.run G)
theorem named (h : NamedOn x n groups A y) : Wears y A := atom h.bounded h.off.1
theorem stores (h : Stores y A a) (G : a.Fair) : Wears y A := atom h.1 (.stores h G)
theorem shows {φ} (h : ShowsOn y A φ) : Wears y A := atom h.1.1 (.shows h)
end Wears

theorem Match.lt (m : Match D η e) {u} (k : u ∈ D.axes) : η u < u.size :=
  let ⟨q, a, b⟩ := List.mem_flatMap.1 k; m.range u (pos_of_volume (by rw [(m.same q a).2]; omega) u b)
theorem Zone.Inside.at (s : Y.Inside Z D) (m : Match D η e) (i : Y.In D η) : Z.In D η := ⟨(s i.1).1, fun u k => (s i.1).2 u k _ (m.lt k) (i.2 u k)⟩
theorem Zone.Lights.within {C} (l : Z.Lights D C) (s : Y.Inside Z D) : Y.Lights D C :=
  fun up u m b i lt o => l (s up).1 u m b i lt fun k => (s up).2 u k i lt (o k)
theorem Zone.Lights.alive' (l : Z.Lights D (Bounds' A)) (p : ∀ u ∈ Readable.bare A, 0 < u.size) (r : InRange η) (i : Z.In D η) : Alive A η :=
  fun u k m c => l i.1 _ m ⟨u, k, rfl, c⟩ _ (r _ (p _ (mem_bare k))) (i.2 _)
theorem Zone.Lights.live (l : Z.Lights D (Bounds' (Grid.sized.V t))) (G : t.Fair) (r : InRange η) (i : Z.In D η) : t.live η :=
  l.alive' (by rw [Grid.sized.V, bare_masked, G.axes.2.1.unmasked.bare]; exact G.axes.2.2) r i
namespace Eqs
theorem congr (h : Eqs Z x D a f) (s : ∀ η e, Match D η e → Z.In D η → f e = g e) : Eqs Z x D a g := ⟨h.1, fun η e m i => s η e m i ▸ h.2 η e m i⟩
theorem of {φ} (k : Val a x.θ φ) (s : ∀ η e, Match D η e → Z.In D η → φ η = g e) : Eqs Z x D a g := ⟨k.1, fun η e m i => (k.2 η m.range).trans (s η e m i)⟩
theorem val (h : Eqs Z x D a f) : Val a x.θ (a.val x.θ) := .self h.1
theorem mono (h : Eqs Z x D a f) (s : D ⊆ E) : Eqs Z x E a f := ⟨h.1, fun η e m i => h.2 η e (m.mono s) (i.mono s)⟩
theorem inside (h : Eqs Z x D a f) (s : Y.Inside Z D) : Eqs Y x D a f := ⟨h.1, fun η e m i => h.2 η e m (s.at m i)⟩
theorem called (G : a.Fair) (h : Called x n groups a) (s : Spells D ixs groups) : Eqs Z x D a ((Spec.Ex.leaf n ixs).val x.W) := ⟨G, fun η e m _ => by
  rw [h η m.range, Ex.val_leaf, s η e m]⟩
/-- Sums and products of tensors from several zones. -/
theorem no_number (h : a.axes ≠ []) : Tensor.number?.V a = none := Option.eq_none_iff_forall_ne_some.2 fun _ k => h (axes_of_number k)
theorem add (h : Eqs Z x D a f) (h' : Eqs Z x D b g) (ne : a.axes ≠ [] ∧ b.axes ≠ []) : Eqs Z x D (a + b) fun e => f e + g e := 
  of (h.val.add' h'.val (.inl (no_number ne.1)) (.inl (no_number ne.2))) fun η e m i => by simp [h.2 η e m i, h'.2 η e m i]
theorem neg (h : Eqs Z x D a f) : Eqs Z x D (-a) fun e => -f e := of h.val.neg fun η e m i => by simp [h.2 η e m i]
theorem sub (h : Eqs Z x D a f) (h' : Eqs Z x D b g) (ne : a.axes ≠ [] ∧ b.axes ≠ []) : Eqs Z x D (a - b) fun e => f e - g e := 
  h.add h'.neg ⟨ne.1, let ⟨_, k⟩ := List.exists_mem_of_ne_nil _ ne.2; List.ne_nil_of_mem (mem_neg.2 k)⟩
/-- No number but 0. -/
def _root_.Readable.Direct.Unnumbered (a : Tensor.V) : Prop := ∀ c ∈ Tensor.number?.V a, c = 0
theorem add' (h : Eqs Z x D a f) (h' : Eqs Z x D b g) (ne : Unnumbered a ∧ Unnumbered b) : (Eqs Z x D (a + b) fun e => f e + g e) ∧ Unnumbered (a + b) := by
  have z {a b : Tensor.V} {η} (G : a.Fair) (u : Unnumbered a) (r : InRange η) : ind (a.Counts b η) * a.val x.θ η = a.val x.θ η := ind_mul fun o => by
    obtain ⟨c, k⟩ := Option.ne_none_iff_exists'.1 (Classical.not_imp.1 o).1
    rw [((Val.self G).of_number k).2.2 η r, u c k, Rat.cast_zero]
  refine ⟨of (h.val.add h'.val) fun η e m i => by rw [z h.1 ne.1 m.range, z h'.1 ne.2 m.range]; simp [h.2 η e m i, h'.2 η e m i], fun c k => ?_⟩
  have A := List.eq_nil_iff_forall_not_mem.1 (axes_of_number k); simp only [mem_add, not_or, forall_and, ← List.eq_nil_iff_forall_not_mem] at A
  have two {a b : Tensor.V} {A} (p : a.axes = []) (q : b.axes = []) (u : Unnumbered a) (w : Unnumbered b)
      (k : Tensor.number?.V ⟨A, a.terms ++ b.terms⟩ = some c) : c = 0 := by
    obtain k | k := number?_some k; swap; · exact k.2
    obtain ⟨_, s⟩ := a; obtain ⟨_, t⟩ := b; cases p; cases q
    obtain ⟨-, rfl⟩ | ⟨rfl, -⟩ := List.append_eq_singleton_iff.1 (Tensor.V.mk.inj k).2; exacts [w c rfl, u c rfl]
  replace k : Tensor.number?.V (a + b) = some c := k
  obtain ⟨p, q, y, w, e⟩ | ⟨_, _, _, -, e⟩ | ⟨_, -, e⟩ | ⟨_, _, _, _, -, -, -, -, e⟩ | e := add_cases a b <;> rw [e] at k
  · rw [number?_number, ne.1 p y, ne.2 q w] at k; simpa using k.symm
  · simp [number?_form form?_form] at k
  · exact two A.2 A.1 ne.2 ne.1 k
  · simp [number?_form form?_form] at k
  · exact two A.1 A.2 ne.1 ne.2 k
theorem zero_add (h : Eqs Z x D a f) : Eqs Z x D (0 + a) f ∧ Eqs Z x D (a + 0) f := by
  have z : Val 0 x.θ fun _ => 0 := (Has.ofNat (n := 0)).val.congr (by simp)
  have n : Tensor.form?.V 0 = none := by show Tensor.form?.V (Tensor.number.V _) = _; simp [Tensor.number.V, Tensor.form?.V]
  exact ⟨of (z.add h.val) fun η e m i => by simp [Tensor.V.Counts, n, h.2 η e m i], of (h.val.add z) fun η e m i => by simp [Tensor.V.Counts, n, h.2 η e m i]⟩
theorem mul (h : Eqs Z x D a f) (h' : Eqs Z x D b g) (o : Tensor.reads.V a = [] ∨ Tensor.reads.V b = [] ∨ a.terms.length ≤ 1 ∧ b.terms.length ≤ 1) :
    Eqs Z x D (a * b) fun e => f e * g e := of (h.val.mul' h'.val o) fun η e m i => by simp [h.2 η e m i, h'.2 η e m i]
theorem added {l fs} (h : List.Forall₂ (Eqs Z x D) l fs) (ne : ∀ a ∈ l, a.axes ≠ []) : Eqs Z x D (added.V l) fun e => (fs.map (· e)).sum := by
  have {b g} (h' : Eqs Z x D b g) (u : Unnumbered b) : Eqs Z x D (l.foldl (· + ·) b) fun e => g e + (fs.map (· e)).sum := by
    induction h generalizing b g with
    | nil => simpa using h'
    | cons p _ ih =>
      have := h'.add' p ⟨u, fun c k => (ne _ (.head _) (axes_of_number k)).elim⟩
      exact (ih (fun a k => ne a (.tail _ k)) this.1 this.2).congr fun _ _ _ _ => by simp [add_assoc]
  exact (this (g := fun _ => 0) (of (Has.ofNat (n := 0)).val (by simp)) fun c k => by
    simpa using (Option.some.inj ((number?_number (c := (0 : ℕ))).symm.trans k)).symm).congr fun _ _ _ _ => by simp
/-- A part that has a switch of its own. -/
theorem switched (h : Eqs (Z.and p) x D a f) (o : Off x a fun _ => ¬p) (s : ∀ e, Ok e → γ e = if p then 1 else 0) : Eqs Z x D a fun e => γ e * f e := ⟨h.1, fun η e m i => by
  by_cases c : p
  · simp [s e m.ok, c, h.2 η e m ⟨⟨i.1, c⟩, i.2⟩]
  · simp [s e m.ok, c, o.2 η m.range c]⟩
/-- On all entries of the axes A. -/
theorem gated (h : Eqs Z x D a f) (m : (v, A) ∈ D) (o : Dark Z x a A) (s : Gate Z v A γ)
    (u : Y.up → Z.up ∧ ∀ w ∈ D.axes, w ∉ A → ∀ i < w.size, Y.live w i → Z.live w i) : Eqs Y x D a fun e => γ e * f e := ⟨h.1, fun η e k i => by
  have up := (u i.1).1; dsimp only; rw [s up η e (k.mono (by simpa using m))]
  by_cases c : Z.Along A η
  · simp [c, h.2 η e k ⟨up, fun w j => (em (w ∈ A)).elim (c w) fun o => (u i.1).2 w j o _ (k.lt j) (i.2 w j)⟩]
  · simp [c, o.2 η k.range ⟨up, c⟩]⟩
theorem stores (h : Eqs Z x D a f) (s : Stores y A a) (l : Z.Lights D (Bounds' A)) : Zoned Z x D y f := ⟨of (s.2 _ _ h.val) fun η e m i => by
  rw [ind_pos (l.alive' s.1.1.2.2.2 m.range i).many, one_mul, h.2 η e m i], l.mono (List.Subset.refl _) fun _ _ => s.1.bears.1⟩
theorem named (h : Eqs Z x D a f) (p : Proper (Readable.bare A)) (u : Fitted A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ Readable.bare A) (l : Z.Lights D (Bounds' A)) {name} :
    Zoned Z x D (Tensor.named.V a name A false) f := ⟨of (h.val.named p u s) fun η e m i => by
  rw [ind_pos (l.alive' p.2.2 m.range i).many, one_mul, h.2 η e m i], l.mono (List.Subset.refl _) fun _ _ => (bears_named p).1⟩
theorem is (h : Eqs Z x D a f) (all : ∀ η, InRange η → Z.In D η) (plain : ∀ v m, ¬a.Bears v m) : Is x D a f := ⟨⟨h.1, plain⟩, fun η e m => h.2 η e m (all η m.range)⟩
theorem zero_at (h : Eqs Z x D a f) (m : Match D η e) (i : Z.In D η) : a.val x.θ η = 0 ↔ Spec.prime ∣ f e := by rw [h.2 η e m i, cast_zero]
theorem product_at (h : Eqs Z x D a f) (h' : Eqs Z x D b g) (m : Match D η e) (i : Z.In D η) :
    a.val x.θ η * b.val x.θ η = 0 ↔ Spec.prime ∣ f e * g e := by rw [h.2 η e m i, h'.2 η e m i, ← Int.cast_mul, cast_zero]
theorem small_at (h : Eqs Z x D a ((Spec.Ex.leaf n ixs).val x.W)) (m : Match D η e) (i : Z.In D η) (le : k ≤ 94) :
    Small (2 ^ k) (a.val x.θ η) ↔ -2 ^ k ≤ x.W n (vals e ixs) ∧ x.W n (vals e ixs) ≤ 2 ^ k := by
  rw [h.2 η e m i, Ex.val_leaf]
  refine ⟨fun ⟨z, a, b, c⟩ => ?_, fun ⟨a, b⟩ => ⟨_, a, b, rfl⟩⟩
  rw [cast_inj (x.small ..) ((abs_le.2 ⟨a, b⟩).trans (two_pow_le (by omega))) c]; exact ⟨a, b⟩
end Eqs
theorem Is.on (h : Is x D a f) : Zoned Z x D a f := ⟨⟨h.1.1, fun η e m _ => h.2 η e m⟩, fun _ u m k => (h.1.plain u m k).elim⟩
theorem NamedOn.eqs (h : NamedOn x n groups A y) (s : Spells D ixs groups) : Eqs Z x D y ((Spec.Ex.leaf n ixs).val x.W) := .called h.off.1 h.called s
theorem NamedOn.on (h : NamedOn x n groups A y) (s : Spells D ixs groups) (l : Z.Lights D (Bounds' A)) : Zoned Z x D y ((Spec.Ex.leaf n ixs).val x.W) := 
  ⟨h.eqs s, l.mono (List.Subset.refl _) fun _ _ => h.bounded.bears.1⟩
namespace Zoned
theorem fair (h : Zoned Z x D a f) : a.Fair := h.1.1
theorem lit (h : Zoned Z x D a f) (r : InRange η) (i : Z.In D η) : a.Lit η :=
  fun v m k => h.2 i.1 v m k _ (r v (h.fair.axes.2.2 v (k.mem h.fair))) (i.2 v)
theorem has (h : Zoned Z x D a f) : HasOn (Z.In D) a x.θ (a.val x.θ) := ⟨h.fair, fun _ r i => ⟨h.lit r i, rfl⟩⟩
theorem of {φ} (k : HasOn (Z.In D) a x.θ φ) (l : Z.Lights D a.Bears) (s : ∀ η e, Match D η e → Z.In D η → φ η = g e) : Zoned Z x D a g :=
  ⟨⟨k.1, fun η e m i => (k.2 η m.range i).2.trans (s η e m i)⟩, l⟩
theorem _root_.Readable.Direct.Zone.Lights.alive (l : Z.Lights D (Bounds' A)) (p : Proper (Readable.bare A)) (r : InRange η) (i : Z.In D η) : Alive A η :=
  fun w k m c => l i.1 _ m ⟨w, k, rfl, c⟩ _ (r _ (p.2.2 _ (mem_bare k))) (i.2 _)
theorem congr (h : Zoned Z x D a f) (s : ∀ η e, Match D η e → Z.In D η → f e = g e) : Zoned Z x D a g := ⟨h.1.congr s, h.2⟩
theorem mono (h : Zoned Z x D a f) (s : D ⊆ E) : Zoned Z x E a f := ⟨h.1.mono s, h.2.mono s fun _ _ => id⟩
theorem inside (h : Zoned Z x D a f) (s : Y.Inside Z D) : Zoned Y x D a f :=
  ⟨h.1.inside s, fun u v m k i lt l => h.2 (s u).1 v m k i lt fun d => (s u).2 v d i lt (l d)⟩
theorem pull (h : Zoned Z x D a f) (φ : Env → Env) (s : ∀ η e, Match E η e → Match D η (φ e)) (u : D.axes ⊆ E.axes) : Zoned Z x E a fun e => f (φ e) :=
  ⟨⟨h.fair, fun η e m i => h.1.2 η _ (s η e m) ⟨i.1, fun v d => i.2 v (u d)⟩⟩, fun z v m k i lt l => h.2 z v m k i lt fun d => l (u d)⟩
theorem add (h : Zoned Z x D a f) (h' : Zoned Z x D b g) : Zoned Z x D (a + b) fun e => f e + g e := of (h.has.add h'.has)
  (fun u v m k => ((bears_add h.fair h'.fair).1 k).elim (h.2 u v m) (h'.2 u v m)) fun η e m i => by simp [h.1.2 η e m i, h'.1.2 η e m i]
theorem mul (h : Zoned Z x D a f) (h' : Zoned Z x D b g) : Zoned Z x D (a * b) fun e => f e * g e := of (h.has.mul h'.has)
  (fun u v m k => (bears_mul h.fair h'.fair k).elim (h.2 u v m) (h'.2 u v m)) fun η e m i => by simp [h.1.2 η e m i, h'.1.2 η e m i]
theorem neg (h : Zoned Z x D a f) : Zoned Z x D (-a) fun e => -f e :=
  of h.has.neg (fun u v m k => h.2 u v m ((bears_neg h.fair).1 k)) fun η e m i => by simp [h.1.2 η e m i]
theorem sub (h : Zoned Z x D a f) (h' : Zoned Z x D b g) : Zoned Z x D (a - b) fun e => f e - g e := h.add h'.neg
theorem ofNat : Zoned Z x D (OfNat.ofNat k) fun _ => k := Is.ofNat.on
theorem natCast : Zoned Z x D (k : Tensor.V) fun _ => k := Is.natCast.on
theorem intCast {z : ℤ} : Zoned Z x D (z : Tensor.V) fun _ => z := Is.intCast.on
theorem pow (h : Zoned Z x D a f) : Zoned Z x D (a ^ k) fun e => f e ^ k := by
  induction k with
  | zero => exact (ofNat (k := 1)).congr (by simp)
  | succ k ih => rw [pow_succ_eq]; exact (ih.mul h).congr fun _ _ _ _ => (pow_succ ..).symm
theorem scaled (h : Zoned Z x D a f) : Zoned Z x D (Tensor.scaled.V (2 ^ k) a) fun e => 2 ^ k * f e :=
  of (h.has.scaled (by simp)) (fun u v m k => h.2 u v m (bears_scaled.1 k).2) fun η e m i => by
    rw [h.1.2 η e m i, show (2 : ℚ) ^ k = (2 ^ k : ℤ) by simp, Rat.cast_intCast, Int.cast_mul]
theorem added' {l fs} (h : List.Forall₂ (Zoned Z x D) l fs) : Zoned Z x D (added.V l) fun e => (fs.map (· e)).sum := by
  have {b g} (h' : Zoned Z x D b g) : Zoned Z x D (l.foldl (· + ·) b) fun e => g e + (fs.map (· e)).sum := by
    induction h generalizing b g with
    | nil => simpa using h'
    | cons p _ ih => exact (ih (h'.add p)).congr fun _ _ _ _ => by simp [add_assoc]
  exact (this (ofNat (k := 0))).congr fun _ _ _ _ => by simp
theorem added {α} {l : List α} {a : α → Tensor.V} {f : α → Env → ℤ} (h : ∀ y ∈ l, Zoned Z x D (a y) (f y)) :
    Zoned Z x D (added.V (l.map a)) fun e => (l.map (f · e)).sum :=
  (added' (fs := l.map f) (by simpa [List.forall₂_same] using h)).congr fun _ _ _ _ => by simp [Function.comp_def]
theorem weighed {cs : List ℤ} {l fs} (h : List.Forall₂ (Zoned Z x D) l fs) :
    Zoned Z x D (weighed.V cs l) fun e => (cs.zipWith (fun c f => c * f e) fs).sum := by
  refine (added' (fs := cs.zipWith (fun c f e => c * f e) fs) ?_).congr fun _ _ _ _ => by simp [List.map_zipWith]
  induction h generalizing cs with
  | nil => simp
  | cons p _ ih => cases cs; exacts [.nil, .cons (intCast.mul p) ih]
theorem _root_.Readable.Direct.Match.sumOn' {f : Place → F} (V : (E ++ D).Valid) (m : Match D η e)
    (h : ∀ ξ e, Match (E ++ D) ξ e → (∀ a ∉ E.axes, ξ a = η a) → f ξ = g e) : sumOn E.axes f η = (summed (E.map (·.1)) g e : ℤ) := by
  induction E generalizing D η e with
  | nil => exact h η e m fun _ _ => rfl
  | cons q E ih =>
    have p : (q :: E ++ D).Perm (E ++ q :: D) := List.perm_middle.symm
    have V' : Dict.Valid (E ++ q :: D) := ⟨(p.map _).nodup_iff.1 V.vars, (p.flatMap_right _).nodup_iff.1 V.nodup,
      fun a x => V.bare a ((p.flatMap_right _).mem_iff.2 x), fun x y => V.size x (p.mem_iff.2 y)⟩
    have U : Dict.Valid (q :: D) := V'.sub (List.sublist_append_right ..)
    simp only [Dict.axes, List.flatMap_cons, List.map_cons, summed, sumOn_append, Int.cast_sum, ← U.size q (by simp), List.mem_append, not_or] at h ⊢
    exact sumOn_index U.head m.range fun ξ r u => ih V' (m.cons U r u) fun ζ e x w => h ζ e (x.mono p.subset) fun a n => (w a n.2).trans (u a n.1)
/-- A sum over the live entries. γ is 1 just there. -/
theorem sums (E : Dict) (h : Zoned Z x (E ++ D) a f) (V : Dict.Valid (E ++ D)) (p : (Readable.bare A).Perm E.axes) (o : Dark Z x a E.axes)
    (s : Z.up → ∀ η e, Match E η e → γ e = if Z.Along E.axes η then 1 else 0) :
    Zoned Z x D (Tensor.summed.V a A) (Spec.summed E.vars fun e => γ e * f e) := by
  have U := V.sub (List.sublist_append_left ..)
  have b : Bare (Readable.bare A) := fun a m => U.bare a (p.subset m)
  have q : (E ++ D).axes = E.axes ++ D.axes := List.flatMap_append
  have k := (Val.self (θ := x.θ) h.fair).summed (p.nodup_iff.2 U.nodup) b
  rw [summed_bare]
  refine ⟨⟨k.1, fun η e m i => (k.2 η m.range).trans ((sumOn_perm p).trans (m.sumOn' V fun ξ e' u w => ?_))⟩, fun u v m k i lt l => ?_⟩
  · rw [s i.1 ξ e' (u.mono (List.subset_append_left ..))]; split <;> rename_i c
    · have j : Z.In (E ++ D) ξ := ⟨i.1, q ▸ List.forall_mem_append.2 ⟨c, fun v d =>
        w v (fun z => (List.nodup_append.1 (q ▸ V.nodup)).2.2 v z v d rfl) ▸ i.2 v d⟩⟩
      rw [ind_pos (((h.lit u.range j).alive h.fair).sub (B := among _ _) (List.filter_subset_self _)).many, h.1.2 ξ e' u j, one_mul, one_mul]
    · simp [o.2 ξ u.range ⟨i.1, c⟩]
  · obtain ⟨k, n⟩ := (bears_summed b).1 k
    exact h.2 u v m k i lt fun d => l ((List.mem_append.1 (q ▸ d)).resolve_left fun z => n (p.mem_iff.2 z))
theorem total (v : Var) (h : Zoned Z x ((v, Readable.bare A) :: D) a f) (V : Dict.Valid ((v, Readable.bare A) :: D)) (o : Dark Z x a (Readable.bare A)) (s : Gate Z v (Readable.bare A) γ) :
    Zoned Z x D (Tensor.summed.V a A) fun e => ∑ i ∈ range (v.top + 1), γ (update e v i) * f (update e v i) :=
  have q : Dict.axes [(v, Readable.bare A)] = Readable.bare A := List.flatMap_singleton ..
  sums [(v, Readable.bare A)] h V (by rw [q]) (by rwa [q]) (by rwa [q])
/-- Over axes without bounds. -/
theorem sums' (E : Dict) (h : Zoned Z x (E ++ D) a f) (V : Dict.Valid (E ++ D)) (p : (Readable.bare A).Perm E.axes) (l : ∀ u ∈ E.axes, ∀ i, Z.live u i) :
    Zoned Z x D (Tensor.summed.V a A) (Spec.summed E.vars f) :=
  (sums (γ := fun _ => 1) E h V p (.free h.fair l) fun _ η _ _ => (if_pos fun u m => l u m _).symm).congr fun _ _ _ _ => by simp
theorem fix (v : Var) [Z.Marks A] (h : Zoned Z x ((v, Readable.bare A) :: D) a f) (V : Dict.Valid ((v, Readable.bare A) :: D)) (le : k ≤ v.top) (s : Gate Z v (Readable.bare A) γ) :
    Zoned Z x D (Tensor.fix.V a A k) fun e => γ (update e v k) * f (update e v k) := by
  obtain ⟨⟨⟨u, -⟩, -⟩, same⟩ := ‹Z.Marks A›
  have q : Dict.axes ((v, Readable.bare A) :: D) = Readable.bare A ++ D.axes := List.flatMap_cons
  have K := (Val.self (θ := x.θ) h.fair).fix (n := k) V.proper u
  refine ⟨⟨K.1, fun η e m i => (K.2 η m.range).trans ?_⟩, fun z w m b i lt l => ?_⟩
  · rw [sumOn_index (g := fun i => if i = k then ((γ (update e v i) * f (update e v i) : ℤ) : F) else 0) V.head m.range fun ξ r w => ?_]
    · simp [-volume_bare, V.size (v, _) List.mem_cons_self, Nat.lt_succ_of_le le]
    have M := m.cons V r w
    have : Alive A ξ ↔ Z.Along (Readable.bare A) ξ :=
      (forall₂_congr fun a d => (same i.1 a d _ (r { a with masks := [] })).symm).trans
        (List.forall_mem_map (P := fun v => Z.live v (ξ v))).symm
    rw [s i.1 ξ _ (M.mono (by simp)), this]; split; swap; · rfl
    split <;> rename_i c; swap; · simp [c]
    rw [ind_pos c, h.1.2 ξ _ M ⟨i.1, q ▸ List.forall_mem_append.2 ⟨c, fun a d =>
      w a (fun z => (List.nodup_append.1 (q ▸ V.nodup)).2.2 a z a d rfl) ▸ i.2 a d⟩⟩, one_mul, one_mul]
  · obtain ⟨b, n⟩ := (bears_fix h.fair V.proper u).1 b
    exact h.2 z w m b i lt fun d => l ((List.mem_append.1 (q ▸ d)).resolve_left n)
theorem rename (h : Zoned Z x D a f) (p : Bare (Readable.bare A)) (q : Bare (Readable.bare B)) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size)
    (m : ∀ y ∈ D, (y.1, y.2.map (newName (Readable.bare A) (Readable.bare B))) ∈ E) (l : ∀ p ∈ (Readable.bare A).zip (Readable.bare B), Z.live p.2 ≤ Z.live p.1) :
    Zoned Z x E (Tensor.rename.V a A B) f := by
  replace s : ∀ p ∈ (Readable.bare A).zip (Readable.bare B), p.1.size = p.2.size := by
    rw [Readable.bare, Readable.bare, List.zip_map]; exact List.forall_mem_map.2 s
  have k := (Val.self (θ := x.θ) h.fair).rename p q s
  have live w i (d : w ∈ D.axes) (j : newName (Readable.bare A) (Readable.bare B) w ∈ E.axes → Z.live (newName (Readable.bare A) (Readable.bare B) w) i) : Z.live w i := by
    obtain ⟨y, z, d⟩ := List.mem_flatMap.1 d
    have := j (List.mem_flatMap.2 ⟨_, m y z, List.mem_map_of_mem d⟩)
    exact (newName_cases _ _ w).elim (· ▸ this) (l _ · i this)
  rw [rename_bare]
  refine ⟨⟨k.1, fun η e u i => (k.2 η u.range).trans (h.1.2 _ e ⟨u.range.newName s, u.ok, fun y z => ?_⟩ ⟨i.1, fun w d => live w _ d (i.2 _)⟩)⟩,
    fun u v μ k i lt j => ?_⟩
  · have i := index_map (η := η) (A := y.2) _ fun w _ => size_newName s w; exact i.1 ▸ i.2 ▸ u.same _ (m y z)
  · obtain ⟨w, rfl, c⟩ := bears_rename p q k
    exact h.2 u w μ c i (size_newName s w ▸ lt) fun d => live w i d j
theorem named (h : Zoned Z x D a f) {name all} : Zoned Z x D (Tensor.named.V a name (Tensor.sized.V a all) false) f :=
  of h.has.named' (fun u v m k => h.2 u v m (h.fair.bears ((bears_named (h.fair.bare.symm ▸ h.fair.axes)).1 k))) h.1.2
theorem stores {all} (h : Zoned Z x D a f) (s : Stores y (Tensor.sized.V a all) a) : Zoned Z x D y f := h.1.stores s fun u v m k => h.2 u v m (h.fair.bears k)
theorem shows {φ} (h : ShowsOn y A φ) (l : Z.Lights D (Bounds' A)) (s : ∀ η e, Match D η e → Z.In D η → φ η = g e) : Zoned Z x D y g :=
  of (h.on.mono fun _ r i => ⟨l.alive h.1.1.1.2 r i, rfl⟩) (fun u v m k => l u v m (h.1.1.bears.1 k)) s
theorem run (h : SitsOn Z x D t c) (w : first + k ≤ t.table.width) : Zoned Z x D (t.run first k) ((c.number first k).val x.W) :=
  have G := h.1.1
  of ((HasOn.run G w).mono fun _ r i => ⟨h.1.2.alive (bare_masked.trans G.axes.2.1.unmasked.bare ▸ G.axes) r i, rfl⟩)
    (fun u v m k => h.1.2 u v m ((bears_form G.axes).1 k)) fun η e m i => by
      simp only [Cell.val_number, spell]; push_cast; exact sum_congr rfl fun j hj => by rw [h.2 η e m i _ (by have := mem_range.1 hj; omega)]
theorem spans (h : Zoned Z x D a f) (w : Wears a A) (s : Z.Spans D A) : Z.Spans D (among (Tensor.sized.V a true) a.axes) := by
  refine ⟨fun u v m ⟨z, i, j⟩ => h.2 u v m (h.fair.bears ⟨z, (List.mem_filter.1 i).1, j⟩), fun η r l => s.2 η r fun v i m j => ?_⟩
  obtain ⟨i, big⟩ := List.mem_filter.1 i
  have k := w.2 _ m ⟨v, i, rfl, j⟩
  obtain ⟨u, c, d, e⟩ := (h.fair.bounds (all := true)).2 k
  exact d ▸ l u (List.mem_filter.2 ⟨List.mem_filter.2 ⟨c, by simpa [d] using k.mem h.fair⟩,
    by simpa [show u.size = v.size from congrArg (·.size) d] using big⟩) m e
end Zoned
theorem Spread.on (h : Spread x n groups t) (G : t.Fair) (s : Spells D ixs groups) (l : Z.Lights D (Bounds' (Grid.sized.V t))) : SitsOn Z x D t ⟨n, ixs⟩ := 
  ⟨⟨G, l⟩, fun η e m i k w => by rw [h η m.range (l.live G m.range i) k w, Cell.bits, s η e m]⟩
theorem Sits.on (h : Sits x D t c) : SitsOn Z x D t c := ⟨⟨h.1.fair, fun _ _ _ k => ((unmasked_masked h.1.masks).bounds k).elim⟩, fun η e m _ => h.2 η e m⟩
theorem SitsOn.mono (h : SitsOn Z x D t c) (s : D ⊆ E) : SitsOn Z x E t c := ⟨⟨h.1.1, h.1.2.mono s fun _ _ => id⟩, fun η e m i => h.2 η e (m.mono s) (i.mono s)⟩
theorem SitsOn.inside (h : SitsOn Z x D t c) (s : Y.Inside Z D) : SitsOn Y x D t c := ⟨⟨h.1.1, h.1.2.within s⟩, fun η e m i => h.2 η e m (s.at m i)⟩
theorem SitsOn.bits_at (h : SitsOn Z x D t c) (m : Match D η e) (i : Z.In D η) :
    (∀ k < t.table.width, Bit (t.at x.θ η k)) ↔ Bits (c.bits x.W e) t.table.width := forall₂_congr fun k w => by
  rw [h.2 η e m i k w]
  exact or_congr ⟨fun z => cast_inj (x.small ..) (by simp) (by simpa using z), fun z => by simp [z]⟩
    ⟨fun z => cast_inj (x.small ..) (by norm_num) (by simpa using z), fun z => by simp [z]⟩
theorem SitsOn.weighed (h : SitsOn Z x D t c) {cs : List ℤ} (w : first + k ≤ t.table.width) (l : cs.length ≤ k) :
    Zoned Z x D (weighed.V cs (Tensor.bits.V (t.run first k))) ((c.form first cs).val x.W) := by
  rw [bits_run w]
  refine (Zoned.weighed (fs := (List.range k).map fun i e => c.bits x.W e (first + i)) ?_).congr fun _ e _ _ => ?_
  · simpa [List.forall₂_same] using fun i hi => (Zoned.run (first := first + i) (k := 1) h (by omega)).congr fun _ _ _ _ => by simp
  · rw [Cell.val_form]; clear w
    induction cs generalizing k first with
    | nil => rfl
    | cons z cs ih =>
      obtain _ | k := k; · cases l
      simp [List.range_succ_eq_map, weigh, ← ih (k := k) (first := first + 1) (by simpa using l), Function.comp_def, add_assoc, add_comm 1]
/-- A number of a table that is 0 where it is dead has its value everywhere. -/
theorem Unlit.run (h : Unlit x n groups t) (u : Spread x n groups t) (G : t.Fair) (s : Spells D ixs groups) (w : first + k ≤ t.table.width) :
    Eqs Z x D (t.run first k) ((Cell.number ⟨n, ixs⟩ first k).val x.W) := .of (.run G w) fun η e m _ => by
  simp only [Cell.val_number, spell, Cell.bits, s η e m]; push_cast
  by_cases c : t.live η
  · rw [ind_pos c, one_mul]; exact sum_congr rfl fun i hi => by rw [u η m.range c _ (by have := mem_range.1 hi; omega)]
  · rw [ind_neg c, zero_mul]; exact (sum_eq_zero fun i hi => by simp [h η m.range c _ (by have := mem_range.1 hi; omega : first + i < _)]).symm
theorem showsOn_marking (b : Sized A) {p} : Makes (marking.V A p) (ShowsOn · A fun η => if p (index (Readable.bare A) η) then 1 else 0) := 
  (showsOn_numbers b).mono fun _ h => h.1.of fun q η r => by have := index_lt r q.volume_pos; rw [volume_bare] at this; simp [indicator, this]
theorem showsOn_counting (b : Sized A) : Makes (counting.V A) (ShowsOn · A fun η => index (Readable.bare A) η) := 
  (showsOn_numbers b).mono fun _ h => h.1.of fun q η r => by have := index_lt r q.volume_pos; rw [volume_bare] at this; simp [this]
theorem makes_stored (u : Fitted A) {name} : Makes (stored.V name a A) (Stores · A a) := fun _ => (gives_stored' u).mono fun _ _ _ h => ⟨h.1, h.2.2.2⟩
/-- As values, in a zone. -/
macro "lit" : tactic => `(tactic| repeat' first
  | with_reducible (show Zoned _ _ _ _ _; assumption) | with_reducible apply Zoned.add | with_reducible apply Zoned.sub | with_reducible apply Zoned.mul | with_reducible apply Zoned.neg
  | with_reducible apply Zoned.pow | with_reducible apply Zoned.scaled | with_reducible exact Zoned.ofNat | with_reducible exact Zoned.natCast
  | with_reducible exact Zoned.intCast | ((with_reducible apply Zoned.run); assumption; omega)
  | ((with_reducible (apply Zoned.mono; assumption)); simp; done) | with_reducible (apply Is.on; assumption))
macro "lit_at " η:ident e:ident m:ident i:ident : tactic => `(tactic| (apply Zoned.congr; (· lit); intro $η $e $m $i))

/-! ## Steps -/
structure FieldsOn (t : Grid.V) (fields : List (String × ℕ)) (hashed : Bool) : Prop where
  (fair : t.Fair) (width : t.table.width = (fields.map (·.2)).sum) (hashed : t.table.hashed = hashed)
  field : ∀ key, Grid.field.V t key = t.run (offset fields key).1 (offset fields key).2
variable [Booked]
theorem Does.storedOn (n groups) {name} (u : Fitted A) : Does (StateT.lift (Readable.stored.V name a A)) fun y l => l = [.kept y n groups] ∧ Stores y A a :=
  step fun _ _ _ => (gives_stored' u).bind fun _ _ _ q => .pure ⟨⟨⟨q.1.1.1 ▸ q.1.1.2, q.2.1⟩, rfl⟩, q.1, q.2.2.2⟩
theorem Steps.step {r i l r' j} {v : Event} (h : Steps r i l r' j) (m : v ∈ l) : ∃ s i' s' j', v.Step s i' s' j' ∧ j' ≤ j := by
  induction h with
  | nil => cases m
  | cons _ b c ih => obtain rfl | m := List.mem_cons.1 m; exacts [⟨_, _, _, _, b, c.le⟩, ih m]
/-- A name for an atom that the rules store and the text doesn't. It reads tables of l. -/
theorem Does.ghost {α} {m : RV α} {β} {k : α → RV β} {Q R} (h : Does m Q) (y : α → Atom.V) (n groups)
    (old : ∀ z l, Q z l → Proper (y z).axes ∧ ∀ i ∈ (y z).reads, (∃ t n g, .table t n g ∈ l ∧ t.table.id = i) ∨ ∃ u n g, .kept u n g ∈ l ∧ i ∈ u.reads)
    (g : ∀ z l, Q z l → Does (k z) fun w l' => R w (l ++ .kept (y z) n groups :: l')) : Does (m >>= k) R :=
  fun r i s => (h r i s).bind fun z j _ ⟨l, a, q⟩ => (g _ l q z.2 j fun w o => s w (a.weights o)).mono fun _ _ _ ⟨_, b, p⟩ =>
    ⟨_, a.append (.cons (v := .kept (y z.1) n groups) le_rfl ⟨⟨(old _ l q).1, fun u o => ((old _ l q).2 u o).elim
      (fun ⟨_, _, _, c, e⟩ => let ⟨_, _, _, _, d, le⟩ := a.step c; e ▸ d.1.2.trans_le le)
      fun ⟨_, _, _, c, e⟩ => let ⟨_, _, _, _, d, le⟩ := a.step c; (d.1.2 u e).trans_le le⟩, rfl⟩ b), p⟩
theorem Does.tableOn [Outline] (n groups) {name j1 along j2 slots lane fields hashed align fill lanes} (p : Fitted (j1 ++ along ++ j2 ++ slots)) (q : Unmasked lanes) :
    Does (table.V name j1 along j2 slots lane fields hashed align fill lanes) fun t l => l = [.table t n groups] ∧ FieldsOn t fields hashed ∧
      Grid.sized.V t = Model.card :: j1 ++ along ++ j2 ++ slots ++ lanes ∧
      t.card = Model.card ∧ t.j1 = Readable.bare j1 ∧ t.along = Readable.bare along ∧ t.j2 = Readable.bare j2 ∧ t.slots = Readable.bare slots ∧ t.lanes = lanes := by
  refine step fun r _ _ => Gives.require.lifted fun _ _ le s => Gives.fresh.lifted fun id _ _ i => Gives.require.lifted fun _ _ le' w => .pure ?_
  obtain ⟨s, w⟩ := And.intro (of_decide_eq_true s) (of_decide_eq_true w)
  refine (fun G : Grid.V.Fair _ ∧ _ => ⟨⟨⟨le.trans i.1, i.2.trans_le le'⟩, ⟨G.1, rfl⟩, rfl⟩, ⟨G.1, rfl, rfl, fun key => ?_⟩, G.2, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fair_table rfl rfl w.1 rfl w.2.1 w.2.2 (fitted_append.1 p).1 s.2.1 ⟨rfl, rfl, Nat.div_mul_cancel (max_dvd (by simp) fun k m =>
      (of_decide_eq_true (List.mem_filter.1 m).2).2.1)⟩ ⟨rfl, rfl, rfl⟩ s.2.2.2)
  exact congrArg (fun y : ℕ × ℕ => Grid.V.run _ y.1 y.2) (lookup_fields fields key)
/-- Entry constraints of t, which are these rules on its live cells. -/
structure EntersOn (t : Grid.V) (l : Log) (rules : Spec.Cell → List Spec.Ex) : Prop where
  only : ∀ v ∈ l, (∃ p, v = .entry t p) ∨ ∃ a b, v = .clamps a b
  good : t.Fair → ∀ v ∈ l, v.Good
  means : ∀ Z x D c η e, SitsOn Z x D t c → Match D η e → Z.In D η → ((∀ v ∈ l, v.At x η) ↔ ∀ z ∈ rules c, Spec.prime ∣ z.val x.W e)
variable {H R R' post : Known} {l l' : Log} {names : List Nm} {tabs : List Tab} {φ : Both → Env → ℤ}
namespace EntersOn
theorem own {r} (h : EntersOn t l r) (s : SitsOn Z x D t c) (m : Match D η e) (i : Z.In D η) (o : ∀ v ∈ l, v.owner = t.table.id → v.At x η) :
    ∀ z ∈ r c, Spec.prime ∣ z.val x.W e := (h.means Z x D c η e s m i).1 fun v k => by
  obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := h.only v k; exacts [o _ k rfl, trivial]
theorem append {r r'} (h : EntersOn t l r) (h' : EntersOn t l' r') : EntersOn t (l ++ l') fun c => r c ++ r' c :=
  ⟨List.forall_mem_append.2 ⟨h.only, h'.only⟩, fun G => List.forall_mem_append.2 ⟨h.good G, h'.good G⟩, fun Z x D c η e s m i => by
    rw [List.forall_mem_append, List.forall_mem_append, h.means Z x D c η e s m i, h'.means Z x D c η e s m i]⟩
theorem congr {r r'} (h : EntersOn t l r) (s : ∀ c W e, (∀ z ∈ r c, Spec.prime ∣ z.val W e) ↔ ∀ z ∈ r' c, Spec.prime ∣ z.val W e) : EntersOn t l r' :=
  ⟨h.only, h.good, fun Z x D c η e u m i => (h.means Z x D c η e u m i).trans (s ..)⟩
theorem nil : EntersOn t [] fun _ => [] := ⟨nofun, fun _ => nofun, by simp⟩
theorem clamps {a b} : EntersOn t [.clamps a b] fun _ => [] := ⟨by simp, by simp [Event.Good], by simp [Event.At]⟩
theorem _root_.Readable.Direct.sitsOn_nowhere (G : t.Fair) : ∃ Z x c, SitsOn Z x [] t c :=
  ⟨⟨False, fun _ _ => True⟩, ⟨0, 0, false, by simp [Spec.prime]⟩, ⟨⟨.cell, 0, ""⟩, []⟩, ⟨G, False.elim⟩, fun _ _ _ i => i.1.elim⟩
theorem product {z : Spec.Cell → Spec.Ex} (h : ∀ Z x D c, SitsOn Z x D t c → ∃ f f', Zoned Z x D a f ∧ Zoned Z x D b f' ∧ ∀ e, f e * f' e = (z c).val x.W e) :
    EntersOn t [.entry t [(a, b)]] ([z ·]) :=
  ⟨by simp, fun G => by obtain ⟨Z, x, c, s⟩ := sitsOn_nowhere G; obtain ⟨_, _, p, q, -⟩ := h Z x _ c s; simpa [Event.Good] using ⟨G, p.fair, q.fair⟩,
    fun Z x D c η e s m i => by obtain ⟨_, _, p, q, u⟩ := h Z x D c s; simpa [Event.At, -mul_eq_zero, u] using p.1.product_at q.1 m i⟩
theorem products {ps : List (Tensor.V × Tensor.V)} {z : Spec.Cell → Spec.Ex} (h : ∀ Z x D c, SitsOn Z x D t c → ∃ fs : List ((Env → ℤ) × (Env → ℤ)),
    List.Forall₂ (fun p q => Zoned Z x D p.1 q.1 ∧ Zoned Z x D p.2 q.2) ps fs ∧ ∀ e, (fs.map fun q => q.1 e * q.2 e).sum = (z c).val x.W e) :
    EntersOn t [.entry t ps] ([z ·]) := by
  refine ⟨by simp, fun G => List.forall_mem_singleton.2 ⟨G, ?_⟩, fun Z x D c η e s m i => ?_⟩
  · obtain ⟨Z, x, c, s⟩ := sitsOn_nowhere G; obtain ⟨_, p, -⟩ := h Z x _ c s; clear h
    induction p with
    | nil => nofun
    | cons p _ ih => exact List.forall_mem_cons.2 ⟨⟨p.1.fair, p.2.fair⟩, ih⟩
  obtain ⟨fs, p, u⟩ := h Z x D c s
  have : (ps.map fun p => p.1.val x.θ η * p.2.val x.θ η).sum = ((fs.map fun q => q.1 e * q.2 e).sum : ℤ) := by
    clear h u; induction p with
    | nil => simp
    | cons p _ ih => simp only [List.map_cons, List.sum_cons, ih, p.1.1.2 η e m i, p.2.1.2 η e m i, Int.cast_add, Int.cast_mul]
  simp only [List.forall_mem_singleton, Event.At, this, u, cast_zero]
theorem flatMap {α} {L : List α} {f : α → Log} {r : α → Spec.Cell → List Spec.Ex} (h : ∀ y ∈ L, EntersOn t (f y) (r y)) :
    EntersOn t (L.flatMap f) fun c => L.flatMap (r · c) := by
  induction L with
  | nil => exact .nil
  | cons y L ih => exact (h y (by simp)).append (ih fun z m => h z (by simp [m]))
theorem plain {r} (h : EntersOn t l r) : Enters t l r :=
  ⟨h.only, fun G => h.good G.fair, fun x D c η e s m => h.means .everywhere x D c η e s.on m ⟨trivial, fun _ _ => trivial⟩⟩
end EntersOn
theorem Zone.Spans.live (u : Z.Spans D (Grid.sized.V t)) (G : t.Fair) (r : InRange η) : t.live η ↔ Z.In D η :=
  (u.iff (fun v m => G.axes.2.2 { v with masks := [] } (G.axes.2.1.unmasked.bare ▸ bare_masked ▸ mem_bare m)) r).1
/-- What agrees in the zone holds there on both sides or on neither. -/
theorem Dict.Valid.zoned (V : D.Valid) {L : Place → Prop} {S : Env → Prop} (l : ∀ η, InRange η → (L η ↔ Z.In D η))
    (h : ∀ η e, Match D η e → Z.In D η → (P η ↔ S e)) : (∀ η, InRange η → L η → P η) ↔ ∀ η e, Match D η e → Z.In D η → S e :=
  ⟨fun p η e m i => (h η e m i).1 (p η m.range ((l η m.range).2 i)),
    fun p η r d => let ⟨e, m⟩ := V.env r; have i := (l η r).1 d; (h η e m i).2 (p η e m i)⟩
namespace Tells
theorem ruled (V : D.Valid) (s : ∀ x, H x → (Fitted A ∧ Z.Spans D (among A a.axes)) ∧ Eqs Z x D a (φ x) ∧ (ZeroIn Z D (φ x) ↔ R' x))
    (h : Tells H l names R tabs post) : Tells H (.ruled (Tensor.on.V a A) :: l) names (fun x => R' x ∧ R x) tabs post :=
  cons (v := .ruled _) trivial (fun x k => ((Val.self (θ := 0) (s x k).2.1.1).within (s x k).1.1).1) (fun x k _ => by
    obtain ⟨⟨u, w⟩, p, q⟩ := s x k
    have pos : ∀ v ∈ among A a.axes, 0 < v.size := fun v m => p.1.axes.2.2 { v with masks := [] } (by simpa using (List.mem_filter.1 m).2)
    refine (holds_iff (v := .ruled _) trivial fun _ => trivial).trans (.trans ?_ ((V.zoned (fun _ r => (w.iff pos r).2) fun _ _ => p.zero_at).trans q))
    refine forall₂_congr fun η r => ?_
    rw [Event.At, ((Val.self p.1).within u).2 η r]; by_cases c : Alive (many (among A a.axes)) η <;> simp [c]) (fun _ k _ _ => k) h nofun
theorem ownOn (V : D.Valid) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t)) (s : ∀ x, H x → Eqs Z x D a (φ x) ∧ (ZeroIn Z D (φ x) ↔ R' x))
    (h : Tells H l names R tabs post) : Tells H (.own t a :: l) names (fun x => R' x ∧ R x) tabs post :=
  cons (v := .own t a) trivial (fun x k => (s x k).1.1) (fun x k _ => (and_iff_right trivial).trans
    ((V.zoned (fun _ => u.live G) fun _ _ => (s x k).1.zero_at).trans (s x k).2)) (fun _ k _ _ => k) h nofun
theorem tableOn (V : D.Valid) (s : Spells D ixs groups) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t)) (laid : Covers groups (Grid.axes.V t)) {w}
    (width : t.table.width = w) (dead : ∀ x, H x → (DeadOut Z x D ⟨n, ixs⟩ w ↔ R' x))
    (h : Tells (fun x => H x ∧ (Spread x n groups t ∧ Unlit x n groups t) ∧ SitsOn Z x D t ⟨n, ixs⟩) l names R tabs post)
    (one : t.table.hashed = false → Pins (fun x => H x ∧ ∀ u ∈ .table t n groups :: l, u.Given x) tabs t n groups (.table t n groups :: l)) :
    Tells H (.table t n groups :: l) (n :: names) (fun x => (x.Bits (⟨n, ixs⟩, w) ∧ R' x) ∧ R x) tabs post := by
  subst width
  refine cons (v := .table t n groups) laid (fun _ _ => trivial) (fun x k g => ?_) (fun _ k g w => ⟨k, ⟨g, w⟩, Spread.on g G s u.1⟩) h
    (by rintro _ _ _ ⟨⟩; exact one)
  have d : Unlit x n groups t ↔ DeadOut Z x D ⟨n, ixs⟩ t.table.width := ⟨fun d η e m o k l => by
    rw [Cell.bits, s η e m]; exact d η m.range (mt (u.live G m.range).1 o) k l, fun d η r o k l => by
      obtain ⟨e, m⟩ := V.env r; rw [← s η e m]; exact d η e m (mt (u.live G r).2 o) k l⟩
  rw [← dead x k, ← d, and_comm]
  refine and_congr_right fun z => (V.zoned (fun _ => u.live G) fun _ _ => (Spread.on g G s u.1).bits_at).trans
    ⟨fun b e o => ?_, fun b _ e m _ => b e m.ok⟩
  obtain ⟨η, m⟩ := V.place o
  by_cases i : Z.In D η; exacts [b η e m i, fun k l => .inl (d.1 z η e m i k l)]
theorem kept'' {j : ℤ} (V : D.Valid) (p : Spells D ixs groups) (st : Stores y A b) (laid : Covers groups (Readable.bare A)) (ne : (j : F) ≠ 0)
    (q : ∀ x, H x → b.Fair ∧ ∀ η, InRange η → j * b.val x.θ η = a.val x.θ η)
    (s : ∀ x, H x → Z.Spans D A ∧ Eqs Z x D a (φ x) ∧ (Defined Z x D j n ixs (φ x) ↔ R' x))
    (h : Tells (fun x => H x ∧ NamedOn x n groups A y) l names R tabs post) : Tells H (.kept y n groups :: l) (n :: names) (fun x => R' x ∧ R x) tabs post := by
  have w x k := st.2 x.θ _ (.self (q x k).1)
  refine cons (v := .kept y n groups) (show Covers groups y.axes from st.1.1.1 ▸ laid) (fun x k => (w x k).1) (fun x k _ => ?_)
    (fun x k _ c => ⟨k, c, st.1, (w x k).1, fun η r d => ((w x k).2 η r).trans (by dsimp only; rw [ind_neg d, zero_mul])⟩) h nofun
  obtain ⟨u, o, z⟩ := s x k
  have key η e (m : Match D η e) : (y : Tensor.V).val x.θ η = x.W n (groups.map (index · η)) ↔
      Spec.prime ∣ j * x.W n (vals e ixs) - if Z.In D η then φ x e else 0 := by
    rw [(w x k).2 η m.range, ← p η e m, ← cast_zero]; dsimp only
    rw [(u.iff (fun v i => st.1.1.2.2.2 { v with masks := [] } (mem_bare i)) m.range).2, ← mul_right_inj' ne]
    push_cast; rw [sub_eq_zero, eq_comm]
    by_cases i : Z.In D η
    · rw [ind_pos i, if_pos i, one_mul, (q x k).2 η m.range, o.2 η e m i]
    · rw [ind_neg i, if_neg i, zero_mul, mul_zero]
  exact (and_iff_left fun _ _ _ => trivial).trans (.trans ⟨fun c η e m => (key η e m).1 (c η m.range),
    fun c η r => let ⟨e, m⟩ := V.env r; (key η e m).2 (c η e m)⟩ z)
theorem keptOn (V : D.Valid) (p : Spells D ixs groups) (st : Stores y A a) (laid : Covers groups (Readable.bare A))
    (s : ∀ x, H x → Z.Spans D A ∧ Eqs Z x D a (φ x) ∧ (Defined Z x D 1 n ixs (φ x) ↔ R' x))
    (h : Tells (fun x => H x ∧ NamedOn x n groups A y) l names R tabs post) : Tells H (.kept y n groups :: l) (n :: names) (fun x => R' x ∧ R x) tabs post :=
  kept'' V p st laid (by simp) (fun x k => ⟨(s x k).2.1.1, by simp⟩) s h
/-- For a stored quotient. -/
theorem keptDiv (V : D.Valid) (p : Spells D ixs groups) (st : Stores y A (a / (2 ^ k : ℕ))) (laid : Covers groups (Readable.bare A))
    (s : ∀ x, H x → Z.Spans D A ∧ Eqs Z x D a (φ x) ∧ (Defined Z x D (2 ^ k) n ixs (φ x) ↔ R' x))
    (h : Tells (fun x => H x ∧ NamedOn x n groups A y) l names R tabs post) : Tells H (.kept y n groups :: l) (n :: names) (fun x => R' x ∧ R x) tabs post :=
  have z : ((2 ^ k : ℕ) : F) ≠ 0 := by simpa using pow_ne_zero k two_ne
  kept'' V p st laid (by simpa using z) (fun x i => have q := (Val.self (θ := x.θ) (s x i).2.1.1).div z
    ⟨q.1, fun η r => by rw [q.2 η r]; simpa using mul_div_cancel₀ _ z⟩) s h
theorem weightOn (G : (y : Tensor.V).Fair) (b : Booked.on y.name n groups A) (big : ∀ u ∈ A, 1 < u.size ∨ u.masks = [])
    (o : Bordered y A ∧ ∀ θ η, InRange η → ¬Alive A η → (y : Tensor.V).val θ η = 0)
    (h : Tells (fun x => H x ∧ NamedOn x n groups A y) l names R tabs post) : Tells H (.weight y :: l) names R tabs post :=
  (cons (v := .weight y) (R := fun _ => True) trivial (fun _ _ => trivial) (fun _ _ _ => iff_true_intro ⟨trivial, fun _ _ _ => trivial⟩)
    (fun x k u _ => ⟨k, u n groups (.inr ⟨A, b⟩), o.1, G, fun η r d => o.2 _ η r fun a => d a.many⟩) h nofun).mono
    (fun _ => id) .rfl (fun _ _ => and_iff_right trivial) fun _ => id
theorem wholeOn (V : D.Valid) (p : Spells D ixs groups) (le : k ≤ y.bound ∧ y.bound ≤ 94) (s : ∀ x, H x → NamedOn x n groups A y) (u : t.Under A)
    (h : Tells H l names R tabs post) : Tells H (.whole t y k :: l) names
      (fun x => (x.Within (n, ixs, -2 ^ y.bound, 2 ^ y.bound) ∧ (x.honest → x.Within (n, ixs, -2 ^ k, 2 ^ k))) ∧ R x) tabs post :=
  cons (v := .whole t y k) trivial (fun x k => (s x k).off.1) (fun x m _ => by
    have key {j} (le : j ≤ 94) : (∀ η, InRange η → t.live η → Small (2 ^ j) ((y : Tensor.V).val x.θ η)) ↔ x.Within (n, ixs, -2 ^ j, 2 ^ j) :=
      .trans (forall₂_congr fun η r => ⟨fun w => by
        by_cases c : t.live η; exacts [w c, ⟨0, by simp, by simp, by simpa using (s x m).off.2 η r (mt (u η) c)⟩], fun w _ => w⟩)
        (V.forall_iff fun _ _ z => ((s x m).eqs (Z := .everywhere) p).small_at z ⟨trivial, fun _ _ => trivial⟩ le)
    refine (and_iff_right trivial).trans ((key (by split <;> omega)).trans ?_)
    have : (2 : ℤ) ^ k ≤ 2 ^ y.bound := pow_le_pow_right₀ one_le_two le.1
    cases x.honest <;> simp only [Both.Within, if_true, if_false, Bool.false_eq_true, false_imp_iff, and_true, true_imp_iff]
    exact (and_iff_right_of_imp fun w e o => by have := w e o; omega).symm) (fun _ k _ _ => k) h nofun
theorem entersOn {r} (E : EntersOn t l r) (V : D.Valid) (u : Z.Spans D (Grid.sized.V t))
    (s : ∀ x, H x → SitsOn Z x D t c ∧ ((∀ z ∈ r c, ZeroIn Z D (z.val x.W)) ↔ R' x)) (h : Tells H l' names R tabs post) :
    Tells H (l ++ l') names (fun x => R' x ∧ R x) tabs post := by
  have q {p : Event → Prop} (a : ∀ u, p (.entry t u)) (b : ∀ u w, p (.clamps u w)) : ∀ v ∈ l, p v := fun v m => by
    obtain ⟨_, rfl⟩ | ⟨_, _, rfl⟩ := E.only v m; exacts [a _, b ..]
  have one {l : Log} (u : ∀ v ∈ l, v.name = none) (K) : Prescribed K tabs l := by
    induction l generalizing K with
    | nil => trivial
    | cons v l ih => exact ⟨(by rintro _ _ _ rfl; cases u _ List.mem_cons_self), ih (fun w m => u w (by simp [m])) _⟩
  have nm := q (p := (·.name = none)) (fun _ => rfl) fun _ _ => rfl
  refine append (K := H) (P := fun _ => True) (names := []) ⟨⟨by rw [List.filterMap_eq_nil_iff.2 nm], q (fun _ => trivial) fun _ _ => trivial,
    fun x k => E.good (s x k.1).1.1.1, fun x k _ => ?_, one nm _⟩, fun _ _ => trivial⟩ (fun _ => id) (fun _ => id)
    (h.mono (fun _ => And.left) .rfl (fun _ _ => .rfl) fun _ => id)
  have := V.zoned (fun _ => u.live (s x k).1.1.1) fun η e => E.means Z x D c η e (s x k).1
  rw [← (s x k).2]
  exact ⟨fun w z m η e o i => this.1 (fun η r d v u => (w v u).2 η r (q (p := (·.live η)) (fun _ => d) (fun _ _ => trivial) v u)) η e o i z m,
    fun w v u => ⟨q (p := (·.Kept x)) (fun _ => trivial) (fun _ _ => trivial) v u, fun η r =>
      q (p := fun v => v ∈ l → v.live η → v.At x η) (fun _ u d => this.2 (fun η e o i z m => w z m η e o i) η r d _ u) (fun _ _ _ _ => trivial) v u u⟩⟩
end Tells
theorem Pins.zonePlace {q : Tab} (m : q ∈ tabs) (V : D.Valid) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t)) (w : q.cell.table = n ∧ q.width = t.table.width)
    (s : Spells D q.cell.ixs groups) (h : ∀ x, H x → (∀ v ∈ l, ∀ k ∈ v.name, k ∈ q.inner ∨ v.Apart t → v.Kept x) → ∀ η e, Match D η e → Z.In D η →
      (∀ ξ, t.Mates η ξ → t.live ξ → ∀ v ∈ l, v.owner = t.table.id → v.At x ξ) → q.own.At x.W e) : Pins H tabs t n groups l :=
  ⟨q, m, w, fun η r d => let ⟨e, z⟩ := V.env r; ⟨e, z.ok, s η e z, fun x a c => h x a c η e z ((u.live G r).1 d)⟩⟩
theorem Pins.zone' {q : Tab} (m : q ∈ tabs) (V : D.Valid) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t)) (w : q.cell.table = n ∧ q.width = t.table.width)
    (s : Spells D q.cell.ixs groups) (h : ∀ x, H x → (∀ v ∈ l, ∀ k ∈ v.name, k ∈ q.inner ∨ v.Apart t → v.Kept x) → ∀ η e, Match D η e → Z.In D η →
      (∀ v ∈ l, v.owner = t.table.id → v.At x η) → q.own.At x.W e) : Pins H tabs t n groups l :=
  zonePlace m V G u w s fun x a c η e z i y => h x a c η e z i (y η ⟨z.range, fun _ _ => rfl⟩ ((u.live G z.range).2 i))
theorem Pins.zone {q : Tab} (m : q ∈ tabs) (V : D.Valid) (G : t.Fair) (u : Z.Spans D (Grid.sized.V t)) (w : q.cell.table = n ∧ q.width = t.table.width)
    (s : Spells D q.cell.ixs groups) (h : ∀ x, H x → (∀ v ∈ l, ∀ k ∈ v.name, k ∈ q.inner → v.Kept x) → ∀ η e, Match D η e → Z.In D η →
      (∀ v ∈ l, v.owner = t.table.id → v.At x η) → q.own.At x.W e) : Pins H tabs t n groups l :=
  zone' m V G u w s fun x a c => h x a fun v i n j p => c v i n j (.inl p)
end Readable.Direct
