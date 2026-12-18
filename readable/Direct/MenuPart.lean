-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the constraints on one table of a kind say, piece by piece. -/
import Direct.Masked
import Direct.Timetable
import Direct.Twins.MenuGadgets
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Readable.Menu.Hybrid
variable [Setting]
/-- The table t has the cell c, whose indices D spells. -/
structure Berth (K : Masks) (Z : Zone) (D : Dict) (t : Grid.V) (c : Spec.Cell) (g : List Axes) : Prop where
  (valid : D.Valid) (fair : t.Fair) (spans : Z.Spans D (Grid.sized.V t)) (spells : Spells D c.ixs g) (covers : Covers g (Grid.axes.V t))
  (exact : Exactly K D (varsOf c.ixs)) (plain : ¬K.stored c.table)
  fresh : ∀ v ∈ varsOf c.ixs ++ K.switch.free, v.name ≠ 94
variable {K : Masks} {Z : Zone} {D : Dict} {t : Grid.V} {c : Spec.Cell} {g : List Axes} (S : Berth K Z D t c g)
def Berth.Has (_ : Berth K Z D t c g) (x : Both) : Prop := Fit' K Z x D ∧ SitsOn Z x D t c
/-- A stored tensor on the table's axes. -/
structure Berth.Named (_ : Berth K Z D t c g) (x : Both) (n : Nm) (y : Atom.V) : Prop where
  (named : NamedOn x n g (Grid.sized.V t) y) (on : Zoned Z x D y ((Spec.Ex.leaf n c.ixs).val x.W))
/-- The same without a name. -/
structure Berth.Local (_ : Berth K Z D t c g) (x : Both) (y : Atom.V) (f : Env → ℤ) : Prop where
  (on : Zoned Z x D y f) (bordered : Bordered y (Grid.sized.V t)) (off : Off x y (¬Alive (many (Grid.sized.V t)) ·))
/-- a has the value of z, given H. -/
structure Feeds (H : Known) (a : Tensor.V) (z : Spec.Ex) : Prop where
  (free : z.free ⊆ varsOf c.ixs) (on : ∀ x, S.Has x → H x → Zoned Z x D a ((K.sums z).val x.W))
/-- z is a rule on all entries of the cell. -/
def Ruly (K : Masks) (c : Spec.Cell) (z : Spec.Ex) : Prop := Loose K z ∧ ∀ v, v ∈ z.free ↔ v ∈ varsOf c.ixs
/-- The fields of p lie from plane f on. -/
structure Fielded (p : Part.V) (fields : List (String × ℕ)) (f : ℕ) : Prop where
  field : ∀ key ∈ fields.map (·.1), Grid.field.V p.grid (p.start ++ key) = p.grid.run (f + (offset fields key).1) (offset fields key).2
  width : f + (fields.map (·.2)).sum ≤ p.grid.table.width
/-- a lies on the axes of t, and is 0 where t is dead. -/
structure Across (x : Both) (t : Grid.V) (a : Tensor.V) : Prop where
  (axes : ∀ u, u ∈ a.axes ↔ u ∈ Grid.axes.V t) (off : Off x a (¬Alive (Grid.sized.V t) ·))
variable [Booked]
/-- **The log says R under K**, promises P, and if t is prescribed gives R entry by entry. It has no tables. -/
structure Tends (H : Known) (l : Log) (names : List Nm) (R P : Rules) (post : Known) : Prop where
  tell : ∀ tabs, Says (fun x => S.Has x ∧ H x) l names (Rules.known (K.rules R) P) tabs
  post : ∀ x, S.Has x → H x → (∀ v ∈ l, v.Kept x) → post x
  own : t.table.hashed = false → ∀ x, S.Has x → H x → (∀ v ∈ l, v.Kept x) → ∀ η e, Match D η e → Z.In D η →
    (∀ v ∈ l, v.owner = t.table.id → v.At x η) → Rules.At { R with zero := R.zero.map K.sums } x.W e
  (calm : ∀ v ∈ l, v.Inside) (free : ∀ z ∈ R.zero, z.free ⊆ varsOf c.ixs)
def Tending {α} (H : Known) (m : RV α) (names : List Nm) (R P : Rules) (post : α → Known) : Prop :=
  Does m fun y l => Tends S H l names R P (post y)
variable {S} {H H' post post' Q : Known} {l l' : Log} {names names' : List Nm} {R R' P P' : Rules} {tabs : List Tab} {a b : Tensor.V} {z : Spec.Ex}
  {x : Both} {n : Nm} {y : Atom.V} {p : Part.V} {fields sub : List (String × ℕ)} {f k : ℕ} {α β : Type} {v : Event}
omit [Setting] [Booked] in
@[simp] theorem rules_append : R ++ R' = ⟨R.zero ++ R'.zero, R.bits ++ R'.bits, R.within ++ R'.within⟩ := rfl
theorem known_iff : Rules.known (K.rules R) P x ↔ ((∀ z ∈ R.zero, x.Zero (K.rule z)) ∧ (∀ q ∈ R.bits, x.Bits q) ∧ ∀ q ∈ R.within, x.Within q) ∧
    (x.honest → (∀ z ∈ P.zero, x.Zero z) ∧ (∀ q ∈ P.bits, x.Bits q) ∧ ∀ q ∈ P.within, x.Within q) := by
  simp only [Rules.known, x.hold_iff, Masks.rules, List.forall_mem_map]
/-- The same rules, in any order. -/
def Same (R R' : Rules) : Prop := (∀ z, z ∈ R.zero ↔ z ∈ R'.zero) ∧ (∀ z, z ∈ R.bits ↔ z ∈ R'.bits) ∧ ∀ z, z ∈ R.within ↔ z ∈ R'.within
omit [Setting] [Booked] in
theorem Same.rfl : Same R R := ⟨fun _ => .rfl, fun _ => .rfl, fun _ => .rfl⟩
open Lean.Parser.Tactic in
macro "same_rules" "[" l:simpLemma,* "]" : tactic => `(tactic| first
  | exact Same.rfl
  | (simp only [Same, rules_append, List.mem_append, List.mem_cons, List.not_mem_nil, List.append_nil, List.nil_append, or_false, false_or, $l,*]
     try (refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> first | trivial | tauto)))
omit [Booked] in
theorem Berth.sized (S : Berth K Z D t c g) : Readable.bare (Grid.sized.V t) = Grid.axes.V t := bare_masked.trans S.fair.axes.2.1.unmasked.bare
omit [Booked] in
theorem Berth.exactly (S : Berth K Z D t c g) (r : Ruly K c z) : Loose K z ∧ Exactly K D z.free := ⟨r.1, S.exact.congr r.2⟩
omit [Booked] in
theorem Berth.name (S : Berth K Z D t c g) (h : NamedOn x n g (Grid.sized.V t) y) : S.Named x n y := ⟨h, h.on S.spells S.spans.1⟩
omit [Booked] in
theorem Berth.Named.local (h : S.Named x n y) : S.Local x y ((Spec.Ex.leaf n c.ixs).val x.W) := ⟨h.on, h.named.bounded, h.named.off⟩
omit [Booked] in
theorem alive_sized (G : t.Fair) {η} : Alive (many (Grid.sized.V t)) η ↔ Alive (Grid.sized.V t) η := alive_many fun v m => by
  cases e : v.masks with
  | nil => exact .inr rfl
  | cons q _ => exact .inl (G.placed v m q (by simp [e])).1
omit [Booked] in
theorem Berth.Local.across {φ} (h : S.Local x y φ) : Across x t y :=
  ⟨fun _ => by rw [← S.sized, ← h.bordered.1.1], h.off.mono fun _ _ k => mt (alive_sized S.fair).1 k⟩
omit [Booked] in
theorem Across.form (h : FormOn t a) (G : a.Fair) : Across x t a := ⟨fun _ => by rw [h.axes.1], .formOn h G⟩
omit [Booked] in
theorem Across.mul (h : Across x t a) (G : b.Fair) (s : b.axes ⊆ Grid.axes.V t) : Across x t (a * b) :=
  ⟨fun u => by rw [mem_mul, h.axes]; exact or_iff_left_of_imp (s ·), h.off.left G⟩
omit [Booked] in
theorem Across.add (h : Across x t a) (h' : Across x t b) : Across x t (a + b) := ⟨fun u => by rw [mem_add, h.axes, h'.axes, or_self], h.off.add h'.off⟩
omit [Booked] in
theorem Feeds.mono (h : Feeds S H a z) (s : ∀ x, S.Has x → H' x → H x) : Feeds S H' a z := ⟨h.1, fun x u k => h.2 x u (s x u k)⟩
omit [Booked] in
theorem Feeds.left (h : Feeds S H a z) : Feeds S (fun x => H x ∧ Q x) a z := h.mono fun _ _ => And.left
namespace Tends
theorem nil (h : ∀ x, S.Has x → H x → post x) : Tends S H [] [] {} {} post :=
  ⟨fun _ => Says.nil.mono (fun _ => id) .rfl (fun _ _ => by simp [known_iff]) fun _ => id, fun x a b _ => h x a b, fun _ _ _ _ _ _ _ _ _ _ => ⟨nofun, nofun, nofun⟩, nofun, nofun⟩
theorem mono (h : Tends S H l names R P post) (s : ∀ x, S.Has x → H' x → H x) (q : ∀ x, S.Has x → H' x → post x → post' x)
    (e : names.Perm names') (r : Same R R') (r' : Same P P') : Tends S H' l names' R' P' post' :=
  ⟨fun tabs => (h.tell tabs).mono (fun x k => ⟨k.1, s x k.1 k.2⟩) e (fun _ _ => by simp only [known_iff, r.1, r.2.1, r.2.2, r'.1, r'.2.1, r'.2.2]) fun _ => id,
    fun x a b k => q x a b (h.post x a (s x a b) k), fun u x a b k η e m i o => have := h.own u x a (s x a b) k η e m i o
      ⟨List.forall_mem_map.2 fun z j => this.1 _ (List.mem_map_of_mem ((r.1 z).2 j)), fun z j => this.2 z ((r.2.1 z).2 j), fun z j => this.3 z ((r.2.2 z).2 j)⟩,
    h.calm, fun z j => h.free z ((r.1 z).2 j)⟩
theorem append (h : Tends S H l names R P post) (h' : Tends S (fun x => H x ∧ post x) l' names' R' P' post') :
    Tends S H (l ++ l') (names ++ names') (R ++ R') (P ++ P') post' := by
  refine ⟨fun tabs => ((h.tell tabs).append ((h'.tell tabs).mono (fun x k => ⟨k.1.1, k.1.2, h.post x k.1.1 k.1.2 k.2.2⟩) .rfl (fun _ _ => .rfl) fun _ => id)).mono
    (fun _ => id) .rfl (fun x _ => ?_) fun _ => id, fun x a b k => ?_, fun u x a b k η e m i o => ?_, List.forall_mem_append.2 ⟨h.calm, h'.calm⟩,
    List.forall_mem_append.2 ⟨h.free, h'.free⟩⟩
  · simp only [known_iff, rules_append, List.forall_mem_append]; tauto
  · rw [List.forall_mem_append] at k; exact h'.post x a ⟨b, h.post x a b k.1⟩ k.2
  · rw [List.forall_mem_append] at k o
    have p := h.own u x a b k.1 η e m i o.1; have q := h'.own u x a ⟨b, h.post x a b k.1⟩ k.2 η e m i o.2
    exact ⟨by simpa only [rules_append, List.map_append, List.forall_mem_append] using ⟨p.1, q.1⟩, List.forall_mem_append.2 ⟨p.2, q.2⟩, List.forall_mem_append.2 ⟨p.3, q.3⟩⟩
theorem tells (h : Tends S H l names R P post) : Tells (fun x => S.Has x ∧ H x) l names (Rules.known (K.rules R) P) tabs post :=
  ⟨h.tell tabs, fun x k => h.post x k.1.1 k.1.2 k.2.2⟩
/-- This part, and the rest. -/
theorem ahead {T} (h : Tends S H l names R P post) (s : ∀ x, H' x → S.Has x ∧ H x) (h' : Tells (fun x => H' x ∧ post x) l' names' T tabs post') :
    Tells H' (l ++ l') (names ++ names') (fun x => Rules.known (K.rules R) P x ∧ T x) tabs post' := h.tells.append s (fun _ => id) h'
/-- What it gives to the table's tab, as a part of the log L. -/
theorem pin {L : Log} {inner η e} (h : Tends S H l names R P post) (u : t.table.hashed = false) (sub : l ⊆ L) (s : names ⊆ inner) (a : S.Has x) (b : H x)
    (k : ∀ v ∈ L, ∀ n ∈ v.name, n ∈ inner ∨ v.Apart t → v.Kept x) (m : Match D η e) (i : Z.In D η) (o : ∀ v ∈ L, v.owner = t.table.id → v.At x η) :
    post x ∧ Rules.At { R with zero := R.zero.map K.sums } x.W e :=
  have w v (j : v ∈ l) : v.Kept x := by
    have q n (e : v.name = some n) := k v (sub j) n e (.inl (s ((h.tell []).names.subset (List.mem_filterMap.2 ⟨v, j, e⟩))))
    cases v <;> first | trivial | exact q _ rfl
  ⟨h.post x a b w, h.own u x a b w η e m i fun v j => o v (sub j)⟩
theorem zero (r : Ruly K c z) (T : ∀ tabs, Tells (fun x => S.Has x ∧ H x) [v] [] (fun x => x.Zero (K.rule z) ∧ True) tabs fun _ => True) (i : v.Inside)
    (o : t.table.hashed = false → v.owner = t.table.id ∧ ∀ x, S.Has x → H x → ∀ η e, Match D η e → Z.In D η → v.At x η → Spec.prime ∣ (K.sums z).val x.W e) :
    Tends S H [v] [] { zero := [z] } {} fun _ => True :=
  ⟨fun tabs => (T tabs).1.mono (fun _ => id) .rfl (fun _ _ => by simp [known_iff]) fun _ => id, fun _ _ _ _ => trivial, fun u x a b _ η e m i k =>
    ⟨List.forall_mem_singleton.2 ((o u).2 x a b η e m i (k _ (.head _) (o u).1)), nofun, nofun⟩, by simpa, List.forall_mem_singleton.2 fun v => (r.2 v).1⟩
theorem product (r : Ruly K c z) (h : ∀ x, S.Has x → H x → ∃ f f', Zoned Z x D a f ∧ Zoned Z x D b f' ∧ ∀ e, f e * f' e = (K.sums z).val x.W e) :
    Tends S H [.entry t [(a, b)]] [] { zero := [z] } {} fun _ => True := by
  have key x (u : S.Has x) (k : H x) η e (m : Match D η e) (i : Z.In D η) : (Event.entry t [(a, b)]).At x η ↔ Spec.prime ∣ (K.sums z).val x.W e := by
    obtain ⟨_, _, p, q, w⟩ := h x u k; simpa [Event.At, -mul_eq_zero, w] using p.1.product_at q.1 m i
  refine .zero r (fun _ => Tells.cons (v := .entry t _) trivial (fun x k => ?_) (fun x k _ => (and_iff_right trivial).trans
    ((S.valid.zoned (fun _ => S.spans.live S.fair) (key x k.1 k.2)).trans (k.1.1.zero S.valid r.1 (S.exactly r).2))) (fun _ k _ _ => k) (.nil fun _ _ => trivial) nofun)
    trivial fun _ => ⟨rfl, fun x u k η e m i => (key x u k η e m i).1⟩
  obtain ⟨_, _, p, q, -⟩ := h x k.1 k.2; exact ⟨S.fair, List.forall_mem_singleton.2 ⟨p.fair, q.fair⟩⟩
/-- A definition of the stored y. -/
theorem kept {z'} (T : ∀ tabs, Tells (fun x => S.Has x ∧ H x) [.kept y n g] [n] (fun x => x.Zero (K.rule z') ∧ True) tabs (NamedOn · n g (Grid.sized.V t) y))
    (r : z'.free ⊆ varsOf c.ixs) : Tends S H [.kept y n g] [n] { zero := [z'] } {} (S.Named · n y) :=
  ⟨fun tabs => (T tabs).1.mono (fun _ => id) .rfl (fun _ _ => by simp [known_iff]) fun _ => id,
    fun x a b k => S.name ((T []).2 x ⟨⟨a, b⟩, List.forall_mem_singleton.2 trivial, k⟩), fun _ x a b k η e m i _ => ⟨List.forall_mem_singleton.2 (by
      rw [← a.1.rule_at (S.exact.sub r) m i]
      exact (((T []).1.all x ⟨a, b⟩ (List.forall_mem_singleton.2 trivial)).1 (List.forall_mem_singleton.2 ⟨k _ (.head _), fun _ _ _ => trivial⟩)).1 e m.ok), nofun, nofun⟩,
    List.forall_mem_singleton.2 trivial, List.forall_mem_singleton.2 r⟩
end Tends
/-- The table itself, with what follows. -/
theorem Berth.table (S : Berth K Z D t c g) {w T} (width : t.table.width = w ∧ 0 < w) (f : ∀ x, H x → Fit' K Z x D)
    (h : Tells (fun x => H x ∧ (Spread x c.table g t ∧ Unlit x c.table g t) ∧ S.Has x) l names T tabs post)
    (one : t.table.hashed = false → Pins (fun x => H x ∧ ∀ u ∈ .table t c.table g :: l, u.Given x) tabs t c.table g (.table t c.table g :: l)) :
    Tells H (.table t c.table g :: l) (c.table :: names) (fun x => (x.Bits (c, w) ∧ Both.Dim K x (c, w)) ∧ T x) tabs post :=
  .tableK S.valid S.spells S.fair S.spans S.covers width ⟨S.exact, S.fresh⟩ f (h.mono (fun x k => ⟨k.1, k.2.1, f x k.1, k.2.2⟩) .rfl (fun _ _ => .rfl) fun _ => id) one
/-- The tab q of a prescribed table, whose rules O follow entry by entry. -/
theorem Berth.pins (S : Berth K Z D t c g) {q : Tab} (m : K.tab q ∈ tabs) (e : q.cell = c ∧ q.width = t.table.width) (O : Rules)
    (r : Same q.own (O ++ { bits := [(c, q.width)] })) (free : ∀ z ∈ O.zero, z.free ⊆ varsOf c.ixs) (f : ∀ x, H x → Fit' K Z x D) :
    let L := .table t c.table g :: l
    (∀ x, H x → (∀ u ∈ L, u.Given x) → S.Has x → (∀ v ∈ L, ∀ n ∈ v.name, n ∈ q.inner ∨ v.Apart t → v.Kept x) → ∀ η e, Match D η e → Z.In D η →
      (∀ v ∈ L, v.owner = t.table.id → v.At x η) → Rules.At { O with zero := O.zero.map K.sums } x.W e) →
    Pins (fun x => H x ∧ ∀ u ∈ L, u.Given x) tabs t c.table g L := fun h => by
  obtain ⟨rfl, w⟩ := e
  refine .masked' m S.valid S.fair S.spans ⟨rfl, w⟩ S.spells (List.forall_mem_cons.2 ⟨S.exact.sub fun _ => id, fun z j => S.exact.sub (free z (by simpa using (r.1 z).1 j))⟩)
    fun x k => ⟨f x k.1, fun c η e p i o => ?_⟩
  have s := Spread.on (k.2 _ (.head _)) S.fair S.spells S.spans.1
  have := h x k.1 k.2 ⟨f x k.1, s⟩ c η e p i o
  refine ⟨List.forall_mem_map.2 fun z j => this.1 _ (List.mem_map_of_mem (by simpa using (r.1 z).1 j)), fun z j => ?_, fun z j => this.3 z (by simpa using (r.2.2 z).1 j)⟩
  obtain j | j := List.mem_append.1 ((r.2.1 z).1 j); · exact this.2 z j
  cases List.mem_singleton.1 j; exact w ▸ (s.bits_at p i).1 (o _ (.head _) rfl)
/-- **A table with its own constraints**, and the rest. R are its rules. -/
theorem Tends.table {O w T inner} (h : Tends S H l names O P post) (width : t.table.width = w ∧ 0 < w) (r : Same R (O ++ { bits := [(c, w)] }))
    (s : ∀ x, H' x → Fit' K Z x D ∧ (S.Has x → H x)) (one : t.table.hashed = false → K.tab ⟨c, w, inner, R⟩ ∈ tabs ∧ names ⊆ inner) (no : O.bits = [])
    (h' : Tells (fun x => H' x ∧ (Spread x c.table g t ∧ Unlit x c.table g t) ∧ S.Has x ∧ post x) l' names' T tabs post') :
    Tells H' (.table t c.table g :: (l ++ l')) (c.table :: (names ++ names')) (fun x => (Dimmed K x R ∧ (x.honest → P.Hold x.W)) ∧ T x) tabs post' := by
  refine (S.table width (fun x k => (s x k).1) (h.ahead (fun x k => ⟨k.2.2, (s x k.1).2 k.2.2⟩) (h'.mono (fun x k => ⟨k.1.1, k.1.2.1, k.1.2.2, k.2⟩) .rfl (fun _ _ => .rfl) fun _ => id))
    fun u => S.pins (one u).1 ⟨rfl, width.1.symm⟩ O r h.free (fun x k => (s x k).1) fun x k _ a c η e m i o =>
      (h.pin u (fun _ j => .tail _ (List.mem_append_left _ j)) (one u).2 a ((s x k).2 a) c m i o).2).mono (fun _ => id) .rfl (fun x _ => ?_) fun _ => id
  simp only [Rules.known, masked_iff, x.hold_iff, Masks.rules, List.forall_mem_map, r.1, r.2.1, r.2.2, rules_append, no, List.append_nil, List.nil_append, List.forall_mem_singleton,
    List.not_mem_nil, false_imp_iff, implies_true]
  tauto
namespace Tending
variable {m : RV α} {U U' : α → Known}
theorem pure {y : α} (h : ∀ x, S.Has x → H x → U y x) : Tending S H (Pure.pure y) [] {} {} U := Does.pure (.nil h)
theorem mono (h : Tending S H m names R P U) (s : ∀ x, S.Has x → H' x → H x) (q : ∀ y x, S.Has x → H' x → U y x → U' y x)
    (e : names.Perm names') (r : Same R R') (r' : Same P P') : Tending S H' m names' R' P' U' := Does.mono h fun y _ k => k.mono s (q y) e r r'
/-- The rules in another order. -/
theorem same (h : Tending S H m names R P U) (e : names.Perm names') (r : Same R R') (r' : Same P P') : Tending S H m names' R' P' U :=
  h.mono (fun _ _ => id) (fun _ _ _ _ => id) e r r'
theorem bind {k : α → RV β} {V : β → Known} (h : Tending S H m names R P U) (g : ∀ y, Tending S (fun x => H x ∧ U y x) (k y) names' R' P' V) :
    Tending S H (m >>= k) (names ++ names') (R ++ R') (P ++ P') V := Does.bind h fun y _ a => Does.mono (g y) fun _ _ b => a.append b
/-- After a step that tells nothing. -/
theorem step {m : RV Unit} {k : Unit → RV β} {V : β → Known} (h : Tending S H m [] R {} fun _ _ => True) (g : Tending S H (k ()) names' R' P' V) :
    Tending S H (m >>= k) names' (R ++ R') P' V :=
  (h.bind fun _ => g.mono (fun _ _ => And.left) (fun _ _ _ _ => id) .rfl .rfl .rfl).same .rfl .rfl (by same_rules [])
theorem first {m : RV Unit} {k : Unit → RV β} {V : β → Known} {zs ws} (h : Tending S H m [] { zero := [z] } {} fun _ _ => True)
    (g : Tending S H (k ()) names { zero := zs, within := ws } P V) : Tending S H (m >>= k) names { zero := z :: zs, within := ws } P V := step h g
theorem perm {zs zs' ws} (e : zs.Perm zs') (h : Tending S H m names { zero := zs, within := ws } P U) : Tending S H m names { zero := zs', within := ws } P U :=
  h.same .rfl ⟨fun _ => e.mem_iff, fun _ => .rfl, fun _ => .rfl⟩ .rfl
theorem made {m : V α} {p} {k : α → RV β} {V : β → Known} (h : Makes m p) (g : ∀ y, p y → Tending S H (k y) names R P V) :
    Tending S H (StateT.lift m >>= k) names R P V := Does.made h g
theorem forM {L : List α} {k : α → RV PUnit} {r : α → Spec.Ex} (h : ∀ y ∈ L, Tending S H (k y) [] { zero := [r y] } {} fun _ _ => True) :
    Tending S H (L.forM k) [] { zero := L.map r } {} fun _ _ => True := by
  induction L with
  | nil => exact pure fun _ _ _ => trivial
  | cons y L ih => exact step (k := fun _ => L.forM k) (h y (.head _)) (ih fun y j => h y (.tail _ j))
/-- **A constraint** of the part. -/
theorem rule (e : p.grid = t) (z) (r : Ruly K c z) (h : ∀ x, S.Has x → H x → Zoned Z x D a ((K.sums z).val x.W) ∧ Wears a (Grid.sized.V t)) :
    Tending S H (Part.rule.V p a) [] { zero := [z] } {} fun _ _ => True := by
  subst e; unfold Part.rule.V
  refine Does.ite (fun u => Does.ruled.mono ?_) fun u => Does.own.mono ?_ <;> rintro _ _ ⟨rfl, -⟩
  · exact .zero r (fun _ => .ruleK S.valid z (S.exactly r) S.spans (fun x k => ⟨k.1.1, (h x k.1 k.2).symm⟩) (.nil fun _ _ => trivial)) trivial (by simp [u])
  · exact .zero r (fun _ => .ownK S.valid z (S.exactly r) S.fair S.spans (fun x k => ⟨k.1.1, (h x k.1 k.2).1.1⟩) (.nil fun _ _ => trivial)) trivial
      fun _ => ⟨rfl, fun x a b η e m i => ((h x a b).1.1.zero_at m i).1⟩
/-- An own constraint of a prescribed table. -/
theorem own (z) (r : Ruly K c z) (h : ∀ x, S.Has x → H x → Eqs Z x D a ((K.sums z).val x.W)) :
    Tending S H (Grid.rule.V t a) [] { zero := [z] } {} fun _ _ => True := Does.own.mono <| by
  rintro _ _ ⟨rfl, -⟩
  exact .zero r (fun _ => .ownK S.valid z (S.exactly r) S.fair S.spans (fun x k => ⟨k.1.1, h x k.1 k.2⟩) (.nil fun _ _ => trivial)) trivial
    fun _ => ⟨rfl, fun x a b η e m i => ((h x a b).zero_at m i).1⟩
/-- **An entry constraint.** -/
theorem product (z) (r : Ruly K c z) (h : ∀ x, S.Has x → H x → ∃ f f', Zoned Z x D a f ∧ Zoned Z x D b f' ∧ ∀ e, f e * f' e = (K.sums z).val x.W e) :
    Tending S H (Grid.zeroProduct.V t a b) [] { zero := [z] } {} fun _ _ => True := Does.zeroProduct.mono fun _ _ e => e.1 ▸ .product r h
theorem bit (z) (r : Ruly K c (z * (z - 1))) (h : ∀ x, S.Has x → H x → Zoned Z x D a ((K.sums z).val x.W)) :
    Tending S H (Grid.bit.V t a) [] { zero := [z * (z - 1)] } {} fun _ _ => True :=
  product _ r fun x u k => ⟨_, _, h x u k, (h x u k).sub (.ofNat (k := 1)), by simp⟩
/-- **A stored tensor** with its name in the rules. -/
theorem store (e : p.grid = t) (n) (z) {name} (o : K.stored n) (free : z.free ⊆ varsOf c.ixs) (h : ∀ x, S.Has x → H x → Eqs Z x D a ((K.sums z).val x.W)) :
    Tending S H (Part.store.V p name a) [n] { zero := [.leaf n c.ixs - z] } {} fun y x => S.Named x n y := by
  subst e
  refine (Does.storedOn n g S.fair.masks).mono ?_
  rintro y _ ⟨rfl, st⟩
  exact .kept (fun _ => .keptK S.valid z S.spells st (S.sized ▸ S.covers) S.spans ⟨o, S.exact, free⟩ (fun x k => ⟨k.1.1, h x k.1 k.2⟩) (.nil fun _ => And.right))
    (List.append_subset.2 ⟨fun _ => id, free⟩)
/-- One without. -/
theorem spare (e : p.grid = t) {name} (φ : Both → Env → ℤ) (h : ∀ x, S.Has x → H x → Eqs Z x D a (φ x)) :
    Tending S H (Part.store.V p name a) [] {} {} fun y x => S.Local x y (φ x) := by
  subst e
  refine (Does.lift (makes_stored S.fair.masks)).mono ?_
  rintro y _ ⟨rfl, st⟩
  exact .nil fun x u k => ⟨(h x u k).stores st S.spans.1, st.1, .stores st (h x u k).1⟩
end Tending
omit [Booked]
theorem Fielded.of {h} (F : FieldsOn t (fields ++ sub) h) {latest} : Fielded ⟨t, "", latest⟩ (fields ++ sub) 0 :=
  ⟨fun key _ => by simpa using F.field key, by simp [F.width]⟩
/-- Some of the fields, from k on. -/
theorem Fielded.pick (h : Fielded p fields f) (sub : List (String × ℕ)) (k : ℕ)
    (e : (∀ key ∈ sub.map (·.1), key ∈ fields.map (·.1) ∧ offset fields key = (k + (offset sub key).1, (offset sub key).2)) ∧
      k + (sub.map (·.2)).sum ≤ (fields.map (·.2)).sum := by decide +kernel) : Fielded p sub (f + k) :=
  ⟨fun key m => by rw [h.field key (e.1 key m).1, (e.1 key m).2, add_assoc], by have := h.width; omega⟩
omit [Setting] in
theorem offset_append {l l' : List (String × ℕ)} {key} (m : key ∈ (l ++ l').map (·.1)) : offset (l ++ l') key =
    if key ∈ l.map (·.1) then offset l key else ((l.map (·.2)).sum + (offset l' key).1, (offset l' key).2) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    by_cases c : key = y.1; · simp [offset, c]
    have m : key ∈ (l ++ l').map (·.1) := (List.mem_cons.1 m).resolve_left c
    simp only [List.cons_append, offset, c, if_false, m, if_true, ih m, List.map_cons, List.mem_cons, false_or, List.sum_cons]; split <;> simp [add_assoc]
theorem Fielded.left (h : Fielded p (fields ++ sub) f) : Fielded p fields f :=
  ⟨fun key m => by have k : key ∈ (fields ++ sub).map (·.1) := by simp_all
                   rw [h.field key k, offset_append k, if_pos m], by have := h.width; simp at this ⊢; omega⟩
theorem Fielded.right (h : Fielded p (fields ++ sub) f) (e : ∀ key ∈ sub.map (·.1), key ∉ fields.map (·.1)) : Fielded p sub (f + (fields.map (·.2)).sum) :=
  ⟨fun key m => by have k : key ∈ (fields ++ sub).map (·.1) := by simp_all
                   rw [h.field key k, offset_append k, if_neg (e key m), add_assoc], by have := h.width; simp at this ⊢; omega⟩
theorem Fielded.part {name} (h : Fielded p (inField name fields) f) : Fielded (Part.part.V p name) fields f := by
  have o key : (name ++ "_" ++ key ∈ (inField name fields).map (·.1) ↔ key ∈ fields.map (·.1)) ∧ offset (inField name fields) (name ++ "_" ++ key) = offset fields key := by
    clear h; induction fields with
    | nil => exact ⟨by simp [inField], rfl⟩
    | cons y l ih =>
      have e : inField name (y :: l) = (name ++ "_" ++ y.1, y.2) :: inField name l := rfl
      simp only [e, offset, ih, List.map_cons, List.mem_cons, String.append_right_inj, and_self]
  refine ⟨fun key m => ?_, by simpa [inField, Function.comp_def, Part.part.V] using h.width⟩
  have := h.field _ ((o key).1.2 m); rw [(o key).2] at this
  simpa only [Part.part.V, toString, String.append_assoc] using this
theorem Fielded.at (h : Fielded p fields f) (e : f = k) : Fielded p fields k := e ▸ h
end Readable.Direct.Super
