-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What tables mean behind root A of a stage with houses. -/
import Mixed.Housing
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Stand List
variable [Setting] [Unclassed] {σ : Sides} {l : Lodging.V} {γ γ' : Ghost} {w : All} {r : F} {x : Stage.V} {new : List House.V} {tables : List Table.V} {ref θ : Tabs F}
  {low high : ℕ} {X : House.V} {y : Tenant.V} {t : Table.V}
local notation "c" => cardCount
theorem bits_of_clean (some : 0 < c) (pos : 0 < t.J1 * t.A * t.J2 * Table.rows.V t) (clipped : clip (t.slab.shape c) (θ t.id) = θ t.id) (h : t.Clean θ) (i) :
    Bit (θ t.id i) := by
  rw [← clipped, clip]; split; swap; · exact .inl rfl
  simp only [CanonicallyOrderedAdd.mul_pos] at pos; have := Nat.mul_pos pos.1.2 pos.2
  rcases ‹In _ _› with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | @⟨n, _, _, _, u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩
  dsimp only [Table.V.slab] at u1 u2 u3
  simpa only [Slab.entry, Table.V.slab, Nat.div_add_mod] using (h _ (by omega) (n / Table.rows.V t) (Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)) _ (by omega)
    _ (by omega) _ (by omega)).1 _ (Nat.mod_lt n pos.2)
theorem refers_bits {Ω} (h : t.Refers Ω θ) : t.Columns θ fun v => ∀ row < Table.rows.V t, Bit (v row) := fun j1 a j2 b i d card e lane f row g => by
  unfold Table.V.Refers at h; split at h
  · exact (congrArg Bit (congrFun h _)).mpr (under_bit ..)
  · exact (h.2 j1 a j2 b i d card e lane f row g).1
theorem refers_congr {Ω θ'} (h : t.Refers Ω θ) (e : θ' t.id = θ t.id) : t.Refers Ω θ' := by
  simpa only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, e] using h
theorem decoded_congr (plain : x.plain = none) (μ : γ'.μ = γ.μ) (Y : γ'.θ x.Y.id = γ.θ x.Y.id) (e : ∀ t ∈ x.tables, γ'.ref t.toTable.id = γ.ref t.toTable.id) :
    x.decoded γ' w = x.decoded γ w := by
  have : x.layout.laid γ'.ref = x.layout.laid γ.ref := by
    funext _ _ _ _ _; refine congrArg List.sum (map_congr_left (forall_mem_map.2 fun t m => ?_))
    simp only [Slab.entry, show γ'.ref t.slab.id = γ.ref t.slab.id from e t m]
  have sums : x.sums γ' = x.sums γ := by
    funext _ _ _; simp only [Stage.V.sums, plain, Option.elim]; unfold Layout.spelled; rw [show γ'.θ x.Y.slab.id = _ from Y]; rfl
  simp only [Stage.V.decoded, Stage.V.checks, this, sums, μ]
/-- The sizes of a stage without regions. -/
structure BareSized (x : Stage.V) (tables : List Table.V) (γ : Ghost) (w : All) : Prop where
  none : x.regions = [] ∧ w.1.regions = [] ∧ w.1.regionCopies = []
  laid : wellLaid.V x.tables x.A x.Y c x.sides x.rows ∧ x.layout.Ok ∧ x.layout.cards = c ∧ (x.sides = 1 ↔ x.plain.isSome)
  matrix : w.2.i.signs.isSome ∧ x.A ∈ matrices ∧ x.A.Fits c ∧ x.numbers ≤ x.A.places
  all : x.tables.map (·.toTable) = tables ++ (w.1.copies.map (·.pieces) ++ w.1.syndromes)
  (own : ∀ t ∈ tables, t.Plain ∧ t.id ≺ γ.base) (alone : x.plain.isSome → tables = [])
  new : ∀ t ∈ x.tables, t.toTable.id < x.Y.id
  Y : x.Y.Plain ∧ x.Y.hashed ∧ x.Y.J1 = 1 ∧ γ.base ∌ x.Y.id ∧ x.Y.id < w.2.s.count ∧ x.plain.elim (Table.asHashed.V x.Y ∈ w.2.b.hashed)
    fun words => words.places = x.Y.A ∧ words.width = x.rows * 32 ∧ Even words.key ∧ w.2.s.Fixed words.key
namespace BareSized
variable (z : BareSized x tables γ w) (h : Between γ w)
include z
theorem apart : (x.tables.map (·.toTable.id)).Nodup := pairwise_map.2 ((pairwise_map.1 z.laid.2.1.apart).imp And.left)
theorem pieces {y} (m : y ∈ w.1.copies) : y.pieces ∈ x.tables.map (·.toTable) := by simp [z.all, mem_map_of_mem m]
theorem housed : housed x.regions θ = θ := z.none.1 ▸ rfl
include h
theorem cases {t} (m : t ∈ x.tables) : t.toTable ∈ tables ∨ t.toTable.Plain ∧ t.toTable.hashed ∧ γ.base ∌ t.toTable.id :=
  (mem_append.1 (z.all ▸ mem_map_of_mem (f := Placed.V.toTable) m)).imp_right fun a => by simp [h.riders _ a]
theorem wide : StageSized x tables tables γ w := { z with
  toBerthed := berthed_bare z.none.1 z.none.2 (z.own · · |>.1.paged) z.all z.apart z.new fun t m => by simp [h.riders t m]
  ok t m := (z.own t m).imp_left (housable_iff (z.own t m).1.paged).2 }
theorem once : (w.1.copies.map (·.whole.id)).Nodup ∧ ∀ t ∈ tables ++ w.1.syndromes, ∀ y ∈ w.1.copies, y.whole.id ≠ t.id := (z.wide h).once h
end BareSized
section
variable (σ l γ w x new ref)
abbrev _root_.Readable.Lodging.V.with : Lodging.V := { l with houses := new ++ l.houses }
/-- The references of new houses. -/
def withHouses : Tabs F := fun i => (new.find? (·.id = i)).elim (ref i) fun X => if X.toTable.hashed then X.toTable.under γ.Ω else X.gathered σ ref
def withTenants (θ : Tabs F) : Tabs F := fun i =>
  if h : ∃ p : House.V × Tenant.V, (p.1 ∈ l.houses ∧ p.2 ∈ p.1.tenants) ∧ p.2.id = i then h.choose.1.lodged σ θ h.choose.2 else ref i
abbrev Ghost.housed : Ghost := γ.grow {i | i ∈ new.map (·.id)}
def Ghost.filled : Ghost := let R := withHouses σ γ new ref
  ((γ.housed new).grow {i | (l.with new).Has i}).switch w x (withTenants σ (l.with new) R ((γ.housed new).switch w x R).θ)
def Ghost.switchIn : Ghost := let ε := γ.filled σ l w x new ref
  { ε with ref := fun i => if (l.with new).Has i then ref i else ε.ref i, base := (γ.housed new).base
           debt := x.CleanIn σ (l.with new) ε.θ ∧
             Shown (printedIn (l.with new).houses x.tables) (w.1.copies ++ (l.with new).houses.flatMap (·.copies)) w.last γ.Ω ε.θ γ.ref }
/-- What is known at root A. -/
structure Founding (tables : List Table.V) (low high : ℕ) : Prop where
  (fine : γ.Fine w) (between : Between γ w) (lodged : LodgedIn σ l γ w) (founded : Founded (tenantsOf l tables) low high new)
  (sized : BareSized x (housedOf new tables) (γ.housed new) w) (plain : x.plain = none)
  (once : (tables.map (·.id)).Nodup) (own : ∀ t ∈ tables, t.Plain ∧ t.id ≺ γ.base ∧ t.Refers γ.Ω ref)
  old : γ.base ≼ low ∧ (∀ t ∈ w.1.copies.map (·.pieces) ++ w.1.syndromes, t.id < low) ∧ (∀ y ∈ l.all, y.id < low) ∧ low ≤ high ∧ high ≤ x.Y.id
end
namespace Founding
variable (h : Founding σ l γ w x new ref tables low high)
include h
local notation "l'" => Lodging.V.with l new
local notation "ε" => Ghost.filled σ l γ w x new ref
local notation "γ₁" => Ghost.switchIn σ l γ w x new ref
theorem same {k} (m : k ∈ w.1.copies) : k.pieces.id = k.whole.id := let ⟨_, _, e, _⟩ := (h.between.copies k m).2.1.pieces; e ▸ rfl
theorem fresh (m : X ∈ new) : low ≤ X.id ∧ X.id < x.Y.id := let k := (h.founded.each X m).2.2.2; ⟨k.1, k.2.1.trans_le h.old.2.2.2.2⟩
theorem between' : Between (γ.housed new) w := h.between.grow
  ⟨fun t m u => let ⟨_, a, e⟩ := mem_map.1 u; (h.old.2.1 t (mem_append_right _ m)).not_ge (e ▸ (h.fresh a).1),
    fun k m u => let ⟨_, a, e⟩ := mem_map.1 u; (h.old.2.1 _ (mem_append_left _ (mem_map_of_mem m))).not_ge (h.same m ▸ e ▸ (h.fresh a).1)⟩
theorem ids : (tables.map (·.id) ++ new.map (·.id)).Nodup := h.founded.ids h.once fun t m => h.old.1 _ (h.own t m).2.1
theorem lodges : Lodges l' x w.2.s.count := by
  have le : low ≤ x.Y.id := h.old.2.2.2.1.trans h.old.2.2.2.2
  refine h.founded.lodges (base := γ.base) h.once (fun t m => ⟨(h.own t m).2.1, h.old.1 _ (h.own t m).2.1⟩) (fun C m => ?_) h.lodged.once
    (h.lodged.apart.imp_right fun a y m => ⟨(a y m).1, h.old.2.2.1 y m, forall_mem_append.2 ⟨forall_mem_map.2 fun k u =>
      h.same u ▸ (a y m).2.2 _ (mem_append_left _ (mem_map_of_mem u)), fun t u => (a y m).2.2 t (mem_append_right _ u)⟩⟩)
    (fun t m => ⟨?_, h.old.2.1 t m⟩) h.sized.all le (le.trans h.sized.Y.2.2.2.2.1.le) h.plain
  · obtain ⟨X, z, a, b, -⟩ := h.lodged.houses C m; exact ⟨b.built.2, b.hashed.1, b.rider.2.1 ▸ mem_append_left _ (mem_map_of_mem a)⟩
  · obtain m | m := mem_append.1 m
    · obtain ⟨k, u, rfl⟩ := mem_map.1 m; exact h.same u ▸ (h.between.copies k u).2.2.2.1
    · exact (h.between.syndromes t m).2.2.1
theorem off {t} (m : t ∈ x.tables) : ¬(l').Has t.toTable.id := fun ⟨y, u, e⟩ => (h.lodges.apart.2 y u).2.2 t m e.symm
theorem offY : ¬(l').Has x.Y.id := fun ⟨y, u, e⟩ => (h.lodges.apart.2 y u).2.1 e
theorem off' (m : t ∈ housedOf new tables ++ (w.1.copies.map (·.pieces) ++ w.1.syndromes)) : ¬(l').Has t.id :=
  let ⟨_, a, e⟩ := mem_map.1 (h.sized.all ▸ m :); e ▸ h.off a
theorem between'' : Between ((γ.housed new).grow {i | (l').Has i}) w := h.between'.grow
  ⟨fun t m => h.off' (by simp [m]), fun k m => h.same m ▸ h.off' (by simp [mem_map_of_mem m])⟩
theorem sized' : BareSized x (housedOf new tables) ((γ.housed new).grow {i | (l').Has i}) w := { h.sized with
  own t m := (h.sized.own t m).imp_right .inl, Y := let ⟨a, b, d, e, f⟩ := h.sized.Y; ⟨a, b, d, e.union h.offY, f⟩ }
theorem fine' : ((γ.housed new).grow {i | (l').Has i}).Fine w :=
  (h.fine.grow fun _ u => let ⟨_, a, e⟩ := mem_map.1 u; e ▸ (h.fresh a).2.trans h.sized.Y.2.2.2.2.1).grow fun _ ⟨y, u, e⟩ => e ▸ (h.lodges.apart.2 y u).1
omit h in
theorem tenants_off {l R θ i} (n : ¬l.Has i) : withTenants σ l R θ i = R i := dif_neg fun ⟨p, m, e⟩ => n ⟨p.2, mem_flatMap.2 ⟨p.1, m⟩, e⟩
theorem houses_off {i} (n : i < low) : withHouses σ γ new ref i = ref i := by
  rw [withHouses, find?_eq_none.2 fun X m => by simpa using (n.trans_le (h.fresh m).1).ne']; rfl
theorem houses_at (m : X ∈ new) : withHouses σ γ new ref X.id = if X.toTable.hashed then X.toTable.under γ.Ω else X.gathered σ ref := by
  obtain ⟨C, e⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := fun C : House.V => C.id = X.id).2 ⟨X, m, by simp⟩)
  rw [withHouses, e, inj_on_of_nodup_map h.founded.once (mem_of_find?_eq_some e) m (by simpa using find?_some e)]; rfl
theorem ref_at {i} (b : i ≺ (γ.housed new).base) (n : ¬(l').Has i) : (ε).ref i = withHouses σ γ new ref i := (if_pos (Or.inl b)).trans (tenants_off n)
theorem ref_low {i} (b : i ≺ γ.base) : (γ₁).ref i = ref i :=
  if n : _ then if_pos n else (if_neg n).trans ((h.ref_at (.inl b) n).trans (h.houses_off (h.old.1 i b)))
theorem θ_off {i} (n : ∀ t ∈ x.tables, t.toTable.id ≠ i) : (γ₁).θ i = (ε).ref i :=
  StageSized.other fun k => let ⟨t, m, e⟩ := (closes_bare h.sized.none.1).1 k; n t m e
theorem stay {i} (b : i ≺ γ.base) (n : ∀ t ∈ tables, t.id ≠ i) : (γ₁).θ i = (γ₁).ref i := by
  have no : ¬(l').Has i := fun ⟨y, u, e⟩ => by
    obtain ⟨X, a, u⟩ := mem_flatMap.1 u
    exact (mem_append.1 a).elim (fun a => n _ (h.founded.tenant a u).1 e) fun a => (h.lodged.apart.2 y (mem_flatMap.2 ⟨X, a, u⟩)).1 (e ▸ b)
  refine (h.θ_off fun t m e => ?_).trans (if_neg no).symm
  exact (h.sized.cases h.between' m).elim (fun u => (of_housed u).elim (n _ ·.1 e) fun ⟨X, a, p⟩ => (h.old.1 i b).not_ge (e ▸ p ▸ (h.fresh a).1))
    fun u => u.2.2 (.inl (e ▸ b))
theorem lodging (m : X ∈ (l').houses) : X.Lodges σ (γ₁).θ := fun y u => by
  have has : ∃ p : House.V × Tenant.V, (p.1 ∈ (l').houses ∧ p.2 ∈ p.1.tenants) ∧ p.2.id = y.id := ⟨(X, y), ⟨m, u⟩, rfl⟩
  have mem := mem_flatMap.2 ⟨X, m, u⟩
  obtain ⟨e, e'⟩ := house_same h.lodges.apart.1 has.choose_spec.1.1 m has.choose_spec.1.2 u has.choose_spec.2
  refine (h.θ_off (h.lodges.apart.2 y mem).2.2).trans ((if_pos (Or.inr ⟨y, mem, rfl⟩)).trans ((dif_pos has).trans ?_))
  rw [e, e']; refine House.V.lodged_congr ?_
  obtain ⟨t, a, k⟩ := mem_map.1 (h.lodges.houses X m).2.1
  have R {i} (n : ¬(l').Has i) : ((γ.housed new).refs x (withHouses σ γ new ref)) i = (ε).ref i := by
    refine if_ctx_congr ⟨.inl, (·.resolve_right n)⟩ (fun _ => (tenants_off n).symm) fun _ => by rw [h.sized.none.1]; rfl
  have s {X θ} := (congrFun h.sized.housed _).trans (h.sized.laid.2.1.switch_mem (F := F) (X := X) (θ := θ) (mem_map_of_mem (f := Placed.V.slab) a))
  rw [show X.id = t.slab.id from congrArg (·.id) k.symm]
  let δ : Ghost := { γ.housed new with θ := (γ.housed new).refs x (withHouses σ γ new ref), ref := (γ.housed new).refs x (withHouses σ γ new ref) }
  have e := decoded_congr (w := w) (γ' := δ) (γ := { (γ.housed new).grow {i | (l').Has i} with θ := (ε).ref, ref := (ε).ref }) h.plain rfl (R h.offY)
    fun t m => R (h.off m)
  exact s.trans (Eq.trans (by rw [e]; rfl) s.symm)
theorem refs : ∀ t ∈ housedOf new tables, t.Refers γ.Ω (withTenants σ l' (withHouses σ γ new ref) θ) := fun t m => by
  have n := tenants_off (σ := σ) (R := withHouses σ γ new ref) (θ := θ) (h.off' (mem_append_left _ m))
  replace m := of_housed m
  obtain ⟨m, -⟩ | ⟨X, m, rfl⟩ := m
  · exact refers_congr (h.own t m).2.2 (n.trans (h.houses_off (h.old.1 _ (h.own t m).2.1)))
  replace n := n.trans (h.houses_at m); have b := (h.founded.each X m).1
  unfold Table.V.Refers; split <;> rename_i e
  · exact n.trans (if_pos e)
  obtain ⟨p, q⟩ := b.gathered_clean (n.trans (if_neg e)) fun y u => refers_bits (h.own _ (h.founded.tenant m u).1).2.2
  exact ⟨p, fun _ a _ d _ f _ g _ i row j => ⟨(q _ a _ d _ f _ g _ i).1 row j, (q _ a _ d _ f _ g _ i).2.unused row j⟩⟩
theorem fineIn : (γ₁).Fine w := by
  have f : (ε).Fine w := h.fine'.reread ..
  exact { f with
    base := fun i u => h.fine'.base i (.inl u), plain := f.plain.any
    onU := by have := f.onU; revert this; cases w.1.onU; exacts [id, .imp fun _ => .imp fun _ u => { u with }] }
theorem clipped {t} (m : t ∈ x.tables) : 0 < t.slab.J1 * t.slab.A * t.slab.J2 * t.slab.rows ∧ clip (t.slab.shape c) ((γ₁).θ t.slab.id) = (γ₁).θ t.slab.id := by
  obtain ⟨-, ok, cards, -⟩ := h.sized.laid
  have e := mem_map_of_mem (f := Placed.V.slab) m; obtain ⟨-, -, -, _, _, _, _⟩ := ok.each _ e
  exact ⟨by positivity, by rw [show (γ₁).θ _ = _ from (congrFun h.sized.housed _).trans (ok.switch_mem e), cards]; exact clip_clip ..⟩
theorem clipped' (m : X ∈ (l').houses) (u : y ∈ X.tenants) : y.toTable.Plain ∧ 0 < y.toTable.J1 * y.toTable.A * y.toTable.J2 * y.rows ∧
    clip (y.toTable.slab.shape c) ((γ₁).θ y.id) = (γ₁).θ y.id :=
  let k := (h.lodges.houses X m).1.each y u; ⟨k.1, k.2.2.2.1, by rw [h.lodging m y u]; exact clip_clip ..⟩
theorem wholes : (w.1.copies ++ (l').houses.flatMap (·.copies)).map (·.whole) = w.1.copies.map (·.whole) ++ l.all.map (·.toTable) := by
  rw [map_append, flatMap_append, flatMap_eq_nil_iff.2 fun X m => (h.founded.each X m).2.2.1, nil_append, Lodging.V.all, map_flatMap, map_flatMap]
  exact congrArg _ (flatMap_congr fun C m => let ⟨_, _, _, b, _⟩ := h.lodged.houses C m; b.wholes)
theorem rider {k C} (m : k ∈ w.1.copies) (u : C ∈ (l').houses) (e : C.id = k.whole.id) : C ∈ l.houses ∧ ∃ X, X.Copied C w.last k ∧ Refers σ γ w X := by
  replace u := (mem_append.1 u).resolve_left fun u => (h.old.2.1 _ (mem_append_left _ (mem_map_of_mem m))).not_ge (h.same m ▸ e ▸ (h.fresh u).1)
  obtain ⟨X, z, a, b, d⟩ := h.lodged.houses C u
  obtain rfl := inj_on_of_nodup_map (h.sized.once h.between').1 a m ((congrArg (·.id) b.rider.1).trans e)
  exact ⟨u, X, b, d⟩
/-- A hashed table of the stage is printed, if it is no copy. -/
theorem printed {t} (m : t ∈ x.tables) (hashed : t.toTable.hashed) (own : ∀ k ∈ w.1.copies, k.whole.id = t.toTable.id → k.source = none) :
    t ∈ printedIn (l').houses x.tables := printedIn_own m fun X u e => by
  obtain ⟨s, a, k⟩ := mem_map.1 (h.lodges.houses X u).2.1
  obtain rfl := inj_on_of_nodup_map h.sized.apart a m ((congrArg (·.id) k).trans e)
  obtain u | u := mem_append.1 u
  · obtain ⟨b, -, -, -, -, each⟩ := h.founded.each X u; obtain ⟨y, v⟩ := exists_mem_of_ne_nil _ b.some; obtain ⟨-, p, q⟩ := each y v
    rw [k, p] at hashed; simp_all
  · obtain ⟨_, z, a, b, -⟩ := h.lodged.houses X u; simpa [b.rider.2.2] using own z a (by rw [b.rider.1, k])
theorem apart {i} (n : ¬∃ y ∈ l.all, y.id = i) (n' : ∀ k ∈ w.1.copies, k.whole.id ≠ i) : ∀ k ∈ w.1.copies ++ (l').houses.flatMap (·.copies), k.whole.id ≠ i :=
  forall_mem_map (P := fun t : Table.V => t.id ≠ i).1 (h.wholes ▸ forall_mem_append.2 ⟨forall_mem_map.2 n', forall_mem_map.2 fun y m e => n ⟨y, m, e⟩⟩)
theorem apart' {t} (m : t ∈ x.tables) (n' : ∀ k ∈ w.1.copies, k.whole.id ≠ t.toTable.id) :
    ∀ k ∈ w.1.copies ++ (l').houses.flatMap (·.copies), k.whole.id ≠ t.toTable.id :=
  h.apart (fun ⟨y, u, e⟩ => h.off m ⟨y, by simp [Lodging.V.all] at u ⊢; tauto, e⟩) n'
theorem apart_low {i} (b : i ≺ γ.base) : ∀ k ∈ w.1.copies ++ (l').houses.flatMap (·.copies), k.whole.id ≠ i :=
  h.apart (fun ⟨y, u, e⟩ => (h.lodged.apart.2 y u).1 (e ▸ b)) fun k m e => (h.between.copies k m).2.2.2.1 (e ▸ b)
/-- What wp_print asks of the copies. -/
theorem copies : let all := w.1.copies ++ (l').houses.flatMap (·.copies); (∀ k ∈ all, k.pieces.id = k.whole.id) ∧ (all.map (·.whole.id)).Nodup ∧
    ∀ k ∈ all, k.source = none → 0 < w.2.d.queries.size ∧ k.Prints w.last (w.2.d.queries.size - 1) ∧
      k.pieces ∈ (printedIn (l').houses x.tables).map (·.toTable) ∧ ∀ d ∈ k.queried, d.table.toTable.Refers γ.Ω γ.ref := by
  have its k (m : k ∈ (l').houses.flatMap (·.copies)) : ∃ C ∈ l.houses, k ∈ C.copies := by
    obtain ⟨C, a, b⟩ := mem_flatMap.1 m
    exact ⟨C, (mem_append.1 a).resolve_left fun u => by simp [(h.founded.each C u).2.2.1] at b, b⟩
  have copy k m := let ⟨C, a, b⟩ := its k m; let ⟨X, z, d, e, f⟩ := h.lodged.houses C a; let ⟨pos, of, _, _, _, last, _⟩ := h.between.copies z d
    Exists.intro C (Exists.intro X (And.intro (And.intro a (And.intro pos (And.intro e.hashed.2 f)))
      (e.copy of (Nat.pos_of_dvd_of_pos (h.fine.last pos).g (by decide)) b)))
  refine ⟨forall_mem_append.2 ⟨fun k => h.same, fun k m => let ⟨_, _, _, e, _⟩ := copy k m; e ▸ rfl⟩, ?_, forall_mem_append.2 ⟨fun k m none => ?_, fun k m none => ?_⟩⟩
  · have := congrArg (map (·.id)) h.wholes; simp only [map_map, map_append, Function.comp_def] at this ⊢
    exact this ▸ nodup_append.2 ⟨(h.sized.once h.between').1, h.lodged.apart.1, forall_mem_map.2 fun k m => forall_mem_map.2 fun y u =>
      (h.lodged.apart.2 y u).2.2 _ (mem_append_left _ (mem_map_of_mem m))⟩
  · obtain ⟨pos, of, -, -, -, last, each⟩ := h.between.copies k m; obtain ⟨t, a, e⟩ := mem_map.1 (h.sized.pieces m)
    refine ⟨pos, (last ▸ of).prints (h.fine.last pos) none fun d u => (each d u).1, e ▸ mem_map_of_mem (h.printed a (e ▸ (h.between.same m).2)
      fun k' m' e' => ?_), fun d u => (each d u).2.1⟩
    rwa [inj_on_of_nodup_map (h.sized.once h.between').1 m' m (e'.trans (e ▸ h.same m))]
  · obtain ⟨C, X, ⟨a, pos, own, refs⟩, e, ⟨y, u, is⟩, k'⟩ := copy k m; obtain ⟨o, s, v, one, P⟩ := k' none
    obtain ⟨-, p, q⟩ := refs.2 s v; rw [if_pos o] at q
    exact ⟨pos, P q.1 q.2.1, e ▸ is ▸ mem_map_of_mem (h.lodges.printed (mem_append_right _ a) (own.trans o) u),
      forall_mem_map (P := (Table.V.Refers · γ.Ω γ.ref)).1 (by rwa [one, forall_mem_singleton])⟩
variable (held : ∀ t ∈ printedIn (l.with new).houses x.tables, t.toTable.hashed → (∀ k ∈ w.1.copies ++ (l.with new).houses.flatMap (·.copies), k.whole.id ≠ t.toTable.id) →
    Table.asHashed.V t.toTable ∈ w.2.b.hashed) (roots : ∀ k ∈ w.1.copies, Table.asHashed.V k.pieces ∈ w.2.b.hashed)
include held roots
theorem within : Within x ((γ₁).inner l') w := by
  have k : Within x ε w := (h.sized'.wide h.between'').within h.between'' h.fine' (h.fine'.roots ▸ h.refs) fun t m a => if e : ∃ k ∈ w.1.copies, k.whole.id = t.toTable.id then ?_
    else held t (h.printed m a fun k m n => absurd ⟨k, m, n⟩ e) a (h.apart' m fun k m n => e ⟨k, m, n⟩)
  swap
  · obtain ⟨y, m', e⟩ := e; obtain ⟨t', m'', e'⟩ := mem_map.1 (h.sized.pieces m')
    obtain rfl := inj_on_of_nodup_map h.sized.apart m m'' (by rw [e', h.same m', e])
    exact e' ▸ roots _ m'
  have e : ((γ₁).inner l').ref = (ε).ref := funext fun i => if n : (l').Has i then (if_pos n).trans (h.θ_off fun t m e => h.off m (e ▸ n))
    else (if_neg n).trans (if_neg n)
  refine { k with tables := e ▸ k.tables, Y := let ⟨a, b, d, e, f⟩ := k.Y; ⟨a, b, d, fun u => e (.inl u), f⟩, switched := ?_, lodged := e ▸ k.lodged }
  rw [e, decoded_congr (γ' := (γ₁).inner l') (γ := ε) h.plain rfl rfl fun _ _ => congrFun e _]; exact k.switched
omit roots in
theorem refers (m : X ∈ (l').houses) (free : X.toTable.hashed = false) : Refers σ γ₁ w X := by
  replace m := (mem_append.1 m).resolve_right fun u => let ⟨_, _, _, b, _⟩ := h.lodged.houses X u; by simp [b.hashed.1] at free
  have own y (u : y ∈ X.tenants) := h.own _ (h.founded.tenant m u).1
  have n : ¬(l').Has X.id := let ⟨_, a, e⟩ := mem_map.1 (h.lodges.houses X (mem_append_left _ m)).2.1; fun u => h.off a (by rw [e]; exact u)
  refine ⟨(if_neg n).trans ((h.ref_at (.inr (mem_map_of_mem m)) n).trans ((h.houses_at m).trans ((if_neg (by simp [free])).trans
    (House.V.gathered_congr fun y u => h.ref_low (own y u).2.1).symm))), fun y u => ⟨.inl (own y u).2.1, refers_congr (own y u).2.2 (h.ref_low (own y u).2.1), ?_⟩⟩
  obtain ⟨-, p, q⟩ := (h.founded.each X m).2.2.2.2.2 y u
  split <;> rename_i o
  · have coded : y.toTable.coded ≠ [] := by simpa [q] using o
    have hashed := ((own y u).1.coded coded).1
    exact ⟨hashed, coded, held _ (h.lodges.printed (mem_append_left _ m) o u) hashed (h.apart_low (own y u).2.1)⟩
  · simp_all
omit held roots
theorem clean (k : x.CleanIn σ l' θ) : ∀ t ∈ printedIn (l').houses x.tables, t.toTable.Clean θ := fun t m =>
  (of_printedIn m).elim (k.1.1 t) fun ⟨X, a, y, b, e⟩ => e ▸ (k.2 X a).2 y b
theorem placed (m : t ∈ tables) : t ∈ x.tables.map (·.toTable) ∨ ∃ X ∈ new, ∃ y ∈ X.tenants, y.toTable = t :=
  (em (Among' new t.id)).symm.imp (fun n => h.sized.all ▸ mem_append_left _ (housed_own h.ids m n)) fun ⟨X, a, y, b, e⟩ =>
    ⟨X, a, y, b, inj_on_of_nodup_map h.once (h.founded.tenant a b).1 m e⟩
/-- If the decoded matrix is the reference and the copies are right, the claim held before. -/
theorem back {owed : Tabs F → F} (same : ∀ id, id ≺ γ.base → ∀ y, w.1.Has id y → ref id = γ.θ id) (holds : (γ₁).Holds w (r + owed (γ₁).θ))
    (picks : ∀ y ∈ w.1.copies, y.Picks w.last (w.last.u (γ₁).μ) (y.fold w.last.toFolded (γ₁).θ)) :
    (∀ t ∈ tables ++ w.1.copies.map (·.pieces) ++ l.all.map (·.toTable), t.Clean (γ₁).θ ∧ ∀ i, Bit ((γ₁).θ t.id i)) ∧
    (∀ t ∈ tables, t.hashed → l.Worded t → (γ₁).θ t.id = (γ₁).ref t.id) ∧
    ((∀ t ∈ tables, ∀ y, w.1.Has t.id y → (γ₁).θ t.id = (γ₁).ref t.id) → owed (γ₁).θ = owed γ.θ →
      (∀ y ∈ l.returned w.1, y.IsBy w.last (γ₁).θ γ.ref) → γ.Holds w (r + owed γ.θ)) := by
  obtain ⟨holds, clean, shown, prints⟩ := holds; have some := h.fine.low.o.state.2.1
  have laid (t : Table.V) (m : t ∈ x.tables.map (·.toTable)) : t.Clean (γ₁).θ ∧ ∀ i, Bit ((γ₁).θ t.id i) := by
    replace m := mem_map.1 m; obtain ⟨s, m, rfl⟩ := m; exact ⟨clean.1.1 s m, bits_of_clean some (h.clipped m).1 (h.clipped m).2 (clean.1.1 s m)⟩
  have lodger X (m : X ∈ (l').houses) y (u : y ∈ X.tenants) : y.toTable.Clean (γ₁).θ ∧ ∀ i, Bit ((γ₁).θ y.id i) :=
    have k := (clean.2 X m).2 y u; ⟨k, bits_of_clean some (h.clipped' m u).2.1 (h.clipped' m u).2.2 k⟩
  refine ⟨forall_mem_append.2 ⟨forall_mem_append.2 ⟨fun t m => (h.placed m).elim (laid t) fun ⟨X, a, y, b, e⟩ => e ▸ lodger X (mem_append_left _ a) y b,
    forall_mem_map.2 fun k m => laid _ (h.sized.pieces m)⟩, forall_mem_map.2 (forall_mem_flatMap.2 fun X m => lodger X (mem_append_right _ m))⟩,
    fun t m u worded => ?_, fun agree owes is => ?_⟩
  · obtain ⟨-, b, R⟩ := h.own t m
    refine Eq.trans ?_ ((h.ref_low b).trans ((if_pos u).mp R)).symm
    obtain p | ⟨X, a, y, v, rfl⟩ := h.placed m
    · obtain ⟨s, k, rfl⟩ := mem_map.1 p
      exact (if_pos u).mp (shown s (h.printed k u fun z n e => (h.apart_low b z (mem_append_left _ n) e).elim) u (h.apart_low b))
    · have coded := worded.resolve_right (by simp [(h.founded.tenant a v).2])
      exact (if_pos u).mp (shown _ (h.lodges.printed (mem_append_left _ a) (by simpa [((h.founded.each X a).2.2.2.2.2 y v).2.2] using coded) v) u (h.apart_low b))
  have μ : (γ₁).μ = γ.μ := reread_same h.fine' _ fun id y m => (h.between.rows id y m).elim (fun lt => ?_) fun ⟨Y, u, e⟩ => ?_
  rotate_left
  · refine Eq.trans (b := (γ₁).ref id) ?_ ((h.ref_low lt).trans (same id lt y m))
    by_cases e : ∃ t ∈ tables, t.id = id; · obtain ⟨t, u, rfl⟩ := e; exact agree t u y m
    exact h.stay lt (by simpa using e)
  · obtain ⟨-, a, -, -, -, b⟩ := h.between.syndromes Y u; subst e
    obtain ⟨s, k, rfl⟩ := mem_map.1 (h.sized.all ▸ (by simp [u] : Y ∈ _ ++ (_ ++ w.1.syndromes)) :)
    have n := (h.sized.once h.between').2 _ (mem_append_right _ u)
    exact ((if_pos a).mp (shown s (h.printed k a fun z v e => (n z v e).elim) a (h.apart' k n))).trans ((if_pos a).mp b).symm
  rw [owes, μ] at holds
  obtain ⟨L, lies, pays⟩ := h.between.pays
  refine ⟨holds, pays fun y m => ⟨_, μ ▸ picks y m, ?_⟩⟩
  obtain ⟨pos, of, -, -, -, e, each⟩ := h.between.copies y m
  rw [← e] at of lies ⊢
  have g := (h.fine.last pos).g
  refine fold_is of (lies (ne_nil_of_mem m)) g ?_ fun t u card a j1 b i d j2 f row g lane k => ?_
  · by_cases n : y.source = none; · exact prints y (mem_append_left _ m) n
    cases f : l.houses.find? (·.id = y.whole.id) with
    | none => exact of.isBy.1 (is y (mem_filter.2 ⟨mem_flatMap.2 ⟨y, m, by simp [f]⟩, Option.isSome_iff_ne_none.2 n⟩))
    | some C =>
      have u := mem_append_right new (mem_of_find?_eq_some f)
      obtain ⟨-, X, a, b⟩ := h.rider m u (by simpa using find?_some f)
      refine a.is of g b.1 (clean.2 C u).1 fun k v => ?_
      by_cases n : k.source = none; swap; · exact is k (mem_filter.2 ⟨mem_flatMap.2 ⟨y, m, by simpa [f]⟩, Option.isSome_iff_ne_none.2 n⟩)
      have v' := mem_append_right w.1.copies (mem_flatMap.2 ⟨C, u, v⟩)
      exact (isBy_iff fun d s => ((h.copies.2.2 k v' n).2.1.mem s).2.1).2 (prints k v' n)
  obtain ⟨one, n, -⟩ := of.own t u; obtain ⟨q, v, rfl⟩ := map_eq_singleton_iff.1 one
  exact (((if_neg (by simp [n])).mp (each q (by simp [v])).2.1).2 j1 b j2 f i d card a lane k row g).2
end Founding
end Readable.Direct
