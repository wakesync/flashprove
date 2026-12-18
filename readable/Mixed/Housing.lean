-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tables of a stage with houses, and those of its fingerprint. -/
import Mixed.Copied
import Mixed.Printed
import Mixed.Later
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL List
variable [Setting] [Unclassed] {new : List House.V} {ts tables riders : List Table.V} {t : Table.V} {X C : House.V} {y : Tenant.V} {l : Lodging.V} {x : Stage.V} {n : ℕ}
/-- Tenants give way to their houses. -/
def housedOf (new : List House.V) (ts : List Table.V) : List Table.V :=
  (ts.map fun t => (new.find? (·.tenants.any (·.toTable.id = t.id))).elim t (·.toTable)).eraseDupsBy (·.id = ·.id)
def Among' (new : List House.V) (id : ℕ) : Prop := ∃ X ∈ new, ∃ y ∈ X.tenants, y.id = id
theorem housed_step (m : t ∈ ts.map fun t => (new.find? (·.tenants.any (·.toTable.id = t.id))).elim t (·.toTable)) :
    t ∈ ts ∧ ¬Among' new t.id ∨ ∃ X ∈ new, t = X.toTable := by
  obtain ⟨u, k, rfl⟩ := mem_map.1 m; clear m
  cases e : new.find? _; exacts [.inl ⟨k, by simpa [Among'] using e⟩, .inr ⟨_, mem_of_find?_eq_some e, rfl⟩]
theorem of_housed (m : t ∈ housedOf new ts) : t ∈ ts ∧ ¬Among' new t.id ∨ ∃ X ∈ new, t = X.toTable :=
  housed_step ((kinds_perm Table.V.id _).1 t m)
theorem housed_mem (once : (ts.map (·.id) ++ new.map (·.id)).Nodup) {u} (m : u ∈ ts) :
    (new.find? (·.tenants.any (·.toTable.id = u.id))).elim u (·.toTable) ∈ housedOf new ts := by
  have a := mem_map_of_mem (f := fun t : Table.V => (new.find? (·.tenants.any (·.toTable.id = t.id))).elim t (·.toTable)) m
  obtain ⟨b, k, e⟩ := mem_flatMap.1 ((kinds_perm Table.V.id _).2.symm.subset a)
  have sub {t} (m : t ∈ _) : t ∈ ts ++ new.map (·.toTable) := mem_append.2 ((housed_step m).imp And.left fun ⟨_, m, e⟩ => e ▸ mem_map_of_mem m)
  rwa [← inj_on_of_nodup_map (f := (·.id)) (by simpa [Function.comp_def] using once) (sub ((kinds_perm Table.V.id _).1 b k)) (sub a) (by simpa using (mem_filter.1 e).2)]
theorem housed_own (once : (ts.map (·.id) ++ new.map (·.id)).Nodup) (m : t ∈ ts) (own : ¬Among' new t.id) : t ∈ housedOf new ts := by
  have := housed_mem once m; rwa [find?_eq_none.2 (by simpa [Among'] using own)] at this
theorem house_same (apart : ((new.flatMap (·.tenants)).map (·.id)).Nodup) (m : X ∈ new) (m' : C ∈ new) {y'} (u : y ∈ X.tenants) (v : y' ∈ C.tenants)
    (e : y.id = y'.id) : X = C ∧ y = y' := by
  refine ⟨by_contra fun ne => ?_, inj_on_of_nodup_map apart (mem_flatMap.2 ⟨_, m, u⟩) (mem_flatMap.2 ⟨_, m', v⟩) e⟩
  rw [map_flatMap] at apart
  have : Std.Symm (Function.onFun List.Disjoint fun X : House.V => X.tenants.map (·.id)) := ⟨fun _ _ => List.Disjoint.symm⟩
  exact (nodup_flatMap.1 apart).2.forall m m' ne (mem_map_of_mem u) (e ▸ mem_map_of_mem v)
theorem housed_house (once : (ts.map (·.id) ++ new.map (·.id)).Nodup) (apart : ((new.flatMap (·.tenants)).map (·.id)).Nodup) (m : X ∈ new)
    (u : y ∈ X.tenants) (v : y.toTable ∈ ts) : X.toTable ∈ housedOf new ts := by
  have := housed_mem once v
  cases e : new.find? (·.tenants.any (·.toTable.id = y.toTable.id)) with
  | none => exact absurd (any_eq_true.2 ⟨y, u, by simp⟩) (find?_eq_none.1 e X m)
  | some C =>
    obtain ⟨y', a, b⟩ := any_eq_true.1 (find?_some e :)
    rwa [e, (house_same apart (mem_of_find?_eq_some e) m a u (of_decide_eq_true b)).1] at this
def tenantsOf (l : Lodging.V) (tables : List Table.V) : List Tenant.V := tables.filterMap fun t => (l.tenancies.lookup t.id).map (⟨t, ·, 0⟩)
theorem mem_tenantsOf : y ∈ tenantsOf l tables → y.toTable ∈ tables ∧ l.tenancies.lookup y.id = some y.toTenancy := fun m => by
  obtain ⟨t, k, e⟩ := mem_filterMap.1 m; obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨k, a⟩
theorem tenantsOf_once (once : (tables.map (·.id)).Nodup) : ((tenantsOf l tables).map (·.id)).Nodup :=
  pairwise_map.2 ((pairwise_map.1 once).filterMap _ fun _ _ n _ a _ b => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 b; exact n)
namespace Founded
variable {low high : ℕ} (F : Founded (tenantsOf l tables) low high new)
include F
theorem tenant (m : X ∈ new) (u : y ∈ X.tenants) : y.toTable ∈ tables ∧ l.tenancies.lookup y.id = some y.toTenancy := by
  obtain ⟨⟨z, a, b, d⟩, -⟩ := (F.each X m).2.2.2.2.2 y u; rw [Tenant.V.id, b, d]; exact mem_tenantsOf a
theorem ids (once : (tables.map (·.id)).Nodup) (old : ∀ t ∈ tables, t.id < low) : (tables.map (·.id) ++ new.map (·.id)).Nodup :=
  nodup_append.2 ⟨once, F.once, forall_mem_map.2 fun t m => forall_mem_map.2 fun X u => ((old t m).trans_le (F.each X u).2.2.2.1).ne⟩
/-- The houses of the stage that begins. -/
theorem lodges {base : Set ℕ} (once : (tables.map (·.id)).Nodup) (own : ∀ t ∈ tables, t.id ≺ base ∧ t.id < low)
    (old : ∀ C ∈ l.houses, C.Built ∧ C.toTable.hashed ∧ C.toTable ∈ riders) (once' : (l.houses.map (·.id)).Nodup)
    (apart : (l.all.map (·.id)).Nodup ∧ ∀ y ∈ l.all, base ∌ y.id ∧ y.id < low ∧ ∀ t ∈ riders, t.id ≠ y.id) (far : ∀ t ∈ riders, base ∌ t.id ∧ t.id < low)
    (all : x.tables.map (·.toTable) = housedOf new tables ++ riders) (Y : low ≤ x.Y.id) (le : low ≤ n) (plain : x.plain = none) :
    Lodges { l with houses := new ++ l.houses } x n := by
  have ids := F.ids once fun t m => (own t m).2
  refine ⟨forall_mem_append.2 ⟨fun X m => ?_, fun C m => ⟨(old C m).1, by simp [all, old C m], by simp [old C m]⟩⟩, ⟨?_, ?_⟩, plain, ?_⟩
  · obtain ⟨b, one, -⟩ := F.each X m; obtain ⟨y, u⟩ := exists_mem_of_ne_nil _ b.some
    exact ⟨b, all ▸ mem_append_left _ (housed_house ids F.apart m u (F.tenant m u).1), fun _ => one⟩
  · simp only [Lodging.V.all, flatMap_append, map_append]
    exact nodup_append.2 ⟨F.apart, apart.1, forall_mem_map.2 (forall_mem_flatMap.2 fun X m y u => forall_mem_map.2 fun z v e =>
      (apart.2 z v).1 (e ▸ (own _ (F.tenant m u).1).1))⟩
  · have tabs {P : Table.V → Prop} (h : ∀ t ∈ housedOf new tables ++ riders, P t) : ∀ t ∈ x.tables, P t.toTable := forall_mem_map.1 (all ▸ h)
    simp only [Lodging.V.all, flatMap_append]
    refine forall_mem_append.2 ⟨forall_mem_flatMap.2 fun X m y u => ?_, fun y m => ?_⟩
    · obtain ⟨a, b⟩ := own _ (F.tenant m u).1
      refine ⟨b.trans_le le, (b.trans_le Y).ne, tabs (P := (·.id ≠ y.id)) (forall_mem_append.2 ⟨fun t k e => ?_, fun t k e => (far t k).1 (e ▸ a)⟩)⟩
      exact (of_housed k).elim (·.2 ⟨X, m, y, u, e.symm⟩) fun ⟨C, k, p⟩ => (b.trans_le (F.each C k).2.2.2.1).ne (e.symm.trans (congrArg _ p))
    · obtain ⟨a, b, d⟩ := apart.2 y m
      refine ⟨b.trans_le le, (b.trans_le Y).ne, tabs (P := (·.id ≠ y.id)) (forall_mem_append.2 ⟨fun t k e => ?_, d⟩)⟩
      exact (of_housed k).elim (fun p => a (e ▸ (own t p.1).1)) fun ⟨C, k, p⟩ => (b.trans_le (F.each C k).2.2.2.1).ne (e.symm.trans (congrArg _ p))
  · rw [map_append]; exact nodup_append.2 ⟨F.once, once', forall_mem_map.2 fun X m => forall_mem_map.2 fun C k =>
      ((far _ (old C k).2.2).2.trans_le (F.each X m).2.2.2.1).ne'⟩
end Founded

/-- Houses whose tenants keep their own words give way to these. -/
def printedIn (houses : List House.V) (tables : List Placed.V) : List Placed.V := tables.flatMap fun t =>
  (houses.find? fun X => X.toTable.id = t.toTable.id ∧ X.ownWords).elim [t] (·.tenants.map (⟨·.toTable, 0⟩))
theorem of_printedIn {tables u} (m : u ∈ printedIn new tables) : u ∈ tables ∨ ∃ X ∈ new, ∃ y ∈ X.tenants, u = ⟨y.toTable, 0⟩ := by
  obtain ⟨t, a, b⟩ := mem_flatMap.1 m
  cases e : new.find? _ <;> rw [e] at b
  · exact .inl (mem_singleton.1 b ▸ a)
  · obtain ⟨y, u, rfl⟩ := mem_map.1 b; exact .inr ⟨_, mem_of_find?_eq_some e, y, u, rfl⟩
theorem printedIn_own {tables u} (m : u ∈ tables) (own : ∀ X ∈ new, X.id = u.toTable.id → X.ownWords = false) : u ∈ printedIn new tables :=
  mem_flatMap.2 ⟨u, m, by rw [find?_eq_none.2 (by simpa using own)]; exact mem_singleton_self _⟩
namespace Lodges
variable (h : Lodges l x n)
include h
theorem printed (m : X ∈ l.houses) (own : X.ownWords) (u : y ∈ X.tenants) : ⟨y.toTable, 0⟩ ∈ printedIn l.houses x.tables := by
  obtain ⟨t, a, e⟩ := mem_map.1 (h.houses X m).2.1
  refine mem_flatMap.2 ⟨t, a, ?_⟩
  cases k : l.houses.find? _ with
  | none => simpa [e, own] using find?_eq_none.1 k X m
  | some C =>
    obtain rfl := inj_on_of_nodup_map h.once (mem_of_find?_eq_some k) m ((of_decide_eq_true (find?_some k :)).1.trans (congrArg (·.id) e))
    exact mem_map_of_mem u
theorem printed_once (apart : (x.tables.map (·.toTable.id)).Nodup) : ((printedIn l.houses x.tables).map (·.toTable.id)).Nodup := by
  rw [printedIn, map_flatMap]
  refine nodup_flatMap.2 ⟨fun t m => ?_, (pairwise_map.1 apart).imp_of_mem fun {t u} a b ne i p q => ?_⟩
  · cases k : l.houses.find? _; · simp
    simpa [Function.comp_def] using (h.houses _ (mem_of_find?_eq_some k)).1.apart
  have off {X} (m : X ∈ l.houses) {y} (v : y ∈ X.tenants) := (h.apart.2 y (mem_flatMap.2 ⟨X, m, v⟩)).2.2
  revert p q; dsimp only
  cases k : l.houses.find? _ <;> cases k' : l.houses.find? _ <;> simp only [Option.elim, map_map, map_singleton, mem_singleton, mem_map, Function.comp_apply]
  · rintro rfl; exact ne
  · rintro rfl ⟨y, v, e⟩; exact off (mem_of_find?_eq_some k') v t a e.symm
  · rintro ⟨y, v, e⟩ rfl; exact off (mem_of_find?_eq_some k) v u b e.symm
  · rintro ⟨y, v, rfl⟩ ⟨y', v', e⟩
    obtain ⟨rfl, -⟩ := house_same h.apart.1 (mem_of_find?_eq_some k') (mem_of_find?_eq_some k) v' v e
    exact ne ((of_decide_eq_true (find?_some k :)).1.symm.trans (of_decide_eq_true (find?_some k' :)).1)
end Lodges

section
variable {q : Queries.V} {z : Copy.V} (h : X.Copied C q z)
include h
theorem _root_.Readable.House.V.Copied.wholes : C.copies.map (·.whole) = C.tenants.map (·.toTable) := by
  obtain ⟨d, -, -, pairs, long⟩ := h.each
  rw [← map_fst_zip long.le, map_map]; conv_rhs => rw [← map_snd_zip long.ge, map_map]
  exact map_congr_left fun p m => let ⟨_, _, k⟩ := (House.V.paired pairs).2 p m; k.tenant.1.symm
/-- The copy of a tenant with words of its own. -/
theorem _root_.Readable.House.V.Copied.copy' {ts stage k} (of : z.Of ts q.g stage) (g0 : 0 < q.g) (m : k ∈ C.copies) : k.pieces = k.whole ∧ (∃ y ∈ C.tenants, y.toTable = k.whole) ∧
    (k.source = none → X.ownWords ∧ ∃ x ∈ X.tenants, k.queried.map (·.table.toTable) = [x.toTable] ∧
      ∀ strict : Prop, (strict → x.toTable.hashed) → k.Prints q stage strict) := by
  obtain ⟨d, e, -, pairs, long⟩ := h.each
  obtain ⟨p, a, rfl⟩ := mem_map.1 (map_fst_zip long.le ▸ m :)
  obtain ⟨x, u, c⟩ := (House.V.paired pairs).2 p a
  refine ⟨c.whole.1, ⟨_, (of_mem_zip a).2, c.tenant.1⟩, fun none => ?_⟩
  have own : X.ownWords := by_contra fun n => by simp [c.source, n] at none
  have A := c.groups.resolve_right (by simp [own]); have is := c.queried; have picks := c.picks; rw [← A] at is
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, -⟩ := c.whole
  have pos := h.built.1.pos u
  have forms : p.1.forms = x.toTable.coded := by rw [Copy.V.forms, is]; rfl
  refine ⟨own, x, u, by rw [is]; rfl, fun _ hashed => ⟨⟨[⟨x.toTable, d.table.first + x.page * (Table.blocks.V X.toTable * block)⟩], nofun, is.trans ?_⟩, ?_, ⟨?_, a2.align⟩, a5, fun θ n k card a j1 b i f j2 g row r lane s => ?_,
    fun _ _ k => a1 ▸ k, a12, ?_⟩⟩
  · rw [queriedOf_eq, (Of.mem of (e ▸ mem_singleton_self d)).2.1]; rfl
  · rw [is, a7, ← a6]; simp; ring
  · rw [a7]; exact Nat.mul_pos h.built.2.outer ((lt_ceilDiv g0).2 pos.2.1)
  · exact ((a1 ▸ k) j1 b j2 g i f card a lane s).1 row r
  · rw [is] at picks ⊢; rw [forall_mem_singleton] at picks ⊢
    exact ⟨hashed, (h.built.1.each x u).1, picks, forms.symm, fun _ => ⟨a8.symm, a9.symm, a11.symm, by simp [Table.rows.V, *]⟩⟩
theorem _root_.Readable.House.V.Copied.copy {ts stage k} (of : z.Of ts q.g stage) (g0 : 0 < q.g) (m : k ∈ C.copies) : k.pieces = k.whole ∧ (∃ y ∈ C.tenants, y.toTable = k.whole) ∧
    (k.source = none → X.ownWords ∧ ∃ x ∈ X.tenants, k.queried.map (·.table.toTable) = [x.toTable] ∧
      (x.toTable.hashed → x.toTable.coded ≠ [] → k.Prints q stage)) :=
  (h.copy' of g0 m).imp_right (.imp_right fun a n => (a n).imp_right (.imp fun _ => .imp_right (.imp_right fun p u _ => p _ fun _ => u)))
end
end Readable.Direct
