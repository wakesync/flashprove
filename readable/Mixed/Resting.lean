-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The states of a batch with houses between stages. -/
import Floats.Resting
import Mixed.StageTwins
import Mixed.Later
import Mixed.From
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open Direct Stand List
variable [Setting] [Unclassed]
namespace Lodging.V
variable (l : Lodging.V)
def Lets (i : ℕ) : Prop := l.bits.isSome ∧ (l.tenancies.lookup i).isSome
/-- Only tables that close have a tenancy, and of the function's no plain hashed one. -/
structure Fits (lo : ℕ → Prop) (tables : List Table.V) : Prop where
  (keys : ∀ i, l.Lets i → ∃ t ∈ tables, t.id = i) (coded : ∀ t ∈ tables, lo t.id → l.Lets t.id → t.hashed → t.coded ≠ [])
def After (l' : Lodging.V) : Prop := l'.b = l.b ∧ l'.tenancies = l.tenancies ∧ (l'.bits = l.bits ∧ l'.sides = l.sides ∨ l'.bits = none)
theorem After.refl : l.After l := ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
variable {l} {l' l'' : Lodging.V}
theorem After.trans (h : l.After l') (k : l'.After l'') : l.After l'' := by
  obtain ⟨a, b, c⟩ := h; obtain ⟨d, e, f⟩ := k; refine ⟨d.trans a, e.trans b, ?_⟩; grind
theorem After.bits (h : l.After l') {q} (m : q ∈ l'.bits) : q ∈ l.bits := h.2.2.elim (·.1 ▸ m) fun e => by simp [e] at m
theorem After.spelled (h : l.After l') {σ θ} (k : l.Spelled σ θ) : l'.Spelled σ θ := fun q m =>
  h.1 ▸ k q (h.2.2.elim (·.1 ▸ m) fun e => by simp [e] at m)
theorem After.lets (h : l.After l') {i} (k : l'.Lets i) : l.Lets i := ⟨h.2.2.elim (·.1 ▸ k.1) fun e => by simp [Lets, e] at k, h.2.1 ▸ k.2⟩
end Lodging.V
namespace Direct.Ho
variable (l : Lodging.V)
/-- No page has a tenancy. -/
def Unlet (s : Floats.V) (n : ℕ) : Prop := ∀ i, l.Lets i → i < n ∧ ∀ x ∈ s.rooted, x.table.id ≠ i
structure Switched (lo : ℕ → Prop) (γ : Ghost) (w : All) (tables laid : List Table.V) (ref : Hashes → Tabs F) (γ' : Ghost) (w' : All) : Prop where
  past : w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω w'.2
  laid : ∀ t ∈ laid, (l.Lets t.id → ∀ u ∈ tables, u.id = t.id → u.coded ≠ []) → Table.asHashed.V t ∈ w'.2.b.hashed
  refs : ∀ i, lo i → γ'.ref i = ref γ'.Ω i ∧ ((∀ t ∈ tables, t.id ≠ i) → γ'.θ i = ref γ'.Ω i)
/-- The tables that keep a root of their own. -/
def rooting (tables laid : List Table.V) : List Table.V := laid.filter fun t => l.Lets t.id → ∀ u ∈ tables, u.id = t.id → u.coded ≠ []
structure Back (γ : Ghost) (r : F) (w : All) (tables : List Table.V) (ref θ : Tabs F) : Prop where
  clean : ∀ t ∈ tables ++ (w.1.copies.map (·.pieces) ++ l.all.map (·.toTable)), t.Clean θ ∧ ∀ i, Bit (θ t.id i)
  hashed : ∀ t ∈ tables, t.hashed → (l.Lets t.id → t.coded ≠ []) → θ t.id = ref t.id
  holds : (∀ y ∈ l.returned w.1, y.IsBy w.last θ γ.ref) → γ.Holds w r
def Fine (x : Due.V) (lo : ℕ → Prop) (d : Descent.V) (w : All) : Prop :=
  Due.V.Fine { x with copies := [] } lo d w ∧ x.copies ⊆ (l.returned w.1).map (·.whole.id) ∧ l.Fits lo x.closing
variable {l} {S : Stages.V} {k : Copy.V}
/-- A returned copy is a rider or a tenant's. -/
theorem returned_cases (m : k ∈ l.returned S) : k.source.isSome ∧ (k ∈ S.copies ∨ ∃ C ∈ l.houses, k ∈ C.copies) := by
  obtain ⟨m, a⟩ := mem_filter.1 m; obtain ⟨y, u, m⟩ := mem_flatMap.1 m
  refine ⟨a, ?_⟩; cases e : l.houses.find? _ <;> rw [e] at m
  exacts [.inl (mem_singleton.1 m ▸ u), .inr ⟨_, mem_of_find?_eq_some e, m⟩]
theorem copied_from {X C q z stage} (h : House.V.Copied X C q z) (O : z.Of q.toFolded.tables q.g stage) (m : k ∈ C.copies) (some : k.source.isSome) :
    k.From q stage ∧ k.pieces ∈ C.tenants.map (·.toTable) ∧ X.ownWords = false ∧ ∀ t ∈ k.source, t ∈ X.tenants.map (·.toTable) := by
  obtain ⟨d, one, is, each, len⟩ := h.each; obtain ⟨i, lt, rfl⟩ := getElem_of_mem m
  have lt' : i < (C.copies.zip C.tenants).length := by simp [← len, lt]
  have c := each.get (each.length_eq ▸ lt') lt'; have o := Of.mem O (one ▸ mem_singleton_self d)
  simp only [get_eq_getElem, getElem_zip] at c
  have own : X.ownWords = false := by rw [c.source] at some; split at some <;> simp_all
  refine ⟨.inr ⟨X, _, d, _, _, h.built.1, h.plain.2, ⟨h.plain.1, own⟩, getElem_mem _, o.1, is, o.2.1, c⟩,
    c.whole.1 ▸ c.tenant.1 ▸ mem_map_of_mem (getElem_mem _), own, fun t u => ?_⟩
  rw [c.source, own] at u; cases u; exact mem_map_of_mem (getElem_mem _)
theorem copied_hashed {X C q z y} (h : House.V.Copied X C q z) (m : y ∈ C.tenants) : y.toTable.hashed := by
  obtain ⟨d, -, -, each, len⟩ := h.each; obtain ⟨i, lt, rfl⟩ := getElem_of_mem m
  have lt' : i < (C.copies.zip C.tenants).length := by simp [len, lt]
  have c := each.get (each.length_eq ▸ lt') lt'; simp only [get_eq_getElem, getElem_zip] at c
  exact c.tenant.1 ▸ c.whole.2.2.1
variable {σ : Sides} {γ : Ghost} {w : All}
theorem returned_from (B : Between γ w) (h : LodgedIn σ l γ w) (m : k ∈ l.returned w.1) : 0 < w.2.d.queries.size ∧ k.From w.last (w.2.d.queries.size - 1) ∧
    k.pieces ∈ w.1.copies.map (·.pieces) ++ l.all.map (·.toTable) ∧ γ.base ∌ k.whole.id ∧ k.whole.id < w.2.s.count ∧ ∀ t ∈ k.source, t.hashed = false := by
  obtain ⟨some, m | ⟨C, u, m⟩⟩ := returned_cases m
  · obtain ⟨a, b, -, c, d, e, -⟩ := B.copies k m
    exact ⟨a, .inl (e ▸ b), mem_append_left _ (mem_map_of_mem m), c, d, fun t u => (b.own t u).2.1⟩
  obtain ⟨X, z, v, K, -, refs⟩ := h.houses C u; obtain ⟨a, b, -, -, -, e, -⟩ := B.copies z v
  obtain ⟨f, p, o, q⟩ := copied_from K (e ▸ b) m some; obtain ⟨y, p, is⟩ := mem_map.1 p
  have y' : y ∈ l.all := mem_flatMap.2 ⟨C, u, p⟩; have id : y.id = k.whole.id := (congrArg (·.id) is).trans f.same.1
  refine ⟨a, f, mem_append_right _ (is ▸ mem_map_of_mem y'), id ▸ (h.apart.2 y y').1, id ▸ (h.apart.2 y y').2.1, fun t u => ?_⟩
  obtain ⟨x, v, rfl⟩ := mem_map.1 (q t u); simpa [o] using (refs x v).2.2
theorem lodged_more (h : LodgedIn σ l γ w) {n links} (le : w.2.s.count ≤ n) : LodgedIn σ l (γ.grow (Set.Ico w.2.s.count n)) (w.more links n) :=
  have k := h.grow (N := Set.Ico w.2.s.count n) fun _ => And.left
  ⟨k.keys.keeps fun _ m => ⟨⟨m.1.trans_le (by dsimp only; omega), m.2⟩, rfl⟩, k.houses, k.once, k.apart.imp_right fun a y m => (a y m).imp_right (.imp_left (·.trans_le le))⟩
end Direct.Ho
end Readable
