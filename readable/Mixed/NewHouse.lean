-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What newHouse and newHouses make. -/
import Mixed.Geometry
import Mixed.Twins.Housed
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL List
variable [Setting] [Unclassed] {s : State} {xs : List Tenant.V}
def paged (xs : List Tenant.V) : List Tenant.V := xs.mapIdx fun i x => { x with page := pagesFor.V (xs.take i) x.toTenancy.side }
theorem map_paged {α} (f : Table.V → Tenancy → α) : (paged xs).map (fun x => f x.toTable x.toTenancy) = xs.map fun x => f x.toTable x.toTenancy :=
  ext_getElem (by simp [paged]) (by simp [paged])
theorem mem_paged {x} (m : x ∈ paged xs) : ∃ y ∈ xs, x.toTable = y.toTable ∧ x.toTenancy = y.toTenancy := by
  obtain ⟨i, lt, rfl⟩ := mem_mapIdx.1 m; exact ⟨_, getElem_mem lt, rfl, rfl⟩
theorem paged_mem {y} (m : y ∈ xs) : ∃ x ∈ paged xs, x.toTable = y.toTable ∧ x.toTenancy = y.toTenancy := by
  obtain ⟨i, lt, rfl⟩ := getElem_of_mem m; exact ⟨_, mem_mapIdx.2 ⟨i, lt, rfl⟩, rfl, rfl⟩
theorem pagesFor_eq (side) : pagesFor.V xs side = (((xs.map fun x => (x.toTable, x.toTenancy)).filter (·.2.side = side)).map (Table.chunks.V ·.1)).sum := by
  simp [pagesFor.V, filter_map, Function.comp_def]
theorem _root_.Readable.House.V.Built.plain {X : House.V} (h : X.Built) : X.toTable.Plain := by
  rw [h.shape]; exact ⟨rfl, (absurd rfl ·), four_pos, Nat.zero_le _, fun _ => rfl⟩
variable [Judge]
theorem wp_newHouse {hashed ownWords outer} (some : xs ≠ []) (apart : (xs.map (·.id)).Nodup) (plain : ∀ x ∈ xs, x.toTable.Plain) :
    wp (newHouse.V xs hashed ownWords outer) s fun X s' => X.Built ∧ X = ⟨houseShape.V xs hashed X.id, paged xs, outer, ownWords, []⟩ ∧
      s.count ≤ X.id ∧ s' = { s with count := X.id + 1 } := by
  refine wp_bind (wp_require fun h => wp_bind (wp_fresh fun n le => wp_pure ⟨?_, rfl, le, rfl⟩))
  replace h x m := of_decide_eq_true (all_eq_true.1 h x m)
  have pairs := map_paged (xs := xs) Prod.mk
  change House.V.Built ⟨_, paged xs, _, _, _⟩
  refine ⟨?_, by simpa [paged], ?_, ((map_paged fun t _ => t.id).symm ▸ apart :), fun x m => ?_, fun i x m => ?_,
    fun x m => let ⟨y, u, e, _⟩ := mem_paged m; e ▸ (h y u).2.2.2.2.2.2⟩
  · simp only [houseShape.V, pagesFor_eq, pairs, map_paged (fun t _ => t.A), map_paged fun t _ => Table.rows.V t]
  · obtain ⟨x, m⟩ := exists_mem_of_ne_nil _ some; exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (h x m).2.2.2.2.2.1)
  · obtain ⟨y, u, e, e'⟩ := mem_paged m; obtain ⟨a, b, d, f, g, k, -⟩ := h y u
    rw [Tenant.V.rows, e, e']
    refine ⟨plain y u, a, d, Nat.pos_of_mul_pos_left (mul_assoc outer .. ▸ k), f, by simpa using g, fun z v => ?_⟩
    obtain ⟨y', u', -, e''⟩ := mem_paged v; rw [e'', b, (h y' u').2.1]
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 m
    have := congrArg (List.take i) pairs; simp only [← map_take] at this
    simp only [paged, getElem_mapIdx]
    exact (pagesFor_eq _).trans (this ▸ (pagesFor_eq _).symm)
/-- New houses, of tenants among xs, each of one sort. -/
structure Founded (xs : List Tenant.V) (low high : ℕ) (new : List House.V) : Prop where
  each : ∀ X ∈ new, X.Built ∧ X.outer = 1 ∧ X.copies = [] ∧ low ≤ X.id ∧ X.id < high ∧ ∀ x ∈ X.tenants,
    (∃ y ∈ xs, x.toTable = y.toTable ∧ x.toTenancy = y.toTenancy) ∧ X.toTable.hashed = (x.toTable.hashed && x.toTable.coded.isEmpty) ∧
    X.ownWords = !x.toTable.coded.isEmpty
  (once : (new.map (·.id)).Nodup) (apart : ((new.flatMap (·.tenants)).map (·.id)).Nodup)
theorem wp_newHouses (apart : (xs.map (·.id)).Nodup) (plain : ∀ x ∈ xs, x.toTable.Plain) :
    wp (newHouses.V xs) s fun new s' => ∃ n, s.count ≤ n ∧ s' = { s with count := n } ∧ Founded xs s.count n new := by
  unfold newHouses.V; extract_lets sort
  have dups : ((xs.map sort).eraseDups).Nodup := nodup_dedup _
  refine wp_mono (wp_filterMapM (fun done new s' => ∃ n, s.count ≤ n ∧ s' = { s with count := n } ∧ Founded xs s.count n new ∧
    ∀ X ∈ new, ∀ x ∈ X.tenants, sort x ∈ done) ⟨_, le_rfl, rfl, ⟨nofun, .nil, .nil⟩, nofun⟩ ?_) fun _ _ ⟨n, a, b, d, _⟩ => ⟨n, a, b, d⟩
  rintro done k rest new _ e ⟨n, le, rfl, F, sorts⟩
  extract_lets best
  cases b : best.filter _ with
  | none => exact wp_pure ⟨n, le, rfl, by simpa using F, fun X m x u => mem_append_left _ (sorts X (by simpa using m) x u)⟩
  | some l =>
    obtain ⟨b, long⟩ := Option.filter_eq_some_iff.1 b
    have sub := mem_sublists.1 (argmax_mem b); have mem x (m : x ∈ l) := mem_filter.1 (sub.subset m)
    have once := ((sub.trans filter_sublist).map (·.id)).nodup apart
    refine wp_bind (wp_mono (wp_newHouse (by rintro rfl; simp at long) once fun x m => plain x (mem x m).1) ?_)
    rintro X _ ⟨built, is, new', rfl⟩
    have ts : X.tenants = paged l := congrArg (·.tenants) is
    have its x (m : x ∈ X.tenants) : ∃ y ∈ xs, (x.toTable = y.toTable ∧ x.toTenancy = y.toTenancy) ∧ sort x = k := by
      obtain ⟨y, u, p, q⟩ := mem_paged (ts ▸ m); exact ⟨y, (mem y u).1, ⟨p, q⟩, by simpa [sort, p, q] using (mem y u).2⟩
    have fresh : k ∉ done := fun m => (nodup_append.1 (e ▸ dups)).2.2 _ m _ mem_cons_self rfl
    refine wp_pure ⟨_, by dsimp only at new'; omega, rfl, ⟨forall_mem_append.2 ⟨fun Y m => ?_, forall_mem_singleton.2 ⟨built, by rw [is], by rw [is],
      le.trans new', Nat.lt_succ_self _, fun x m => ?_⟩⟩, ?_, ?_⟩, forall_mem_append.2 ⟨fun X m x u => mem_append_left _ (sorts X m x u),
      forall_mem_singleton.2 fun x m => let ⟨_, _, _, p⟩ := its x m; by simp [p]⟩⟩
    · obtain ⟨a, b, d, f, g, i⟩ := F.each Y m; exact ⟨a, b, d, f, by dsimp only at new'; omega, i⟩
    · obtain ⟨y, u, p, rfl⟩ := its x m; exact ⟨⟨y, u, p⟩, by rw [is]; rfl, by rw [is]⟩
    · simp only [Option.toList, map_append, nodup_append, F.once, map_singleton, nodup_singleton, mem_singleton, forall_eq, true_and, forall_mem_map]
      exact fun Y m => ((F.each Y m).2.2.2.2.1.trans_le new').ne
    · simp only [Option.toList, flatMap_append, flatMap_singleton, map_append, nodup_append, F.apart, built.apart, true_and, forall_mem_map, forall_mem_flatMap]
      refine fun Y m y u x v same => fresh ?_
      obtain ⟨⟨y', a, p⟩, -⟩ := (F.each Y m).2.2.2.2.2 y u; obtain ⟨x', a', q, rfl⟩ := its x v
      obtain rfl := inj_on_of_nodup_map apart a a' (by simpa only [Tenant.V.id, p.1, q.1] using same)
      simpa only [sort, p, q] using sorts Y m y u
end Readable.Direct
