-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a stage requires of sizes. -/
import Direct.StageRingEnd
import Direct.Twins.Stage
noncomputable section
namespace Readable.Direct
theorem spans_apart {α} (id span : α → ℕ) {d} (whole : ∀ t, d ∣ span t) : ∀ (l : List α) a, d ∣ a → (l.map id).Nodup →
    let f t := (((l.map id).zip (starts (l.map span) a)).lookup (id t)).get!
    (∀ t ∈ l, d ∣ f t ∧ a ≤ f t ∧ f t + span t ≤ (l.map span).sum + a) ∧ l.Pairwise fun s t => f s + span s ≤ f t
  | [], _, _, _ => ⟨nofun, .nil⟩
  | x :: l, a, k, h => by
    obtain ⟨new, h⟩ := List.nodup_cons.1 h
    obtain ⟨u, v⟩ := spans_apart id span whole l (a + span x) (dvd_add k (whole x)) h
    have e : starts ((x :: l).map span) a = a :: starts (l.map span) (a + span x) := by simp [starts, List.dropLast_cons_of_ne_nil]
    have ne t (m : t ∈ l) : (id t == id x) = false := beq_false_of_ne fun e => new (e ▸ List.mem_map_of_mem m)
    simp only [e, List.map_cons (f := id), List.zip_cons_cons, List.lookup_cons, List.forall_mem_cons, List.pairwise_cons, beq_self_eq_true, Option.get!_some]
    simp +contextual only [ne, List.map_cons, List.sum_cons]
    dsimp only at u
    exact ⟨⟨⟨k, by omega⟩, fun t m => (u t m).imp_right (by omega)⟩, fun t m => (u t m).2.1,
      v.imp_of_mem fun m n => by simp only [ne _ m, ne _ n]; exact _root_.id⟩
variable [Setting] {tables : List Placed.V} {A : Matrix} {Y : Table.V} {c sides rows : ℕ}
theorem numbered_tables (ts) : (numbered.V ts).map (·.toTable) = ts := by simp [numbered.V, Function.comp_def]
theorem wellLaid_ok (h : wellLaid.V tables A Y c sides rows) (hs : sides = 1 ∨ sides = 2) :
    let numbers := roundUp (tables.map fun t => Table.chunks.V t.toTable * Table.blocks.V t.toTable * block).sum (c * 2 * block)
    let L : Layout := ⟨sides, log2 (c / sides), numbers, rows, tables.map (·.slab)⟩
    (∀ ts, tables = numbered.V ts → L.Ok ∧ L.cards = c ∧ L.half = c / sides) ∧
      Y.J2 * Table.rows.V Y = rows * A.width ∧ A.syndromes / 16 * A.committed / sides ≤ Y.A := by
  obtain ⟨a, b, d, -, e, f, g, i⟩ := of_decide_eq_true h
  refine ⟨?_, e, f⟩; rintro ts rfl
  simp only [List.all_eq_true, decide_eq_true_eq] at g
  have p := ts.sortBy_perm (Table.rows.V · ≥ Table.rows.V ·)
  replace i : (ts.map (·.id)).Nodup := by simpa [numbered.V, Function.comp_def] using i
  obtain ⟨u, v⟩ := spans_apart (·.id) (fun t => Table.chunks.V t * Table.blocks.V t * block) (fun _ => Nat.dvd_mul_left ..) _ 0 (dvd_zero _) ((p.map _).nodup_iff.2 i)
  rw [(p.map _).sum_eq] at u
  have := Layout.ok_of (ts := (numbered.V ts).map (·.slab)) hs a b d (by rw [List.forall_mem_map]; exact g)
    (by simp only [numbered.V, List.map_map, List.forall_mem_map]; exact fun t m => (u t (p.symm.subset m)).imp_right (·.2))
    (by simp only [numbered.V, List.pairwise_map]; exact (List.pairwise_map.1 i).and (p.pairwise (v.imp .inl) .symm))
  rwa [List.map_map] at this
end Readable.Direct
