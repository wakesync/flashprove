-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The listed matrices have their certificates. -/
import Certs.Top
import Direct.IndexListed
namespace Readable
open KL KL.Run KL.Klv KL.Listed
/-- Certificate j has line j. -/
theorem lines_fit : listedCerts.length = Certs.lines.length ∧ ∀ q ∈ listedCerts.zip Certs.lines, let A := matrices[q.1.kind - 2 ^ 22]!
    A.kind.shape = q.2.shape ∧ q.1.d ≤ q.2.d ∧ q.2.hashed ≤ q.1.hashed ∧ 1011 / 1000 * 2 / 2 ^ q.2.e + 1 / 2 ^ 166 ≤ q.1.err ∧
    A.dealings = [q.2.shape.a, q.2.shape.b, q.2.shape.c] := by decide +kernel
theorem line_of {c} (m : c ∈ listedCerts) : ∃ i, Certifies c i ∧ ∃ q ∈ rows.zip Certs.lines, let A := matrices[i]
    A.kind.shape = q.2.shape ∧ c.d ≤ q.2.d ∧ q.2.hashed ≤ c.hashed ∧ 1011 / 1000 * 2 / 2 ^ q.2.e + 1 / 2 ^ 166 ≤ c.err ∧
    A.dealings = [q.2.shape.a, q.2.shape.b, q.2.shape.c] := by
  obtain ⟨i, k⟩ := certs_ok c m
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
  have a := lines_fit.1; have b := Certs.rows_lines.1
  have := lines_fit.2 (_, Certs.lines[j]) (List.mem_iff_getElem.2 ⟨j, by rw [List.length_zip]; omega, List.getElem_zip⟩)
  rw [k.1.1, Nat.add_sub_cancel_left, getElem!_pos matrices i.1 i.2] at this
  exact ⟨i, k, (rows[j], _), List.mem_iff_getElem.2 ⟨j, by rw [List.length_zip]; omega, List.getElem_zip⟩, this⟩
theorem ListsAll.certified {kinds I} (h : ListsAll kinds I) {p} [Big p] (G : Ground p) (gen : G.gen = kinds.gen p) :
    Certified G listedCerts := Certs.certified_ok G gen fun _ m =>
  let ⟨i, k, q, u, a, b, d, e, _⟩ := line_of m
  .inr ⟨_, k.1.1 ▸ h.find i, ⟨rfl, k.2.1⟩, q.2, (List.of_mem_zip u).2, a ▸ rfl, le_rfl, ⟨b, d⟩, e⟩
theorem ListsAll.good {T : Papers} (h : ListsAll T.kinds T.index) (M hash) (good : Good hash) :
    (T.guarded M).Far ((FlashProve.Compiler.drawString T.index.pieces).evaluate hash) := by
  refine Certs.far_ok M ?_ good
  rw [Certs.listed, h.far, List.all_map, List.all_eq_true]
  intro c m
  obtain ⟨i, ⟨⟨k, n, s, b, count⟩, fits, -⟩, q, u, shape, d, v, -, deal⟩ := line_of m
  obtain ⟨e, e', -, -, ok, two, lt⟩ := Certs.rows_lines.2 q u
  simp only [Function.comp, farOf, Listed.covers, k, h.leaf i, h.find i, Option.any_some, decide_eq_true_eq, Index.counts, h.labels, ← count, ← n, ← s, ← b]
  refine ⟨trivial, by omega, ⟨rfl, rfl, fits⟩, q.1, (List.of_mem_zip u).1, ⟨?_, e' ▸ v⟩, ⟨e ▸ ok, by rw [e, shape], by rw [e, shape]⟩,
    Certs.rows_serve u d⟩
  have S : matrices[i].places = _ := congrArg Shape.S shape
  have A : matrices[i].range = _ := congrArg Shape.A shape
  simp only [Fin.getElem_fin] at S A deal
  simp only [matrixStrings, List.getElem?_map, List.getElem?_eq_getElem i.2, Option.map_some, Option.any_some, S, A, deal, ← e, decide_eq_true_eq]
  rfl
#print axioms ListsAll.certified
#print axioms ListsAll.good
end Readable
