-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- All listed matrices as arrays of the fixed string, with their distances and errors. -/
import Direct.StageMatrix
import Protocol.Listed
import KL.Listed
import KL.IndexNamed
noncomputable section
open scoped NNRat
namespace Readable
open KL KL.Run KL.Klv
/-- For each matrix a distance on all syndromes, and one on the committed ones. -/
def listedCerts : List Cert := (matrices.zip Listed.bits).zipIdx.flatMap fun ((A, gains), i) =>
  [(16, 3, gains / 100), (A.committed, 2, gains % 100)].map fun (v, d, gain) => ⟨2 ^ 22 + i, matrixStrings[i]!.2, 2 * A.places,
    A.syndromes, d * Matrix.errorsOf A.g, A.bound, 2023 / 1000 / 2 ^ (128 + gain), v⟩
def farOf (c : Cert) : Fact := .part (2 ^ 22 + c.kind) c.n c.m c.hashed c.d
/-- The papers list them all, ahead of what the text draws. -/
structure ListsAll (kinds : Kinds) (I : KL.Index) : Prop where
  (kinds : listedKinds <+: kinds) (made : listedMade <+: I.made) (labels : I.labels = matrixStrings)
  far : I.far = listedCerts.map farOf
variable {kinds : Kinds} {I : KL.Index} (h : ListsAll kinds I)
theorem lookup_prefix {β : Type} {l m : List (ℕ × β)} (h : l <+: m) {i x} (e : l.lookup i = some x) : m.lookup i = some x := by
  obtain ⟨_, rfl⟩ := h; rw [List.lookup_append, e]; rfl
theorem lookup_numbered {α β : Type} (a : ℕ) (f : ℕ → α → β) : ∀ (l : List α) (i) (lt : i < l.length),
    (l.mapIdx fun i x => (a + i, f i x)).lookup (a + i) = some (f i l[i])
  | x :: l, 0, _ => by simp
  | x :: l, i + 1, lt => by
    rw [List.mapIdx_cons, List.lookup_cons, show (a + (i + 1) == a + 0) = false by simp]
    simpa [add_assoc, add_comm 1] using lookup_numbered (a + 1) (fun i => f (i + 1)) l i (by simpa using lt)
/-- A certificate of matrix number i. -/
def Certifies (c : Cert) (i : Fin matrices.length) : Prop := let A := matrices[i]
  (c.kind = 2 ^ 22 + i ∧ c.n = 2 * A.places ∧ c.m = A.syndromes ∧ c.bound = A.bound ∧ c.count = (matrixStrings.map (·.2)).getD i 0) ∧
  A.kind.fits c.count c.n c.m c.bound ∧ c.hashed ∈ [16, A.committed] ∧ c.err ≤ 1012 / 1000 / 2 ^ 129
instance (c i) : Decidable (Certifies c i) := by unfold Certifies; infer_instance
theorem certs_ok : ∀ c ∈ listedCerts, ∃ i, Certifies c i := by decide +kernel
/-- The text's own kinds keep their meaning. -/
theorem gen_listing {p kind} (low : kind % 2 ^ 24 < 2 ^ 22) : (listedKinds ++ kinds).gen p kind = kinds.gen p kind := by
  have range : ∀ q ∈ listedKinds, 2 ^ 22 ≤ q.1 ∧ q.1 < 2 ^ 24 := by decide +kernel
  have other k (u : k % 2 ^ 24 < 2 ^ 22) : (listedKinds ++ kinds).lookup k = kinds.lookup k := by
    rw [List.lookup_append, List.lookup_eq_none_iff.2 fun q m => bne_iff_ne.2 (by have := range q m; omega)]; rfl
  exact KL.Bridge.gen_congr (other _ low) (other _ (by omega))
include h
theorem ListsAll.find (i : Fin matrices.length) : kinds.find (2 ^ 22 + i) = some matrices[i].kind := by
  rw [Kinds.find, lookup_prefix h.kinds (lookup_numbered _ _ _ _ i.2)]
  exact Option.filter_eq_some_iff.2 ⟨rfl, by simpa [MatKind.shelves, Matrix.kind] using (Matrix.listed_fit _ (List.getElem_mem _)).1⟩
theorem ListsAll.leaf (i : Fin matrices.length) : let A := matrices[i]
    I.made.lookup (2 ^ 22 + (2 ^ 22 + i.1)) = some (i.1, .matrix (2 ^ 22 + i) [2 * A.places - 1, A.syndromes - 1] A.bound) :=
  lookup_prefix h.made (by rw [← add_assoc]; exact lookup_numbered _ _ _ _ i.2)
/-- **The facts on distances speak of all listed matrices.** -/
theorem ListsAll.distances {p} [Big p] {G G' : Ground p} (gen : G.gen = kinds.gen p) {raw data σ}
    (drawn : ∀ q ∈ I.made, σ q.1 = make G raw I.made data q.1) (far : ∀ f ∈ I.far, f.Says G' σ 0) :
    ∀ A ∈ matrices, A.Far raw (ZMod p) := fun A m => by
  have both : ∀ i : Fin matrices.length, let A := matrices[i]; matrices.idxOf A = i ∧ A.bound < 2 ^ 126 ∧ ∀ q ∈ [(A.committed, 2), (16, 3)],
      ∃ c ∈ listedCerts, [c.kind, c.n, c.m, c.hashed, c.d] = [2 ^ 22 + i.1, 2 * A.places, A.syndromes, q.1, q.2 * Matrix.errorsOf A.g] := by
    decide +kernel
  obtain ⟨-, sums, bound, -⟩ := Matrix.listed_sizes A m
  have pos : 0 < A.places := (Matrix.listed_fit A m).1.1
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 m
  obtain ⟨number, small, both⟩ := both i
  have find := h.find i; have leaf := h.leaf i
  simp only [← List.get_eq_getElem, Fin.getElem_fin] at number small both leaf find
  generalize matrices.get i = A at *
  suffices H : ∀ q ∈ [(A.committed, 2), (16, 3)], partF (F := ZMod p) (A.stack raw) (2 * A.places) A.syndromes q.1 (q.2 * Matrix.errorsOf A.g) from
    ⟨H _ (.head _), H _ (.tail _ (.head _))⟩
  intro q m z B few zero
  obtain ⟨c, m, e⟩ := both q m
  have := far _ (h.far ▸ List.mem_map_of_mem m)
  simp only [List.cons.injEq] at e
  simp only [farOf, Fact.Says, e] at this
  refine this z B few fun t lt low => .trans (Finset.sum_congr rfl fun x hx => congrArg _ ?_) (zero t lt low)
  have := (whole_val (o := (i, 2 ^ 22 + i, 0)) gen raw data find (id := 2 ^ 22 + (2 ^ 22 + i)) (made := I.made)
    (decide_eq_true ⟨by rw [← sums, ← bound]; exact leaf, rfl, rfl, rfl, bound ▸ small⟩) (s := x / A.places)
    (Nat.div_lt_of_lt_mul (mul_comm 2 _ ▸ Finset.mem_range.1 hx)) (Nat.mod_lt x pos) (sums ▸ lt)).1
  erw [Nat.div_add_mod] at this
  rw [drawn _ (mem_of_lookup leaf), this, Matrix.stack, Matrix.entry, Matrix.side, number]; rfl
theorem ListsAll.risk {cfg : Config} (certs : cfg.certs = listedCerts) : ∀ c ∈ listedCerts, I.risk cfg (farOf c) = some c.err := fun c m => by
  have found : ∀ c ∈ listedCerts, (listedCerts.find? fun c' => (c.kind = c'.kind ∧ c.bound = c'.bound) ∧ c'.count = c.count ∧ c'.n = c.n ∧
      c'.m = c.m ∧ c'.d = c.d ∧ c'.hashed = c.hashed).map (·.err) = some c.err := by decide +kernel
  obtain ⟨i, ⟨a, b, d, e, f⟩, -⟩ := certs_ok c m
  have := h.leaf i
  simp only [← a, ← b, ← d, ← e] at this
  simp only [Index.risk, farOf, watchErr, this, certs, Index.counts, h.labels, ← f, if_true, Option.bind_some, Made.matrix.injEq, true_and]
  exact found c m
theorem ListsAll.total {cfg : Config} (certs : cfg.certs = listedCerts) : (I.far.map fun f => (I.risk cfg f).getD 0).sum ≤ strung := by
  rw [h.far, List.map_map, Function.comp_def, List.map_congr_left fun c m => show _ = c.err from congrArg (·.getD 0) (h.risk certs c m)]
  decide +kernel
omit h in
theorem ListsAll.closed {T : Papers} (h : ListsAll T.kinds T.index) (certs : T.pair.config.certs = listedCerts)
    (list : ladder = matrices.map fun A => A.places :: A.range :: A.dealings.flatMap (fun q => [q.1, q.2]) ++ [A.committed]) :
    closed T := by
  rw [Klv.closed, h.far, List.all_map, List.all_eq_true]
  intro c m
  obtain ⟨i, ⟨a, -⟩, -, v, err⟩ := certs_ok c m
  simp only [Function.comp, h.risk certs c m]
  simp only [farOf, Fact.ids, List.headD_cons, a, h.leaf i, h.find i, Option.any_some, err, h.labels, list, decide_true, Bool.true_and, decide_eq_true_eq]
  refine ⟨rfl, rfl, by simp [matrixStrings, Matrix.kind], _, List.mem_map_of_mem (List.getElem_mem i.2), le_rfl, List.dropLast_concat, ?_⟩
  rwa [List.getLastD_concat]
end Readable
