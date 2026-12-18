-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Further tables behind the numbers of a stage's matrix. -/
import Direct.StageFold
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
abbrev Planed := (card j1 a j2 row lane : ℕ) → F
/-- The sum over cards, places and lanes. -/
def Slab.total (s : Slab) (n : ℕ) (g : (card j1 a j2 lane : ℕ) → F) : F :=
  ∑ card ∈ range n, ∑ j1 ∈ range s.J1, ∑ a ∈ range s.A, ∑ j2 ∈ range s.J2, ∑ lane ∈ range 32, g card j1 a j2 lane
theorem Slab.total_const (s : Slab) (n) (v : F) : s.total n (fun _ _ _ _ _ => v) = (32 * n * (s.J1 * s.A * s.J2) : ℕ) * v := by
  simp [total]; ring
namespace Layout
variable {L : Layout} {M : ℕ} {D X X' : Wide F} {s : Slab} {v : Planed} {dims : ℕ → Slab} {V : ℕ → Planed}
/-- X has the entries v at the places of s. -/
def Has' (L : Layout) (X : Wide F) (s : Slab) (v : Planed) : Prop := ∀ card row lane side, ∀ j1 < s.J1, ∀ j2 < s.J2, ∀ a < s.A,
  X card row lane side (s.number j1 j2 a) = v (L.half * side + card) j1 a j2 row lane
variable (L M D dims V) in
/-- Table k lies from (k + 1) M on. -/
def beside : Wide F := fun card row lane side n => if n < M then D card row lane side n else
  let k := n / M - 1; let b := (dims k).blocks * 512; let j := n % M / b
  V k (L.half * side + card) (j / (dims k).J2) (n % M % b) (j % (dims k).J2) row lane
theorem beside_low {card row lane side n} (h : n < M) : L.beside M D dims V card row lane side n = D card row lane side n := if_pos h
theorem beside_has {k} (first : (dims k).first = (k + 1) * M) (span : (dims k).span ≤ M) : L.Has' (L.beside M D dims V) (dims k) (V k) := by
  intro card row lane side j1 h1 j2 h2 a ha
  have lt := ha.trans_le Slab.le_blocks
  have e : (dims k).number j1 j2 a = M * (k + 1) + ((dims k).blocks * 512 * ((dims k).J2 * j1 + j2) + a) := by rw [Slab.number, first]; ring
  have := (Slab.number_lt h1 h2 lt).2
  have u := two_digits (a := k + 1) (show (dims k).blocks * 512 * ((dims k).J2 * j1 + j2) + a < M by rw [e, first, mul_comm M] at this; omega)
  rw [e, beside, if_neg (by rw [mul_add]; omega)]
  simp only [u.1, u.2, Nat.add_sub_cancel, two_digits lt, two_digits h2]
theorem Has'.sum (h : L.Has' X s v) (g : (card j1 a j2 lane : ℕ) → (ℕ → F) → F) : (∑ card ∈ range L.half, ∑ lane ∈ range 32,
    L.places s fun side j1 j2 a => g (L.half * side + card) j1 a j2 lane (X card · lane side (s.number j1 j2 a))) =
    s.total L.cards fun card j1 a j2 lane => g card j1 a j2 lane (v card j1 a j2 · lane) := by
  simp only [Slab.total, sum_cards, places, sum_comm (s := range 32) (t := range L.sides)]
  rw [sum_comm]
  refine sum_congr rfl fun side _ => sum_congr rfl fun card _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun j1 h1 => ?_
  rw [sum_comm, sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a ha => sum_congr rfl fun j2 h2 => sum_congr rfl fun lane _ => congrArg _ (funext fun row => ?_)
  exact h _ _ _ _ _ (mem_range.1 h1) _ (mem_range.1 h2) _ (mem_range.1 ha)
theorem Has'.gram (h : L.Has' X s v) (i j) : L.gram X s i j = s.total L.cards fun card j1 a j2 lane => v card j1 a j2 i lane * v card j1 a j2 j lane :=
  h.sum fun _ _ _ _ _ x => x i * x j
theorem Has'.totals (h : L.Has' X s v) (i) : L.totals X s i = s.total L.cards (v · · · · i ·) := h.sum fun _ _ _ _ _ x => x i
theorem Has'.values (h : L.Has' X s v) (w) (card) {j1 j2} (h1 : j1 < s.J1) (h2 : j2 < s.J2) (row) :
    L.values X s w card j1 j2 row = ∑ a ∈ range s.A, ∑ lane ∈ range 32, w a lane * v card j1 a j2 row lane :=
  sum_congr rfl fun a m => sum_congr rfl fun _ _ => by rw [part, h _ _ _ _ _ h1 _ h2 _ (mem_range.1 m), Nat.div_add_mod]
theorem Q_append (A B a b) : L.Q (A ++ B) X a b = L.Q A X a b + L.Q B X a b := by simp [Q_eq]
theorem l_append (A B a) : L.l (A ++ B) X a = L.l A X a + L.l B X a := by simp [l_eq]
theorem folded_append (A B) (a b : F) (p q f) : L.folded (A ++ B) a b p q f = L.folded A a b p q f + L.folded B a b p q f := by
  simp [folded, squares, linear, mul_add, sum_add_distrib]; ring
theorem folded_sum (A) (a b : F) (p q f) : L.folded A a b p q f = (A.map fun y => L.folded [y] a b p q f).sum := by
  induction A with
  | nil => simp [folded, squares, linear]
  | cons y A ih => exact (folded_append [y] A ..).trans (by rw [ih]; rfl)
theorem Q_sum (A a b) : L.Q A X a b = (A.map fun y => L.Q [y] X a b).sum := by simp [Q_eq]
theorem l_sum (A a) : L.l A X a = (A.map fun y => L.l [y] X a).sum := by simp [l_eq]
/-- The stage's own tables read the stage's numbers only. -/
theorem forms_congr (ok : L.Ok) {A : List (Left F)} (each : ∀ y ∈ A, y.t ∈ L.tables)
    (e : ∀ card row lane side, ∀ n < L.numbers, X' card row lane side n = X card row lane side n) (a b) :
    L.Q A X' a b = L.Q A X a b ∧ L.l A X' a = L.l A X a := by
  have k y (m : y ∈ A) : L.Has' X' y.t (L.part X' y.t) → L.Has' X y.t (L.part X' y.t) := fun h card row lane side j1 h1 j2 h2 a ha =>
    (e _ _ _ _ _ (ok.has_lt ⟨each y m, h1, h2, ha⟩)).symm.trans (h _ _ _ _ _ h1 _ h2 _ ha)
  have p (g : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → F) → F) y (m : y ∈ A) card lane : (L.places y.t fun side j1 j2 a => g side j1 j2 a 0 (X' card · lane side (y.t.number j1 j2 a))) =
      L.places y.t fun side j1 j2 a => g side j1 j2 a 0 (X card · lane side (y.t.number j1 j2 a)) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ u => sum_congr rfl fun _ w => sum_congr rfl fun _ z => congrArg _
      (funext fun _ => e _ _ _ _ _ (ok.has_lt ⟨each y m, mem_range.1 u, mem_range.1 w, mem_range.1 z⟩))
  simp only [Q, l, squares, linear, adds, onRows, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply]
  refine ⟨sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg _ (List.map_congr_left fun y m => congrArg _
    (p (fun _ _ _ _ _ x => (∑ i ∈ range L.rows, a i • x i) * ∑ i ∈ range L.rows, b i • x i) y m _ _)),
    sum_congr rfl fun card _ => sum_congr rfl fun lane _ => congrArg _ (List.map_congr_left fun y m => congrArg₂ _ (congrArg _
      (p (fun _ _ _ _ _ x => ∑ i ∈ range L.rows, a i • x i) y m _ _))
      (p (fun side j1 j2 z _ x => y.onChunk (L.half * side + card) j1 j2 * y.w z lane * ∑ i ∈ range L.rows, a i • x i) y m _ _))⟩
/-- A table whose columns are all z. -/
theorem Has'.idle {y : Left F} {z : ℕ → F} (h : L.Has' X y.t fun _ _ _ _ row _ => z row) (a : ℕ → F) : let f := ∑ i ∈ range L.rows, a i * z i
    let n : F := (32 * L.cards * (y.t.J1 * y.t.A * y.t.J2) : ℕ)
    L.Q [y] X a a = y.onSquares * (n * f * f) ∧ L.l [y] X a = y.onTotals * (n * f) +
      f * y.t.total L.cards fun card j1 i j2 lane => y.onChunk card j1 j2 * y.w i lane := by
  simp only [Q_eq, l_eq, List.map_singleton, List.sum_singleton, h.gram, h.totals, Slab.total_const]
  refine ⟨congrArg _ (by simp only [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring),
    congrArg₂ _ (congrArg _ (by simp only [mul_sum]; exact sum_congr rfl fun _ _ => by ring)) ?_⟩
  simp only [Slab.total, mul_sum]
  refine sum_congr rfl fun card _ => sum_congr rfl fun j1 h1 => ?_
  rw [sum_comm (s := range y.t.A)]
  refine sum_congr rfl fun j2 h2 => ?_
  simp only [h.values _ _ (mem_range.1 h1) (mem_range.1 h2), sum_mul, mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Layout
/-- Lists end to end, each with the number of its first entry. -/
theorem sum_nested {α β} (f : α → List β) (g : β × ℕ → F) : ∀ (l : List α) (n), (((l.flatMap f).zipIdx n).map g).sum =
    ((l.zip (starts (l.map fun a => (f a).length) n)).map fun q => (((f q.1).zipIdx q.2).map g).sum).sum
  | [], _ => rfl
  | a :: l, n => by simp [List.zipIdx_append, sum_nested f g l]
theorem sum_zipIdx {β} (l : List β) (d : β) (g : β × ℕ → F) : ∑ k ∈ range l.length, g (l.getD k d, k) = (l.zipIdx.map g).sum := by
  rw [sum_range, ← List.sum_ofFn]; exact congrArg _ (List.ext_getElem (by simp) (by simp))
end Readable.Direct
