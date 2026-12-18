-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The index's stack at the start. -/
import Direct.Fixed
import Direct.IndexLayer
import Direct.PlanesWord
import Prover.IndexRows
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] {s : State} {z : Stack.V} {kept : List (ℕ × Indexed)}
local notation "c" => cardCount
local notation "pt" => Setting.ground.pt
@[den] theorem den_defineIndex {ω : World} {n length width all} : den ω (defineIndex n length width all)
    (layIndex.V length width all >>= V.sealIndex n (all.flatMap (·.2.kinds))) := den_index fun _ => by twin
twin indexStack startIndex
def indexCode (t : ℕ) : Readable.Code := { n := 2 ^ 31, t, randomness := 0, padStart := 0, length := 2 ^ 27 }
/-- A new stack, whose word and answers are those of rows that hold what is kept, but for the key's errors. -/
structure _root_.Readable.Stack.V.Begins (z : Stack.V) (kept : List (ℕ × Indexed)) : Prop where
  code : z.oracle.code = indexCode z.oracle.code.t ∧ c * 512 ∣ 2 ^ 27 ∧ z.oracle.rows ≠ 0
  word : z.oracle.word.toCodeword = ⟨indexWord, 2 ^ 31, z.oracle.rows, true⟩ ∧ z.oracle.answers.shape = [2, z.oracle.rows]
  points : z.oracle.points.entry = Setting.start indexZ
  new : z = { z with width := 512, limbs := 1, blocks := [], valued := [], promised := [], onFold := none, laid := none
                     share := none, tested := false }
  rows : ∃ a : ArrV, a.shape = [2 ^ 27, z.oracle.rows] ∧ IndexHolds (2 ^ 27) 512 kept a ∧ ∀ r < z.oracle.rows,
    (∀ i < 2 ^ 31, z.oracle.rowsWord [i, r] = evalF (a [·, r]) (2 ^ 27) (pt i) + Setting.start indexErrors [i, r]) ∧
    ∀ j < 2, z.oracle.answers [j, r] = evalF (a [·, r]) (2 ^ 27) (z.oracle.points [j])
  sized : Setting.rows = z.oracle.rows
  listed : ∀ first used, (first, .planes used) ∈ kept → ∀ A ∈ used, A ∈ matrices
theorem distinct : (l : List Matrix) → l.eraseDups.Nodup
  | [] => .nil
  | a :: l => have := List.length_filter_le (!· == a) l; List.eraseDups_cons (a := a) ▸ List.nodup_cons.2 ⟨by simp, distinct _⟩
termination_by l => l.length
theorem coded_at {n length rows points errors i r} {a : ArrV} (e : a.shape = [length, rows]) (hi : i < n) (hr : r < rows) :
    coded n length rows points (clip (tops a.shape) a) errors [i, r] = evalF (a [·, r]) length (points [i]) + errors [i, r] :=
  (clip_below (shape := [n, rows]) (.cons hi (.cons hr .nil))).trans (congrArg (· + _) (sum_congr rfl fun _ m =>
    congrArg (· * _) (clip_below (e ▸ .cons (mem_range.1 m) (.cons hr .nil)))))
theorem wp_indexStack [Judge] {file} {points : LeafV} (fits : ∀ A ∈ matrices, A.Fits c) (at' : points.entry =
    Setting.start indexZ) :
    wp (indexStack.V file points) s fun x s' => s' = s ∧ x.2.signs = none ∧ x.2.deferred = #[] ∧ x.1.Begins x.2.kept := by
  unfold indexStack.V
  refine wp_bind (wp_pure (wp_bind (wp_choice fun l => wp_bind (wp_choice fun l' => ?_))))
  generalize e : bySize _ = used
  have listed : used ⊆ matrices := fun A m => by
    rw [← e, bySize, List.mem_sortBy, List.mem_eraseDups, List.mem_filterMap] at m
    exact List.mem_of_getElem? m.choose_spec.2
  have few : used.length ≤ 2 ^ 21 := ((show used.Nodup from e ▸ (List.sortBy_perm ..).nodup_iff.2 (distinct _)).subperm
    listed).length_le.trans (by decide)
  obtain _ | ⟨unit, _ | ⟨n16, _ | ⟨n2, _ | ⟨n1, _ | ⟨nx, _ | _⟩⟩⟩⟩⟩ := l' <;> try exact wp_fail
  dsimp -zeta only
  extract_lets all kept
  have planes first u (m : (first, .planes u) ∈ kept) : u = used ∧ used ≠ [] := by
    have := (List.of_mem_zip m).2; cases used <;> simp_all [all, addressesOf]
  refine wp_bind (wp_then (layIndex_ok _ _ _ _) ?_)
  rintro a _ ⟨⟨shape, holds⟩, rfl⟩
  generalize c * List.sum _ = rows at shape
  refine fun g k go => holds_ite fun pos => Judge.given fun f ⟨hf, gen, sized⟩ => Judge.given fun y hy => go _ _ ?_
  simp only [shape, List.getElem!_cons_zero, List.getElem!_cons_succ] at hf hy pos sized ⊢; rw [← shape] at hf hy
  refine wp_bind (wp_bind (wp_choice fun l => ?_))
  obtain _ | ⟨t, _ | _⟩ := l <;> try exact wp_fail
  refine wp_bind (wp_pure (wp_bind (wp_require fun ok => wp_bind (wp_require fun _ => wp_pure (wp_pure
    ⟨rfl, rfl, rfl, ⟨rfl, (of_decide_eq_true ok).2.2.2.1, pos.2.2.ne'⟩, ⟨rfl, rfl⟩, at', rfl,
    ⟨a, shape, holds ?_, fun r hr => ⟨fun i hi => ?_, fun j hj => ?_⟩⟩, sized, fun _ _ m => (planes _ _ m).1 ▸ listed⟩)))))
  · rintro ⟨first, u | _⟩ m; swap; · trivial
    obtain ⟨rfl, ne⟩ := planes _ _ m
    have : kept.flatMap (·.2.kinds) = (Indexed.planes u).kinds := by simp [kept, all, ne, Indexed.kinds, addressesOf]
    rw [this] at gen
    exact fun i hi => ⟨fits _ (listed (List.getElem_mem _)), Matrix.listed_used few (gen (by simpa [Indexed.kinds])) hi⟩
  · refine (congrFun hf _).trans ((coded_at shape hi hr).trans ?_)
    rw [Setting.dom.2, domLeaf, clip_in _ (In.single (by omega))]; rfl
  · exact (congrFun hy _).trans ((coded_at shape hj hr).trans (at' ▸ add_zero _))

theorem _root_.Readable.Stack.V.Indexes.read [Decoding] (h : z.Indexes kept) (k : Kept.V) (t : Placement) (card i) :
    z.read (Kept.place.V k) t.part card 0 (t.first + i) = k.read (z.oracle.code.length / c) z.oracle.value t card i := by
  simp [Stack.V.read, Stack.V.entry, Kept.V.read, Kept.place.V, h.1, List.map_take]
theorem indexCode_ok (t) : let C := (indexCode t).decoded; C.johnson ∧ C.exact ∧ C.skip = 0 ∧ C.n = 2 ^ 31 ∧ C.len = 2 ^ 27 := by
  rw [show (indexCode t).decoded = (indexCode 0).decoded from rfl]; decide +kernel
/-- What a key grants. -/
def IndexNear (rows : ℕ) : Prop := Public.Near pt (Setting.start indexErrors) (Setting.start indexZ) rows (indexCode 0).decoded
section
variable (h : z.Begins kept)
include h
theorem _root_.Readable.Stack.V.Begins.coded : let C := z.oracle.code.decoded; C.johnson ∧ C.exact ∧ C.skip = 0 ∧
    (IndexNear z.oracle.rows → Public.Near pt (Setting.start indexErrors) z.oracle.points z.oracle.rows C) ∧
    ∃ a : ArrV, a.shape = [C.len, z.oracle.rows] ∧ IndexHolds z.oracle.code.length z.width kept a ∧
    (∀ i < C.n, ∀ r < z.oracle.rows, z.oracle.rowsWord [i, r] = evalF (a [·, r]) C.len (pt i) + Setting.start indexErrors [i,
      r]) ∧
    ∀ j < 2, ∀ r < z.oracle.rows, z.oracle.answers [j, r] = evalF (a [·, r]) C.len (z.oracle.points [j]) := by
  obtain ⟨a, shape, holds, rows⟩ := h.rows
  have ok := indexCode_ok z.oracle.code.t
  rw [← h.code.1] at ok; obtain ⟨x, y, u, n, len⟩ := ok
  refine ⟨x, y, u, fun near => by rw [h.code.1, h.points]; exact near, a, ?_⟩
  rw [n, len, h.code.1, show z.width = 512 by rw [h.new]]
  exact ⟨shape, holds, fun i u r v => (rows r v).1 i u, fun i u r v => (rows r v).2 i u⟩
theorem _root_.Readable.Stack.V.Begins.fine [Decoding] (near : Decoding.lucky → IndexNear z.oracle.rows) (μ tie) :
    z.Fine μ tie s := by
  obtain ⟨johnson, -, skip, close, a, -, -, word, -⟩ := h.coded
  have two : z.oracle.code.points = 2 := by rw [h.code.1]; rfl
  have : z.oracle.Fine := ⟨⟨(congrArg (·.n) h.word.1).trans (congrArg (·.n) h.code.1).symm, congrArg (·.rows) h.word.1,
    two ▸ h.word.2⟩,
    ⟨johnson, skip.trans_le (Nat.zero_le _), two.ge⟩, fun l => outside_word skip word (close (near l)), fun _ u => by omega⟩
  rw [h.new]
  constructor; swap; any_goals (simp; done)
  refine fun _ => ⟨this, two, ?_⟩
  rw [h.code.1]; exact ⟨by simpa [indexCode] using h.code.2.1, dvd_zero _, show 512 = 2 ^ log2 512 by decide⟩
theorem _root_.Readable.Stack.V.Begins.indexes [Decoding] (near : IndexNear z.oracle.rows) (value : z.oracle.value =
    decoded.value z.oracle)
    (good : ∀ row < z.oracle.rows, z.oracle.Good row → decoded.good z.oracle row) : z.Indexes kept := by
  obtain ⟨-, exact, skip, close, a, shape, holds, word, answers⟩ := h.coded
  refine ⟨by rw [h.code.1]; rfl, by rw [h.new], a, holds, fun all => ?_⟩
  rw [ArrV.Agrees, shape, value]
  rintro _ (_ | ⟨x, _ | ⟨y, ⟨⟩⟩⟩)
  exact value_word skip word exact (close near) answers y (good _ y (all _ y)) x
theorem _root_.Readable.Stack.V.Begins.laid [Decoding] {x : IndexState.V} {o : Oracles.V} (fits : ∀ A ∈ matrices, A.Fits c) (m :
    z ∈ o.stack[2]?)
    (g : z.Indexes x.kept) : x.Laid o :=
  ⟨(fits _ (.head _)).2.2.1, z, m, g, congrArg (·.length) h.code.1, congrArg (·.id) h.word.1, h.code.2.2⟩
/-- With a right key all rows are good, and word and answers are theirs. -/
theorem _root_.Readable.Stack.V.Begins.right (none : Setting.start indexErrors = 0) : IndexNear z.oracle.rows ∧
    ∀ r < z.oracle.rows,
    let C := z.oracle.code.decoded; let v i := decoded.value z.oracle [i, r]; decoded.good z.oracle r ∧
    (∀ i < C.n, z.oracle.rowsWord [i, r] = evalF v C.len (pt i)) ∧ ∀ j < 2, z.oracle.answers [j, r] =
      pastF v C.skip C.len (z.oracle.points [j]) := by
  obtain ⟨-, exact, skip, close, a, shape, holds, word, answers⟩ := h.coded
  have near : IndexNear z.oracle.rows := by
    rw [IndexNear, none]; exact Public.near_zero Setting.ground.distinct (indexCode_ok 0).2.1 ..
  refine ⟨near, fun r u => ?_⟩
  have word' i m := (word i m r u).trans ((congrArg _ (congrFun none _)).trans (add_zero _))
  have good : decoded.good z.oracle r := ⟨(a [·, r]), CodesKit.row_iff.2
    ⟨fun j m => by rw [skip, CodesKit.pastF_zero, answers j m r u], ∅, by simp, fun i m _ => word' i m⟩⟩
  have same x := (CodesKit.evalF_congr (fun _ => value_word skip word exact (close near) answers u good) x).symm
  exact ⟨good, fun i m => (word' i m).trans (same _), fun j m => by
    rw [skip, CodesKit.pastF_zero]; exact (answers j m r u).trans (same _)⟩
end
theorem fine_unsigned {x : IndexState.V} (a : x.signs = none) (b : x.deferred = #[]) : x.Fine s ∧ ∀ μ, x.owed μ = 0 ∧ x.Debts μ :=
  ⟨by constructor <;> simp [a, b], fun _ => by simp [IndexState.V.owed, IndexState.V.Debts, a, b]⟩
/-- **The start**, against any prover. -/
theorem wp_startIndex {file} {points : LeafV} (fits : ∀ A ∈ matrices, A.Fits c) (at' : points.entry = Setting.start indexZ) :
    wp (startIndex.V file points) s fun x s' => s' = s ∧ x.2.signs = none ∧ x.2.deferred = #[] ∧ x.1.Begins x.2.kept ∧
      (IndexNear x.1.oracle.rows → x.1.Indexes x.2.kept ∧ ∀ μ tie s, x.1.Fine μ tie s) :=
  wp_then (wp_indexStack fits at') fun _ _ ⟨a, b, d, e⟩ => wp_bind (wp_ghost (wp_pure
    ⟨a, b, d, e, fun near => ⟨e.indexes near rfl fun _ _ => id, fun _ _ _ => e.fine (fun _ => near) ..⟩⟩))
end Readable.Direct
