-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The summands of twoRows, before and behind the move. -/
import Direct.StageRowsTwo
import Direct.StageWeigh
import Direct.Move
import Direct.Oracles
import Direct.StageLayout
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] {H : Type} {rows n : ℕ} {W U : ArrV} {ws : List LeafV} {tables : List (Valued H)}
def rowSummands (W U : ArrV) (ws : List LeafV) : List Summand.V := plain W :: plain U :: ws.map (Summand.dense.V ·.toArrV 1)
def rowOperands (G : ℕ → ℕ → ℕ → F) (T : ℕ → ℕ → F) (tables : List (Valued H)) (h : H) : ℕ → ℕ → Values
  | 0, _ => fun l => G (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)
  | 1, _ => fun l => T (l.getD 0 0) (l.getD 1 0)
  | n + 2, _ => tables[n]?.elim 0 (·.operand h)
def twoOf (g t : Reduced.V) (zs : List Reduced.V) : TwoRows.V :=
  ⟨t.weights[1]!, g.weights[1]!, (Reduced.coef.V g 0 * Reduced.eq.V g 0 ·), (Reduced.coef.V t 0 * Reduced.eq.V t 0 ·), zs⟩
attribute [local irreducible] move.V weightsOnRows.V in
theorem twoRows_eq (grams tables further) : twoRows.V grams tables rows further = StateT.lift (weightsOnRows.V grams tables rows) >>= fun y =>
    move.V (rowSummands y.1.toArrV y.2.1 y.2.2 ++ further) none false 1 >>= fun out => out.left.casesOn (StateT.lift V.fail) fun g l =>
      l.casesOn (StateT.lift V.fail) fun t zs => pure (twoOf g t zs) := by unfold twoRows.V; exact bind_congr fun _ => by rw [List.map_map]; rfl
theorem sum_paired {α β} [Inhabited β] {R} {l : List α} {m : List β} (h : List.Forall₂ R l m) (f : α → β → F) (g : ℕ → β → F)
    (e : ∀ i, ∀ a ∈ l[i]?, ∀ b, R a b → g i b = f a b) : ∑ i ∈ range m.length, g i m[i]! = (l.zipWith f m).sum := by
  induction h generalizing g with
  | nil => rfl
  | cons r _ ih => rw [List.length_cons, sum_range_succ', List.zipWith_cons_cons, List.sum_cons, add_comm, ← ih (g <| · + 1) fun i => e (i + 1), ← e 0 _ rfl _ r]; simp
variable (hW : W.shape = [n, rows, rows]) (hU : U.shape = [n, rows]) (hws : List.Forall₂ (fun q w => w.shape = q.shape rows) tables ws)
include hW hU hws
theorem rows_value (G T) (h : H) : let ss := rowSummands W U ws; ∑ i ∈ range ss.length, ss[i]!.value (rowOperands G T tables h i) =
    inner W (fun l => G (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) + inner U (fun l => T (l.getD 0 0) (l.getD 1 0)) +
      (tables.zipWith (fun q w => inner w.toArrV (q.operand h)) ws).sum := by
  simp only [rowSummands, List.length_cons, sum_range_succ', List.length_map]
  rw [add_right_comm, add_assoc, add_comm, ← sum_paired hws _ (fun i w => (Summand.dense.V w.toArrV 1).value (rowOperands G T tables h (i + 2))) fun i q m w e => ?_]
  · refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (sum_congr rfl fun i m => by simp [mem_range.1 m]) <;>
      simp [Summand.V.value, plain, Summand.dense.V, stacked, hW, hU, inner, overAll, rowOperands, List.range_succ]
  · simp [Summand.V.value, Summand.dense.V, stacked, e, inner, overAll, rowOperands, List.range_succ, Valued.shape, Option.mem_def.1 m]
variable {g t : Reduced.V} {zs : List Reduced.V} {point rounds}
  (left : List.Forall₂ (fun s => IsLeft (Summand.placed.V s rounds) point) (rowSummands W U ws) (g :: t :: zs))
include left
theorem rows_owed (G T) (h : H) : let ss := rowSummands W U ws; let x := twoOf g t zs
    (x.a.shape = [rows] ∧ ∀ i < rows, x.a [i] = eqOn (pointOf point) 0 (log2 rows) i) ∧ x.b.shape = [rows] ∧ zs.length = tables.length ∧
    ∑ i ∈ range ss.length, (g :: t :: zs)[i]!.owed ss[i]! (rowOperands G T tables h i) =
      ∑ k ∈ range n, x.onSquares k * ∑ i ∈ range rows, ∑ j ∈ range rows, x.b [i] * x.a [j] * G k i j +
      ∑ k ∈ range n, x.onTotals k * ∑ i ∈ range rows, x.a [i] * T k i +
      (tables.zipWith (fun q r => let eq := Reduced.eq.V r
        ∑ card ∈ range Setting.parameters.cards, ∑ j1 ∈ range q.1.toTable.J1, ∑ j2 ∈ range q.1.toTable.J2, ∑ i ∈ range rows,
          Reduced.coef.V r 0 * eq 0 card * eq 2 j1 * eq 3 j2 * x.a [i] * (q.2.mapIdx fun k z => eq 1 k * z.2 h card j1 j2 i).sum) zs).sum := by
  obtain _ | ⟨hg, _ | ⟨ht, hz⟩⟩ := left
  have a := ht.weights 1; have b := hg.weights 1; have c := hg.weights 2
  simp [Summand.placed.V, Summand.masked.V, plain, Summand.dense.V, stacked, hW, hU, Summand.V.weight, Summand.V.eq] at a b c
  rw [List.forall₂_map_left_iff] at hz
  have both : List.Forall₂ (fun q (y : LeafV × Reduced.V) => y.1.shape = q.shape rows ∧ ∀ i < rows, Reduced.eq.V y.2 4 i = t.weights[1]! [i]) tables (ws.zip zs) := by
    clear hg ht
    induction hws generalizing zs with
    | nil => exact .nil
    | cons e _ ih =>
      obtain _ | ⟨u, hz⟩ := hz
      refine .cons ⟨e, fun i m => ?_⟩ (ih hz)
      have := u.weights 4
      simp [Summand.placed.V, Summand.dense.V, stacked, e, Valued.shape, Summand.V.weight, Summand.V.eq] at this
      simp [Reduced.eq.V, this.2 i m, a.2 i m]
  have len := hz.length_eq
  refine ⟨by simpa [twoOf] using a, by simpa [twoOf] using b.1, len.symm.trans hws.length_eq.symm, ?_⟩
  simp only [rowSummands, List.length_cons, sum_range_succ', List.length_map]
  conv_rhs => rw [← List.map_snd_zip len.ge, List.zipWith_map_right]
  rw [add_right_comm, add_assoc, add_comm, ← sum_paired both _ (fun i y => y.2.owed (Summand.dense.V y.1.toArrV 1) (rowOperands G T tables h (i + 2))) fun i q m y e => ?_]
  · refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (sum_congr (by simp [len]) fun i m => by have := mem_range.1 m; simp at this; simp [this]) <;>
      simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, plain, Summand.dense.V, stacked, hW, hU, overAll, rowOperands, List.range_succ, twoOf, mul_sum]
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun j m => by
        simp [Reduced.eq.V, c.2 j (mem_range.1 m), a.2 j (mem_range.1 m)]; ring
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun j m => by simp [Reduced.eq.V]; ring
  · simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, Summand.dense.V, stacked, e.1, overAll, rowOperands, List.range_succ, Valued.shape,
      Option.mem_def.1 m, mul_sum, List.mapIdx_eq_ofFn, List.sum_ofFn, twoOf, -List.getElem!_eq_getElem?_getD]
    refine sum_congr rfl fun _ _ => ?_
    iterate 3 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_range, e.2 _ (mem_range.1 ‹_›)]
    exact sum_congr rfl fun k _ => by simp [Valued.operand]; ring
omit hW hU hws left

/-! ## On a stage's matrix -/
variable {L : Layout} {ts : List Placed.V} {chained grams : List SecretV} {reads : List (List RowValues.V)} (X : H → Wide F) (v : ℕ → ℕ → F)
def valuedOf (L : Layout) (ts : List Placed.V) (chained : List SecretV) (reads : List (List RowValues.V)) : List (Valued H) :=
  ts.zipWith (fun t q => (t, (q.1, fun h => L.values (X h) t.slab v) :: q.2.map fun z => (z.z, fun h => L.values (X h) t.slab z.weight))) (chained.zip reads)
theorem valuedOf_bare : (valuedOf X v L ts chained reads).map (·.bare) = ts.zip (chained.zipWith (· :: ·.map (·.z)) reads) :=
  List.ext_getElem (by simp [valuedOf]) (by simp [valuedOf, Valued.bare])
/-- The row values are those of t, or of the whole of which t has the pieces. -/
def Over (z : RowValues.V) (t : Slab) : Prop := let s := z.table.slab
  s.id = t.id ∧ s.J1 = t.J1 ∧ s.A = t.A ∧ (s.J2 = t.J2 ∧ s.rows = t.rows ∨ s.J2 = 1 ∧ s.rows = t.J2 * t.rows)
/-- What twoRows asks of its secrets. -/
structure RowsMean (μ : H → Meanings) (L : Layout) (ts : List Placed.V) (gs : List (List Slab)) (grams chained : List SecretV)
    (reads : List (List RowValues.V)) : Prop where
  laid : L.Ok ∧ L.tables = ts.map (·.slab) ∧ L.cards = cardCount
  grams : List.Forall₂ (fun g G => ∃ n ≤ L.rows, G.shape = [n, n] ∧
    ∀ h, Boxed (μ h) G fun l => (g.map (L.gram (X h) · (l.getD 0 0) (l.getD 1 0))).sum) gs grams
  chained : List.Forall₂ (fun t z => z.shape = [cardCount, t.slab.J1, t.slab.J2, t.slab.rows] ∧
    ∀ h, Boxed (μ h) z fun l => L.values (X h) t.slab v (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0)) ts chained
  reads : List.Forall₂ (fun t l => ∀ z ∈ l, Over z t.slab ∧ z.z.shape = [cardCount, z.table.J1, z.table.J2, Table.rows.V z.table] ∧
    ∀ h, ∃ θ, μ h z.z.key = z.table.slab.read cardCount z.weight (L.switch (X h) θ)) ts reads
def gramAt (gs : List (List Slab)) (L : Layout) (X : Wide F) (k i j : ℕ) : F := ((gs.getD k []).map (L.gram X · i j)).sum
def totalAt (gs : List (List Slab)) (L : Layout) (X : Wide F) (k i : ℕ) : F := ((gs.getD k []).map (L.totals X · i)).sum
def Diagonal (gs : List (List Slab)) (L : Layout) (X : Wide F) : Prop := ∀ g ∈ gs, ∀ i < L.rows, (g.map (L.totals X · i)).sum = (g.map (L.gram X · i i)).sum
/-- The weights on the Gram matrices from number n on. -/
def onGrams (x : TwoRows.V) (gs : List (List Slab)) (n : ℕ) : List (Layout.Left F) :=
  (gs.zipIdx n).flatMap fun q => q.1.map (⟨·, x.onSquares q.2, x.onTotals q.2, 0, 0⟩)
/-- The operands of the move; Y are those of further summands. -/
def twoOperands (L : Layout) (ts : List Placed.V) (gs : List (List Slab)) (chained : List SecretV) (reads : List (List RowValues.V))
    (Y : H → ℕ → ℕ → Values) (h : H) (n : ℕ) : ℕ → Values := if n < ts.length + 2
  then rowOperands (gramAt gs L (X h)) (totalAt gs L (X h)) (valuedOf X v L ts chained reads) h n else Y h (n - (ts.length + 2))
variable {X v} {μ : H → Meanings} {gs} (m : RowsMean X v μ L ts gs grams chained reads)
include m
theorem RowsMean.diagonal (h) : (∀ k < grams.length, ∀ i < L.rows, totalAt gs L (X h) k i = gramAt gs L (X h) k i i) ↔ Diagonal gs L (X h) := by
  rw [Diagonal, List.forall_mem_iff_forall_getElem, ← m.grams.length_eq]
  exact forall₂_congr fun k a => by simp [totalAt, gramAt, a]
theorem RowsMean.squares : ∀ x ∈ grams.zipIdx, ∃ n ≤ L.rows, x.1.shape = [n, n] ∧
    ∀ h, Boxed (μ h) x.1 fun l => gramAt gs L (X h) x.2 (l.getD 0 0) (l.getD 1 0) := fun x a => by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 a)
  have lt' := m.grams.length_eq ▸ lt
  simpa [gramAt, lt', e] using m.grams.get lt' lt
theorem RowsMean.values : ∀ q ∈ valuedOf X v L ts chained reads, q.Means μ L.rows := by
  refine List.forall_mem_iff_forall_getElem.2 fun k a => ?_
  simp only [valuedOf, List.length_zipWith, List.length_zip, lt_min_iff] at a
  simp only [valuedOf, List.getElem_zipWith, List.getElem_zip]
  have mem : ts[k].slab ∈ L.tables := m.laid.2.1 ▸ List.mem_map_of_mem (List.getElem_mem _)
  obtain ⟨-, -, le, p1, -, p2, pr⟩ := m.laid.1.each _ mem
  refine ⟨le, List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun z b => ?_⟩⟩
  · obtain ⟨shape, means⟩ := m.chained.get a.1 a.2.1
    refine ⟨_, _, shape, .inl ⟨rfl, rfl⟩, fun h l => (means h l).trans (if_ctx_congr .rfl (fun c => ?_) fun _ => rfl)⟩
    replace c := (congrArg (InBox l) shape).mp c
    obtain _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨c, _ | _⟩⟩⟩⟩ := c
    exact (congrArg₂ _ (two_digits c).1 (two_digits c).2).symm
  · obtain ⟨⟨id, J1, A, long⟩, shape, means⟩ := m.reads.get a.1 a.2.2 z b
    refine ⟨_, _, shape.trans (congrArg ([_, ·, _, _]) J1), long, fun h l => ?_⟩
    obtain ⟨θ, e⟩ := means h
    have pos := m.laid.1.cards_pos; have := Nat.mul_pos p2 pr
    rw [e, ← m.laid.2.2, m.laid.1.read_switch mem id J1 A (by rcases long with u | u <;> simp [u]), shape, ← m.laid.2.2]
    refine if_congr (List.forall₂_map_right_iff (f := (· - 1)) (u := [_, _, _, _]) |>.trans ⟨fun c => ?_, .imp fun _ _ => Nat.le_sub_one_of_lt⟩) rfl rfl
    obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ := c
    simp only [List.get_eq_getElem] at J1 long
    exact .cons (by omega) (.cons (show _ < z.table.slab.J1 by omega) (.cons (show _ < z.table.slab.J2 by omega) (.cons (show _ < z.table.slab.rows by omega) .nil)))
omit m in
theorem sum_onGrams (x : TwoRows.V) (f : Layout.Left F → F) (gs : List (List Slab)) (n) : ((onGrams x gs n).map f).sum =
    ∑ k ∈ range gs.length, ((gs.getD k []).map fun s => f ⟨s, x.onSquares (n + k), x.onTotals (n + k), 0, 0⟩).sum := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih =>
    rw [onGrams, List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, sum_range_succ', add_comm]
    exact congrArg₂ _ ((ih _).trans (by simp [add_assoc, add_comm 1])) (by simp [Function.comp_def])
/-- **What the move leaves**: b Q a + a l. -/
theorem RowsMean.owed (hW : W.shape = [grams.length, L.rows, L.rows]) (hU : U.shape = [grams.length, L.rows])
    (hws : List.Forall₂ (fun q w => w.shape = q.shape L.rows) (valuedOf X v L ts chained reads) ws)
    (left : List.Forall₂ (fun s => IsLeft (Summand.placed.V s rounds) point) (rowSummands W U ws) (g :: t :: zs)) (h) :
    let ss := rowSummands W U ws; let x := twoOf g t zs; let all := (partedAll v x ts reads).map (·.toLeft) ++ onGrams x gs 0
    ((x.a.shape = [L.rows] ∧ ∀ i < L.rows, x.a [i] = eqOn (pointOf point) 0 (log2 L.rows) i) ∧ zs.length = ts.length) ∧
    ∑ i ∈ range ss.length, (g :: t :: zs)[i]!.owed ss[i]! (rowOperands (gramAt gs L (X h)) (totalAt gs L (X h)) (valuedOf X v L ts chained reads) h i) =
      L.Q all (X h) (x.a [·]) (x.b [·]) + L.l all (X h) (x.a [·]) := by
  obtain ⟨a, b, c, d⟩ := rows_owed hW hU hws left (gramAt gs L (X h)) (totalAt gs L (X h)) h
  have l1 := m.grams.length_eq; have l2 := m.chained.length_eq; have l3 := m.reads.length_eq
  replace c : zs.length = ts.length := by simpa [valuedOf, ← l2, ← l3] using c
  refine ⟨⟨a, c⟩, d.trans ?_⟩
  simp only [Q_eq, l_eq, List.map_append, List.sum_append, sum_onGrams, l1, zero_add, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  rw [List.sum_eq_zero (l := List.map _ (List.map _ _)) (by simp only [partedAll, List.forall_mem_map]; exact fun _ _ => zero_mul _), zero_add, add_assoc, add_comm (List.sum _)]
  refine congrArg₂ _ (sum_congr rfl fun k _ => ?_) (congrArg₂ _ (sum_congr rfl fun k _ => ?_)
    (congrArg _ (List.ext_getElem (by simp [partedAll, valuedOf, twoOf, ← l2, ← l3, c]) fun k u _ => ?_)))
  · simp only [gramAt, List.sum_map_mul_left, ← sum_list, gram_eq]
    rw [sum_comm]; simp only [mul_comm]
  · simp only [totalAt, List.sum_map_mul_left, ← sum_list]
  · simp only [partedAll, parted, valuedOf, List.getElem_map, List.getElem_zip, List.getElem_zipWith, m.laid.2.2,
      List.mapIdx_cons, List.sum_cons, zero_mul, zero_add]
    iterate 4 refine sum_congr rfl fun _ _ => ?_
    refine congrArg _ ?_
    simp only [Layout.values, add_mul, sum_add_distrib, mul_sum, mul_assoc, List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.map_map, Function.comp_def,
      Prod.map, id, ← List.sum_map_mul_right, sum_list, add_comm 1, twoOf]
variable (L ts) in
/-- The further summands are left at the point of a. -/
def LeftBeside (further : List Summand.V) (x : TwoRows.V) : Prop := x.a.shape = [L.rows] ∧ ts.length ≤ x.onValues.length ∧ ∃ point,
  (∀ i < L.rows, x.a [i] = eqOn (pointOf point) 0 (log2 L.rows) i) ∧
    List.Forall₂ (fun s => IsLeft (Summand.placed.V s point.length) point) further (x.onValues.drop ts.length)
/-- **Up to the move**, in both directions. -/
theorem RowsMean.wp [Judge] {s : State} (fine : s.Fine) (owed : H → F) (further Z) :
    wp (weightsOnRows.V grams (ts.zip (chained.zipWith (· :: ·.map (·.z)) reads)) L.rows) s fun y s' =>
      let ss := rowSummands y.1.toArrV y.2.1 y.2.2 ++ further; let Y := twoOperands X v L ts gs chained reads Z
      (∃ d : H → F, TookRows μ s s' (fun h => valueAll ss (Y h) - valueAll further (Z h) - d h) ∧ (∀ h, Diagonal gs L (X h) → d h = 0) ∧
        (Sure → (∀ h, owed h + d h = 0) → ∀ h, owed h = 0 ∧ Diagonal gs L (X h))) ∧
      ∀ point g t zs, List.Forall₂ (fun s => IsLeft (Summand.placed.V s point.length) point) ss (g :: t :: zs) → ∀ h,
        let x := twoOf g t zs; let all := (partedAll v x ts reads).map (·.toLeft) ++ onGrams x gs 0
        LeftBeside L ts further x ∧ owedAll ss (Y h) (g :: t :: zs) =
          L.Q all (X h) (x.a [·]) (x.b [·]) + L.l all (X h) (x.a [·]) + owedAll further (Z h) (zs.drop ts.length) := by
  rw [← valuedOf_bare X v]
  refine wp_mono (wp_weightsOnRows (gramAt gs L <| X ·) (totalAt gs L <| X ·) owed fine m.laid.1.rows m.values m.squares) ?_
  rintro y s' ⟨a, b, c, d, took, e, f⟩
  simp only [m.diagonal] at e f
  have len : (rowSummands y.1.toArrV y.2.1 y.2.2).length = ts.length + 2 := by
    simp [rowSummands, ← c.length_eq, valuedOf, ← m.chained.length_eq, ← m.reads.length_eq]
  generalize hs : rowSummands .. = ss at len
  have split h (k : ℕ → Summand.V → (ℕ → Values) → F) : ∑ n ∈ range (ss ++ further).length, k n (ss ++ further)[n]! (twoOperands X v L ts gs chained reads Z h n) =
      ∑ n ∈ range ss.length, k n ss[n]! (rowOperands (gramAt gs L (X h)) (totalAt gs L (X h)) (valuedOf X v L ts chained reads) h n) +
      ∑ n ∈ range further.length, k (ss.length + n) further[n]! (Z h n) := by
    rw [List.length_append, sum_range_add]
    exact congrArg₂ _ (sum_congr rfl fun n u => by simp [twoOperands, ← len, mem_range.1 u, List.getElem?_append_left])
      (sum_congr rfl fun n u => by simp [twoOperands, ← len, List.getElem?_append_right])
  refine ⟨⟨d, took.congr fun h => by rw [valueAll, split h fun _ s => s.value, ← hs, rows_value a b c, valueAll, add_sub_cancel_right], e, f⟩, fun point g t zs left h => ?_⟩
  have one := List.forall₂_take ss.length left; have two := List.forall₂_drop ss.length left
  rw [List.take_left, len] at one; rw [List.drop_left, len] at two
  obtain ⟨⟨⟨p, q⟩, n⟩, k⟩ := m.owed a b c (hs ▸ one) h
  have le : ts.length ≤ zs.length := by simpa using n
  refine ⟨⟨p, le, point, q, two⟩, ?_⟩
  rw [owedAll, split h fun n => (g :: t :: zs)[n]!.owed, owedAll]
  refine congrArg₂ _ (Eq.trans (sum_congr rfl fun i u => ?_) ((hs ▸ k :).trans ?_)) (sum_congr rfl fun i _ => by simp [len, add_right_comm _ 2])
  · rw [← List.take_succ_cons, ← List.take_succ_cons]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (len ▸ mem_range.1 u)]
  · have : partedAll v (twoOf g t (zs.take ts.length)) ts reads = partedAll v (twoOf g t zs) ts reads :=
      List.ext_getElem (by simp [partedAll, twoOf]; omega) (by simp [partedAll, twoOf])
    rw [this]; rfl
omit m
/-- **Soundness of twoRows.** -/
theorem spec_twoRows {X : Wide F} {μ o s} (m : RowsMean (fun _ : Unit => X) v (fun _ => μ) L ts gs grams chained reads) (further Z) :
    Spec (twoRows.V grams (ts.zip (chained.zipWith (· :: ·.map (·.z)) reads)) L.rows further) μ o s (valueAll further Z)
      (fun x _ => let all := (partedAll v x ts reads).map (·.toLeft) ++ onGrams x gs 0
        L.Q all X (x.a [·]) (x.b [·]) + L.l all X (x.a [·]) + owedAll further Z (x.onValues.drop ts.length))
      (fun x _ _ _ => LeftBeside L ts further x) fun _ _ => Diagonal gs L X := fun r fine => by
  rw [twoRows_eq]
  refine wp_bind (wp_lift (wp_mono (m.wp fine.state.1 (fun _ => s.worth μ + o.worth μ + (r + valueAll further Z)) further fun _ => Z) ?_))
  rintro y s₁ ⟨⟨d, ⟨δ, gains, e⟩, -, luck⟩, left⟩
  refine wp_bind ((spec_move (twoOperands (fun _ => X) v L ts gs chained reads (fun _ => Z) ())).use r (fine_gains fine gains).1
    fun out μ' o' s' later fine' ⟨_, _, moved⟩ back => wp_listCases (fun _ => wp_lift wp_fail)
    fun g _ u => wp_listCases (fun _ => wp_lift wp_fail) fun t zs u' => wp_pure ?_)
  rw [u, u'] at moved back
  obtain ⟨a, b⟩ := left _ _ _ _ (moved.left.imp fun _ _ => And.left) ()
  refine ⟨μ', later_trans (fine_gains fine gains).2 later, fine', a, fun h => ?_⟩
  obtain ⟨h, owes⟩ := (holds_gains fine gains).1 (back (by rw [b]; exact h)).1
  have := luck sure (fun _ => by rw [e ()] at h; linear_combination h) ()
  exact ⟨⟨this.1, owes⟩, this.2⟩
end Readable.Direct
