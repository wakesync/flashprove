-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The claims that closing oracles take. -/
import Direct.Move
import Direct.StackFrame
import Direct.TilesMath
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
open Sumcheck
section
variable {α β γ : Type} {P : List (Summand.V × Values)}
def operandsOf (P : List (Summand.V × Values)) (n _ : ℕ) : Values := P[n]!.2
theorem sum_atPlace [Inhabited α] (l : List α) (f : α → F) : ∑ n ∈ range l.length, f l[n]! = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, sum_range_succ']; simp [← ih, add_comm]
theorem value_pairs : valueAll (P.map (·.1)) (operandsOf P) = (P.map fun q => q.1.value fun _ => q.2).sum := by
  rw [← sum_atPlace, valueAll, List.length_map]; exact sum_congr rfl fun n m => by unfold operandsOf; simp [mem_range.1 m]
theorem owed_pairs (l : List ((Summand.V × Values) × Reduced.V)) : owedAll ((l.map (·.1)).map (·.1)) (operandsOf (l.map (·.1))) (l.map (·.2)) =
    (l.map fun q => q.2.owed q.1.1 fun _ => q.1.2).sum := by
  rw [← sum_atPlace, owedAll]; simp only [List.length_map]; exact sum_congr rfl fun n m => by unfold operandsOf; simp [mem_range.1 m]
theorem paired {p : γ → β → Prop} {f : α → γ} {l rest left} (h : List.Forall₂ p (l.map f ++ rest) left) : ∃ (q : List (α × β)) (more : List β),
    l = q.map (·.1) ∧ left = q.map (·.2) ++ more ∧ (∀ x ∈ q, p (f x.1) x.2) ∧ List.Forall₂ p rest more := by
  induction l generalizing left with
  | nil => exact ⟨[], left, rfl, rfl, by simp, h⟩
  | cons a l ih =>
    obtain _ | ⟨u, v⟩ := h
    obtain ⟨q, more, rfl, rfl, d, e⟩ := ih v; exact ⟨(a, _) :: q, more, rfl, rfl, List.forall_mem_cons.2 ⟨u, d⟩, e⟩
theorem byParts {κ} {p : γ → β → Prop} {f : α → γ} {l : List (κ × List α)} {left} (h : List.Forall₂ p (l.map (·.2.map f)).flatten left) :
    ∃ q : List (κ × List (α × β)), l = q.map (fun x => (x.1, x.2.map (·.1))) ∧ left = (q.map (·.2.map (·.2))).flatten ∧
      ∀ x ∈ q, ∀ y ∈ x.2, p (f y.1) y.2 := by
  induction l generalizing left with
  | nil => cases h; exact ⟨[], rfl, rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨k, a⟩ := a
    obtain ⟨u, more, rfl, rfl, d, e⟩ := paired h
    obtain ⟨q, rfl, rfl, g⟩ := ih e; exact ⟨(k, u) :: q, rfl, rfl, List.forall_mem_cons.2 ⟨d, g⟩⟩
theorem split_flatten (l : List α) (f : α → List β) : (l.map fun a => (f a).length).splitLengths (l.map f).flatten = l.map f := by
  induction l <;> simp [List.splitLengths_cons, *]
theorem forall₂_right_mem' {p : α → β → Prop} {l m b} (h : List.Forall₂ p l m) (k : b ∈ m) : ∃ a, p a b := by
  induction h with
  | nil => cases k
  | cons a _ ih => exact (List.mem_cons.1 k).elim (· ▸ ⟨_, a⟩) ih
theorem owed_groups {κ} (l : List (κ × List (α × Reduced.V))) (f : κ → α → Summand.V × Values) : let P := l.flatMap fun x => x.2.map (f x.1 ·.1)
    owedAll (P.map (·.1)) (operandsOf P) (l.map (·.2.map (·.2))).flatten = (l.map fun x => (x.2.map fun y => y.2.owed (f x.1 y.1).1 fun _ => (f x.1 y.1).2).sum).sum := by
  simpa only [List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def, List.sum_flatten] using owed_pairs (l.flatMap fun x => x.2.map fun y => (f x.1 y.1, y.2))
end
abbrev Summands := List (ℕ × Summand.V)
variable {z : Stack.V} {i : ℕ}
/-- The limbs' rounds begin at first. -/
def byLimbs (z : Stack.V) (first : ℕ) (x : Summand.V) : Summand.V := if z.limbs = 1 then x else { x with dims := x.dims.set 2 ⟨z.limbs, first⟩ }
theorem byLimbs_columns {b g n} : byLimbs z n (overColumns.V c b z.limbs g) = columnsAt b z.limbs g (if z.limbs = 1 then 0 else n) := by unfold byLimbs; split <;> rfl
def OnRows (z : Stack.V) (x : Kept.V × Summands) : Prop := ∀ q ∈ x.2, ∃ n, q.1 + n ≤ c * x.1.rows ∧ q.2.Rowed n (stackPlaces z)
def OnTiles (z : Stack.V) (x : Kept.V × Summands) : Prop :=
  ∀ q ∈ x.2, OverTensor (Kept.tiles.V x.1) q ∧ Tiles.Fits (Kept.tiles.V x.1) ∧ c * (512 * stackPlaces z) = 2 ^ 28
theorem OverRows.on {k : Kept.V} {l : Summands} (h : ∀ q ∈ l, OverRows (Kept.tiles.V k) q) (fits : Tiles.Fits (Kept.tiles.V k))
    (e : l ≠ [] → c * (512 * stackPlaces z) = 2 ^ 28) : OnRows z (k, l) := fun q m => by
  obtain ⟨y, a, n, b, d⟩ := h q m; have e := e (List.ne_nil_of_mem m); have := (fits.1 y a).2.trans e.symm
  have : y.places = stackPlaces z := by have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right (e ▸ Nat.two_pow_pos _)) this; omega
  exact ⟨n, b, this ▸ d⟩
section
variable [Decoding] (z) (L W : ArrV) (l : List (Kept.V × Summands))
abbrev runsOf := Stacked.onRuns z z.oracle.value (L [·]) (W [·])
def tilePairs := l.flatMap fun x => x.2.map fun q => (q.2, onNumber (Kept.tiles.V x.1) (runsOf z L W x.1) q)
def rowPairs := l.flatMap fun x => x.2.map fun q => (q.2, onRow (runsOf z L W x.1) q)
def worthOf (P : List (Summand.V × Values)) : F := (P.map fun q => q.1.value fun _ => q.2).sum
theorem rowPairs_fst : (rowPairs z L W l).map (·.1) = (l.map (·.2)).flatten.map (·.2) := by simp [rowPairs, List.flatMap_def, Function.comp_def]
theorem tilePairs_fst : (tilePairs z L W l).map (·.1) = (l.map (·.2)).flatten.map (·.2) := by simp [tilePairs, List.flatMap_def, Function.comp_def]
end
/-- A closing oracle, its summands over columns with their operands by the rows, and what follows. -/
structure Claiming where
  (k : Kept.V) (columns : List (Summand.V × (Values → Values))) (next : List Reduced.V → List CoinV → V (Summands × Summands))
variable [Judge]
def Claiming.Follows (e : Claiming) (z : Stack.V) : Prop := ∀ n r (x : List (_ × Reduced.V)) (L W : ArrV), e.columns = x.map (·.1) →
  (∀ y ∈ x, LeftOf r (byLimbs z n y.1.1) y.2) → (∀ l < z.limbs, L [l] = eqAtV (coinsAt r (if z.limbs = 1 then 0 else n) z.limbs) l) →
  (∀ j < z.width, W [j] = eqAtV (coinsAt r 0 z.width) j) → Sumcheck.Gives (e.next (x.map (·.2)) r) fun out => OnTiles z (e.k, out.1) ∧ OnRows z (e.k, out.2) ∧
    ∀ [Decoding], (x.map fun y => y.2.owed (byLimbs z n y.1.1) fun _ => y.1.2 z.oracle.value).sum =
      worthOf (tilePairs z L W [(e.k, out.1)]) + worthOf (rowPairs z L W [(e.k, out.2)])
theorem follows_plain {k : Kept.V} {own : List RowClaim.V} (pow : z.width = 2 ^ log2 z.width) (place : ∀ y ∈ own, y.place = Kept.place.V k) :
    Claiming.Follows ⟨k, own.map fun x => (overColumns.V c x.b z.limbs x.onLimb, (Stacked.lines z · x)), fun left _ => do
      let w ← Kept.placeWeights.V k (own.zip left) (stackPlaces z) z.width; pure ([], [(0, Summand.dense.V w.toArrV 1)])⟩ z := by
  intro n r x L W e left hL hW s
  obtain ⟨x, rfl, rfl⟩ : ∃ u : List (RowClaim.V × Reduced.V), own = u.map (·.1) ∧
      x = u.map fun y => ((overColumns.V c y.1.b z.limbs y.1.onLimb, (Stacked.lines z · y.1)), y.2) := by
    refine ⟨own.zip (x.map (·.2)), (List.map_fst_zip (by simpa using (congrArg List.length e).le)).symm, ?_⟩
    conv_lhs => rw [← List.zip_unzip x, List.unzip_eq_map, ← e]
    simp only [List.zip_map_left]; rfl
  simp only [List.forall_mem_map, byLimbs_columns, List.map_map, Function.comp_def, List.zip_map', List.map_id'] at left place ⊢
  replace left y m := axes_of rfl rfl rfl (left y m).1 (left y m).2
  refine wp_then (wp_placeWeights (r := r) pow fun y m => ⟨place y m, (left y m).2.1⟩) ?_
  rintro w _ ⟨rfl, shape, g⟩
  refine wp_pure ⟨rfl, nofun, List.forall_mem_singleton.2 ⟨_, (zero_add _).le, .inl ⟨rfl, rfl, by simp [Summand.dense.V, stacked], _, by simp [dense_dims shape, stacked]; rfl⟩⟩, ?_⟩
  intro; refine (g z (L [·]) (W [·]) _ rfl hW fun y m l k => ((left y m).2.2.1.eq l k).trans (hL l k).symm).trans ?_
  simp [worthOf, tilePairs, rowPairs, value_dense shape, onRow, Summand.V.byPlace, Summand.V.number, dense_dims shape, digits.V]; rfl
theorem follows_tiled {k : Kept.V} {own : List TileClaim.V} (fits : Tiles.Fits (Kept.tiles.V k)) (each : ∀ y ∈ own, y.place = Kept.tiles.V k ∧ y.Fits)
    (sizes : z.width = 512 ∧ z.limbs = 1 ∧ c * (512 * stackPlaces z) = 2 ^ 28) (whole : c * z.limbs * z.width ∣ z.oracle.code.length) :
    Claiming.Follows ⟨k, own.map fun x => (x.columns, (x.operand <| Stacked.behind z ·)), fun left r => do
      let l ← (own.zip left).mapM fun x => TileClaim.next.V x.1 x.2 r; pure (l.unzip.map List.flatten List.flatten)⟩ z := by
  intro n r x L W e left hL hW
  obtain ⟨x, rfl, rfl⟩ : ∃ u : List (TileClaim.V × Reduced.V), own = u.map (·.1) ∧ x = u.map fun y => ((y.1.columns, (y.1.operand <| Stacked.behind z ·)), y.2) := by
    refine ⟨own.zip (x.map (·.2)), (List.map_fst_zip (by simpa using (congrArg List.length e).le)).symm, ?_⟩
    conv_lhs => rw [← List.zip_unzip x, List.unzip_eq_map, ← e]
    simp only [List.zip_map_left]; rfl
  simp only [List.forall_mem_map, byLimbs, sizes.2.1, sizes.1, if_true, List.map_map, Function.comp_def, List.zip_map', List.map_id'] at left each hL hW ⊢
  refine (gives_mapM fun y m => (gives_next (each y m).2 (left y m)).mono fun _ a => (each y m).1 ▸ a).bind fun l h => gives_pure ?_
  have all q (m : q ∈ l) := (forall₂_right_mem' h m).choose_spec
  simp only [List.unzip_eq_map, Prod.map]
  refine ⟨List.forall_mem_flatten.2 (List.forall_mem_map.2 fun q m y u => ⟨(all q m).1 y u, fits, sizes.2.2⟩),
    OverRows.on (List.forall_mem_flatten.2 (List.forall_mem_map.2 fun q m => (all q m).2.1)) fits fun _ => sizes.2.2, ?_⟩
  intro
  have len : z.oracle.code.length = 2 ^ 28 := by
    rw [← sizes.2.2, stackPlaces, ← mul_assoc, ← Nat.mul_div_cancel' whole, sizes.1, sizes.2.1, mul_one, Nat.mul_div_cancel_left]
    exact Nat.pos_of_mul_pos_right (mul_assoc c 512 _ ▸ sizes.2.2 ▸ Nat.two_pow_pos _)
  rw [← sum_related h (g := fun q => worthOf (tilePairs z L W [(k, q.1)]) + worthOf (rowPairs z L W [(k, q.2)])) fun y q a => ?_]
  · simp [worthOf, tilePairs, rowPairs, List.sum_flatten, Function.comp_def, List.sum_map_add]
  rw [a.2.2 _ (runsOf z L W k) fun card row place => ?_]; · simp [worthOf, tilePairs, rowPairs, Function.comp_def]
  simp only [Stacked.onRuns, Stacked.place, sizes.1, sizes.2.1, sum_range_one, hL 0 one_pos]
  exact sum_congr rfl fun e m => by simp [hW e (mem_range.1 m), coinsAt, log2, Stacked.entry, Tiles.cell, Stacked.behind, Stacked.rowOf, Kept.tiles.V, len, add_assoc]
/-- The closing oracles take their claims. -/
def KeptClaimed (o : Oracles.V) (s : State) (z : Stack.V) (closing : List Kept.V) := fun out (p : Oracles.V × State) =>
  ∃ (E : List Claiming) (rowClaims : _) (tileClaims : _), closing = E.map (·.k) ∧ out = E.map (fun e => (e.columns.map (·.1), e.next)) ∧
    p = ({ o with rowClaims, tileClaims }, s) ∧ tileClaims ⊆ o.tileClaims ∧ (∀ e ∈ E, e.Follows z) ∧
    (∀ v more, let f (q : List RowClaim.V × List TileClaim.V) := q.1.map (Stacked.lines z v) ++ q.2.map (·.operand (Stacked.behind z v))
      (Stacked.taken (closing ++ more) o.rowClaims o.tileClaims).flatMap f = (E.flatMap (·.columns.map (·.2 v))) ++ (Stacked.taken more rowClaims tileClaims).flatMap f) ∧
    ∀ [Decoding] μ n, o.worth μ = p.1.worth μ + worthOf (E.flatMap (·.columns.map fun q => (byLimbs z n q.1, q.2 z.oracle.value)))
theorem wp_keptClaims {closing : List Kept.V} (h : ∀ k ∈ closing, k.stack = i ∧ Tiles.Fits (Kept.tiles.V k)) (fits : ∀ x ∈ o.tileClaims, x.Fits)
    (same : o.stack[i]!.oracle = z.oracle ∧ o.stack[i]!.limbs = z.limbs) (pow : z.width = 2 ^ log2 z.width) (whole : c * z.limbs * z.width ∣ z.oracle.code.length) :
    wp (closing.mapM (Kept.claims.V · (stackPlaces z) z.width z.limbs)) (o, s) (KeptClaimed o s z closing) := by
  refine wp_mapM _ ⟨[], _, _, rfl, rfl, rfl, by simp, by simp, by simp, by simp [worthOf]⟩ ?_
  rintro _ k _ _ _ e ⟨E, rows, tiles, rfl, rfl, rfl, sub, a, t, b⟩
  replace h := h k (by simp [e])
  unfold Kept.claims.V
  refine wp_ite (fun tiled => wp_bind (wp_lift (wp_pure (wp_bind (wp_lift (wp_require fun req => wp_bind (wp_modifyGet (wp_pure ?_)))))))) fun plain =>
    wp_bind (wp_lift (wp_pure (wp_bind (wp_modifyGet (wp_pure ?_)))))
  · simp only [List.partition_eq_filter_filter]
    have each y (m : y ∈ (tiles.filter (·.place = Kept.tiles.V k)).reverse) : y.place = Kept.tiles.V k ∧ y.Fits := by simp at m; exact ⟨m.2, fits y (sub m.1)⟩
    refine ⟨E ++ [_], _, _, ?_, ?_, rfl, fun _ m => sub (List.mem_of_mem_filter m), List.forall_mem_append.2 ⟨a, List.forall_mem_singleton.2
      (follows_tiled h.2 each (of_decide_eq_true req) whole)⟩, fun v more => ?_, fun μ n => ?_⟩
    · simp
    · simp [Function.comp_def]
    · rw [List.append_assoc]; simp [t, Stacked.taken, tiled, Function.comp_def, Kept.tiles.V]; rfl
    · have := ((List.filter_append_perm (fun x => decide (x.place = Kept.tiles.V k)) tiles).map fun x => x.worth (stackRows o.stack[x.place.1]!)).sum_eq
      rw [List.map_append, List.sum_append, ← List.sum_reverse, ← List.map_reverse, List.map_congr_left (g := (·.worth (Stacked.behind z z.oracle.value))) fun y m => by
        rw [(each y m).1, show (Kept.tiles.V k).1 = i from h.1]; unfold stackRows; rw [same.1]; rfl] at this
      rw [b μ n]; simp only [Oracles.V.worth, worthOf, List.flatMap_append, List.map_append, List.sum_append, List.flatMap_singleton, List.map_map,
        Function.comp_def, byLimbs, (of_decide_eq_true req).2.1, if_true, TileClaim.V.worth] at this ⊢; linear_combination -this
  · dsimp only; set own := if (rows.partition _).1.isEmpty then _ else (rows.partition _).1.reverse with hown; replace hown := hown.symm; clear_value own
    have each y (m : y ∈ own) : y.place = Kept.place.V k := by subst hown; split at m <;> simp at m <;> simp [m]
    refine ⟨E ++ [_], _, _, ?_, ?_, rfl, sub, List.forall_mem_append.2 ⟨a, List.forall_mem_singleton.2 (follows_plain pow each)⟩, fun v more => ?_, fun μ n => ?_⟩
    · simp
    · simp [Function.comp_def]
    · rw [List.append_assoc]; simp only [t, List.singleton_append, Stacked.taken, if_neg plain, List.flatMap_append, List.append_assoc, List.flatMap_cons, List.map_map,
        List.map_nil, List.flatMap_nil, List.append_nil, ← hown]; rfl
    · let g (x : RowClaim.V) := x.worth o.stack[x.place.1]!
      have : (rows.map g).sum = (own.map g).sum + ((rows.partition (·.place = Kept.place.V k)).2.map g).sum := by
        rw [← ((List.filter_append_perm (fun x => decide (x.place = Kept.place.V k)) rows).map g).sum_eq, ← hown]; split
        · rename_i h; rw [List.partition_eq_filter_filter, List.isEmpty_iff] at h; simp only at h
          simp [h, g, RowClaim.V.worth, Function.comp_def]
        · simp [Function.comp_def, List.sum_reverse]
      rw [List.map_congr_left (l := own) (g := (·.worth z)) fun y m => by
        simp only [g, each y m, show (Kept.place.V k).1 = i from h.1, RowClaim.V.worth, Stack.V.read, Stack.V.entry, same]] at this
      rw [b μ n]; simp only [Oracles.V.worth, g, this, worthOf, List.flatMap_append, List.map_append, List.sum_append, List.flatMap_singleton, List.map_map,
        Function.comp_def, byLimbs_columns, fun x n => value_claim (z := z) (x := x) (first := n) (Y := fun _ => Stacked.lines z z.oracle.value x) rfl]; ring
variable {r : List CoinV} {L W : ArrV}
theorem wp_next {n} {q : List (Claiming × List (_ × Reduced.V))} (h : ∀ x ∈ q, x.1.Follows z ∧ x.1.columns = x.2.map (·.1) ∧ ∀ y ∈ x.2, LeftOf r (byLimbs z n y.1.1) y.2)
    (hL : ∀ l < z.limbs, L [l] = eqAtV (coinsAt r (if z.limbs = 1 then 0 else n) z.limbs) l) (hW : ∀ j < z.width, W [j] = eqAtV (coinsAt r 0 z.width) j) :
    wp (q.mapM fun x => StateT.lift (x.1.next (x.2.map (·.2)) r)) (o, s) fun out p => p = (o, s) ∧ ∃ T R : List (Kept.V × Summands), q.map (·.1.k) = T.map (·.1) ∧
      T.map (·.1) = R.map (·.1) ∧ out.map (·.1) = T.map (·.2) ∧ out.map (·.2) = R.map (·.2) ∧ (∀ x ∈ T, OnTiles z x) ∧ (∀ x ∈ R, OnRows z x) ∧ ∀ [Decoding],
      (q.map fun x => (x.2.map fun y => y.2.owed (byLimbs z n y.1.1) fun _ => y.1.2 z.oracle.value).sum).sum = worthOf (tilePairs z L W T) + worthOf (rowPairs z L W R) := by
  induction q with
  | nil => exact wp_pure ⟨rfl, [], [], rfl, rfl, rfl, rfl, nofun, nofun, by simp [worthOf, tilePairs, rowPairs]⟩
  | cons x q ih =>
    obtain ⟨⟨a, b, d⟩, h⟩ := List.forall_mem_cons.1 h
    rw [List.mapM_cons]
    refine wp_bind (wp_lift ((a n r _ L W b d hL hW).wp fun y ⟨t, u, e⟩ => wp_then (ih h) ?_))
    rintro out _ ⟨rfl, T, R, a, b, d, f, g, k, m⟩
    refine wp_pure ⟨rfl, _ :: T, _ :: R, by simp [a], by simp [b], by simp [d], by simp [f], List.forall_mem_cons.2 ⟨t, g⟩, List.forall_mem_cons.2 ⟨u, k⟩, ?_⟩
    intro; rw [List.map_cons, List.sum_cons, e, m]; simp [worthOf, tilePairs, rowPairs]; ring
theorem wp_areas {T : List (Kept.V × Summands)} {left} (h : ∀ x ∈ T, OnTiles z x ∧ Tiles.Fits (Kept.tiles.V x.1)) (moved : Moved ((T.map (·.2)).flatten.map (·.2)) r left)
    (long : ((((T.map (·.1)).zipWith Kept.claimed.V (T.map (·.2))).flatten.map (·.bits)).foldl max 0 + log2 c) ≤ r.length) :
    wp (((T.map (·.1)).zip ((T.map (·.2)).zip (((T.map (·.2)).map (·.length)).splitLengths left))).mapM fun x => StateT.lift (Kept.onAreas.V x.1 x.2.1 x.2.2 r)) (o, s)
    fun out p => p = (o, s) ∧ ∃ A : List (Kept.V × Summands), T.map (·.1) = A.map (·.1) ∧ out = A.map (·.2) ∧ (∀ x ∈ A, OnRows z x) ∧ ((∀ x ∈ T, x.1.Tame) → ∀ [Decoding],
      owedAll ((T.map (·.2)).flatten.map (·.2)) (operandsOf (tilePairs z L W T)) left = worthOf (rowPairs z L W A)) := by
  have a := moved.left
  simp only [List.map_flatten, List.map_map, Function.comp_def] at a
  obtain ⟨q, rfl, rfl, d⟩ := byParts a
  have list := split_flatten q (·.2.map (·.2))
  have owed [Decoding] := owed_groups q fun k y => (y.2, onNumber (Kept.tiles.V k) (runsOf z L W k) y)
  replace long x (m : x ∈ q) : ∀ a ∈ Kept.claimed.V x.1 (x.2.map (·.1)), a.bits + log2 c ≤ r.length := fun a k => le_trans (Nat.add_le_add_right (by
    rw [List.foldl_max]; refine le_max_of_le_right (List.le_max?_getD_of_mem (List.mem_map_of_mem ?_))
    simp only [List.map_map, List.zipWith_map, List.zipWith_self, List.mem_flatten, List.mem_map]; exact ⟨_, ⟨x, m, rfl⟩, k⟩) _) long
  simp only [List.map_map, Function.comp_def, List.length_map, tilePairs, List.flatMap_def, List.map_flatten, List.forall_mem_map] at list owed h ⊢
  rw [list]; simp only [List.zip_map', List.mapM_map, Function.comp_def, owed]; clear list owed a moved
  induction q with
  | nil => exact wp_pure ⟨rfl, [], rfl, rfl, nofun, fun _ _ => rfl⟩
  | cons x q ih =>
    simp only [List.forall_mem_cons, List.mapM_cons] at d long h ⊢
    have one := gives_onAreas h.1.2 (fun y m => ⟨(h.1.1 _ (List.mem_map_of_mem m)).1, (d.1 y m).1, (d.1 y m).2.1⟩) long.1
    refine wp_bind (wp_lift (Sumcheck.Gives.wp (p := fun out => OnRows z (x.1, out) ∧ (x.1.Tame → ∀ M, (x.2.map fun q => q.2.owed q.1.2 fun _ =>
      onNumber (Kept.tiles.V x.1) M q.1).sum = (out.map fun q => q.2.value fun _ => onRow M q).sum)) ?_ fun y ⟨t, e⟩ => wp_then (ih d.2 long.2 h.2) ?_))
    · obtain ⟨k, _ | ⟨y, l⟩⟩ := x
      · rw [show Kept.onAreas.V k _ _ r = pure [] by rw [Kept.onAreas.V, Kept.claimed.V, List.filter_eq_nil_iff.2 (by simp)]; rfl]
        exact fun s => wp_pure ⟨rfl, nofun, fun _ _ => rfl⟩
      · exact one.mono fun _ a => ⟨OverRows.on a.1 h.1.2 fun _ => (h.1.1 _ (.head _)).2.2, a.2⟩
    rintro out _ ⟨rfl, A, a, rfl, b, f⟩
    refine wp_pure ⟨rfl, _ :: A, by simp [a], rfl, List.forall_mem_cons.2 ⟨t, b⟩, fun g _ => ?_⟩
    rw [List.map_cons, List.sum_cons, e g.1, f g.2]; simp [worthOf, rowPairs, Function.comp_def]
omit [Judge]
theorem merge_rows {R A : List (Kept.V × Summands)} (e : R.map (·.1) = A.map (·.1)) (a : ∀ x ∈ R, OnRows z x) (b : ∀ x ∈ A, OnRows z x) : ∃ new : List (Kept.V × Summands),
    R.map (·.1) = new.map (·.1) ∧ (R.map (·.2)).zipWith (· ++ ·) (A.map (·.2)) = new.map (·.2) ∧ (∀ x ∈ new, OnRows z x) ∧
    ∀ [Decoding], worthOf (rowPairs z L W new) = worthOf (rowPairs z L W R) + worthOf (rowPairs z L W A) := by
  induction R generalizing A with
  | nil => cases A; exacts [⟨[], rfl, rfl, nofun, (add_zero _).symm⟩, nomatch e]
  | cons x R ih =>
    obtain _ | ⟨⟨_, y⟩, A⟩ := A; · cases e
    obtain ⟨rfl, e'⟩ := List.cons.inj e; rw [List.forall_mem_cons] at a b
    obtain ⟨new, d, f, g, k⟩ := ih e' a.2 b.2
    refine ⟨(x.1, x.2 ++ y) :: new, by simp [d], by simp [← f], List.forall_mem_cons.2 ⟨List.forall_mem_append.2 ⟨a.1, b.1⟩, g⟩, ?_⟩
    intro; have := k; simp only [worthOf, rowPairs, List.flatMap_cons, List.map_append, List.sum_append] at this ⊢; rw [this]; ring
/-- What the last move leaves of an oracle's summands, in terms of the new weights, which z has. -/
theorem owed_onRows [Decoding] {k : Kept.V} {x : List ((ℕ × Summand.V) × Reduced.V)} {w : Values} (rows : OnRows z (k, x.map (·.1))) (left : ∀ y ∈ x, LeftOf r y.1.2 y.2)
    (pos : stackPlaces z ≠ 0) (run : ∀ card < c, ∀ j < stackPlaces z, z.onRun card j = eqAtV (coinsAt r (r.length - log2 c) c) card * eqAtV (coinsAt r 0 (stackPlaces z)) j)
    (hw : ∀ row < c * k.rows, w [row] = (x.map fun y => ∑ j ∈ range (Arr.size.V y.2.weights[1]!),
      (if row = y.1.1 + j then 1 else 0) * Reduced.coef.V y.2 0 * Reduced.eq.V y.2 1 j).sum) :
    ∑ card ∈ range c, ∑ row ∈ range k.rows, w [k.rows * card + row] * z.rowValue (k.first + c * row + card) =
      (x.map fun y => y.2.owed y.1.2 fun _ => onRow (Stacked.onRuns z z.oracle.value z.onLimb z.onWord k) y.1).sum := by
  trans ∑ i ∈ range (c * k.rows), w [i] * z.rowValue (Stacked.rowOf k.first k.rows i)
  · rw [KL.sum_range_mul]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ m => by rw [Stacked.rowOf, (cut_up (mem_range.1 m)).1, (cut_up (mem_range.1 m)).2]
  rw [sum_congr rfl fun i m => by rw [hw i (mem_range.1 m), ← List.sum_map_mul_right], sum_listed]
  refine congrArg _ (List.map_congr_left fun y m => ?_)
  obtain ⟨n, room, rowed⟩ := rows _ (List.mem_map_of_mem m); obtain ⟨a, ⟨_, b⟩, -, e⟩ := owed_rowed rowed pos (left y m)
  simp only [onRow, e, Arr.size.V, b.shape, List.prod_singleton, sum_mul]
  refine sum_comm.trans (sum_congr rfl fun j u => ?_)
  simp only [mul_assoc]; rw [sum_tied ((Nat.add_lt_add_left (mem_range.1 u) _).trans_le room), rowValue_eq]
  exact congrArg _ (congrArg _ (sum_congr rfl fun card u => sum_congr rfl fun p v => by rw [run _ (mem_range.1 u) _ (mem_range.1 v), a.eq _ (mem_range.1 u), mul_assoc]; rfl))
theorem no_parts {T : List (Kept.V × Summands)} (e : (T.map (·.2)).flatten.isEmpty) :
    (∀ x ∈ T, OnRows z x) ∧ ∀ [Decoding], worthOf (rowPairs z L W T) = worthOf (tilePairs z L W T) := by
  replace e x (m : x ∈ T) : x.2 = [] := List.flatten_eq_nil_iff.1 (List.isEmpty_iff.1 e) _ (List.mem_map_of_mem m)
  exact ⟨fun x m => by simp [OnRows, e x m], congrArg _ (List.flatMap_congr fun x m => by simp [e x m])⟩
theorem least_le {ss least} : least ≤ roundsOf ss least := by rw [roundsOf, List.foldl_max]; exact le_max_left ..
def foldWeights (z : Stack.V) (x : (ℕ → F) × Reduced.V) : ArrV := ⟨[c, 2, stackPlaces z], onFirst fun card => onFirst fun f => onFirst fun j =>
  onNone (Reduced.coef.V x.2 0 * Reduced.eq.V x.2 0 card * x.1 f * z.onRun card j)⟩
theorem last_value [Decoding] {old : List ArrV} {new} : let P := old.map fun w => (Summand.dense.V w 1, foldPlaces z (L [·]) (W [·]))
    valueAll (old.map (Summand.dense.V · 1) ++ (new.map (·.2)).flatten.map (·.2)) (operandsOf (P ++ rowPairs z L W new)) = worthOf P + worthOf (rowPairs z L W new) := by
  intro P; have := value_pairs (P := P ++ rowPairs z L W new)
  rwa [List.map_append, rowPairs_fst, List.map_map, List.map_append, List.sum_append] at this
/-- The first move's results, by summand. -/
theorem parted_first {E : List Claiming} {old : List (ℕ → F)} {b n left} (moved : Moved (old.map (fun _ => byLimbs z n (overColumns.V c b z.limbs z.onLimb)) ++
    E.flatMap (·.columns.map (byLimbs z n ·.1))) r left) : ∃ (fold : List (_ × Reduced.V)) (q : List (Claiming × List (_ × Reduced.V))),
    old = fold.map (·.1) ∧ E = q.map (·.1) ∧ left = fold.map (·.2) ++ (q.map (·.2.map (·.2))).flatten ∧
    (∀ x ∈ fold, OnAxis r x.2 0 (r.length - log2 c) c ∧ OnAxis r x.2 1 0 (Arr.size.V b) ∧ OnAxis r x.2 2 (if z.limbs = 1 then 0 else n) z.limbs ∧ x.2.points.length = 3) ∧
    ∀ x ∈ q, x.1.columns = x.2.map (·.1) ∧ ∀ y ∈ x.2, LeftOf r (byLimbs z n y.1.1) y.2 := by
  obtain ⟨fold, more, e, rfl, a, d⟩ := paired moved.left
  obtain ⟨q, f, rfl, g⟩ := byParts (l := E.map fun x => (x, x.columns)) (by simpa only [List.map_map, List.flatMap_def, Function.comp_def] using d)
  rw [byLimbs_columns] at a
  refine ⟨fold, q, e, by simpa [Function.comp_def] using congrArg (·.map (·.1)) f, rfl, fun x m => axes_of rfl rfl rfl (a x m).1 (a x m).2.1,
    fun x m => ⟨?_, fun y k => ⟨(g x m y k).1, (g x m y k).2.1⟩⟩⟩
  obtain ⟨_, -, e⟩ := List.mem_map.1 (f ▸ List.mem_map_of_mem m); cases Prod.mk.inj e; simp_all
end Readable.Direct
