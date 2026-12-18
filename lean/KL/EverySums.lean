-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EverySums.lean: the values of a piece's sums, whatever the tables hold. -/
import KL.EveryRules
import KL.EveryTilesOk
namespace KL.Every.Device
open Finset Function Spec Ints
open Nemotron hiding cell
open Llama (pA cA)
open Ten (Dims gA hA)
set_option linter.unusedSectionVars false
variable {D : Device} {Z : Site} {W : World} {e : Env} {i k u j : ℕ} {K : ℕ} {pieces : List Piece} {q : Piece} {x : Ex} {F : ℕ → ℤ}
/-- The row of the request at a piece's entry and span. -/
def rowAt (Z : Site) (q : Piece) (e : Env) : ℕ := 32 * (Z.spans * (q.chunks (e q.entry)).1 + e Z.row) + e pos
/-- The last key of that row in the entry's chunk of keys. -/
def lastAt (Z : Site) (q : Piece) (e : Env) : ℕ := upTo (32 * Z.spans) (rowAt Z q e) (q.chunks (e q.entry)).2
/-- The key j of the tile u, and its number in the chunk. -/
def onKey (Z : Site) (q : Piece) (e : Env) (u j : ℕ) : Env := update (update e (Z.tile q.own) u) Axis.key j
def keyAt (Z : Site) (q : Piece) (u j : ℕ) : ℕ := 32 * (Z.spot q.own u).2 + j
theorem onKey_ok (he : Ok e) (hu : u ≤ (Z.tile q.own).top) (hj : j < 32) : Ok (onKey Z q e u j) := (he.update hu).update (Nat.le_of_lt_succ hj)
theorem vals_onKey [Dims] : vals (onKey Z q e u j) (tiled Z q) = [e Z.B.card, e Z.B.slot, e q.entry, u, e pos, e gA, e hA, j] := by simp [onKey]
variable (C : Z.Cover K pieces) (m : q ∈ pieces) (hW : Based (Z.data pieces) W) (he : Ok e)
include C m he
theorem sizes : e Z.row < Z.spans ∧ e pos < 32 ∧ e Axis.key < 32 ∧ (q.chunks (e q.entry)).1 < Z.chunks ∧ if q.own then (q.chunks (e q.entry)).2 = (q.chunks (e q.entry)).1 else (q.chunks (e q.entry)).2 < (q.chunks (e q.entry)).1 := by
  have a := C.entry q m; have := C.ok.sizes; have := he Z.row; have := Site.entry_top a.1; have := he q.entry
  exact ⟨by omega, Nat.lt_succ_of_le (he pos), Nat.lt_succ_of_le (he Axis.key), (a.2.2 _ (by omega)).imp_right And.left⟩
theorem lastAt_eq : lastAt Z q e = if q.own then 32 * e Z.row + e pos else 32 * Z.spans - 1 := by
  obtain ⟨a, b, -, -, c⟩ := sizes C m he
  unfold lastAt upTo rowAt
  split_ifs at c ⊢
  · rw [c, mul_assoc]; omega
  · have := Nat.mul_le_mul_left Z.spans (Nat.succ_le_of_lt c); rw [Nat.mul_succ] at this; rw [mul_assoc]; omega
theorem lastAt_le : lastAt Z q e < 32 * Z.spans ∧ 32 * Z.spans * (q.chunks (e q.entry)).2 + lastAt Z q e ≤ rowAt Z q e := by
  obtain ⟨a, b, -, -, c⟩ := sizes C m he
  rw [lastAt_eq C m he, rowAt, mul_assoc]
  split_ifs at c ⊢
  · rw [c]; omega
  · have := Nat.mul_le_mul_left Z.spans (Nat.succ_le_of_lt c); rw [Nat.mul_succ] at this; omega
/-- Each key of the row has a tile. -/
theorem key_onto {r} (hr : r ≤ lastAt Z q e) : ∃ u ≤ (Z.tile q.own).top, (Z.spot q.own u).1 = e Z.row ∧ keyAt Z q u (r % 32) = r := by
  obtain ⟨a, b, -⟩ := sizes C m he
  rw [lastAt_eq C m he] at hr
  obtain ⟨c, d⟩ := Site.spot_tileOf (own := q.own) (k := r / 32) C.ok a (by unfold Site.seen; split_ifs at * <;> omega)
  exact ⟨_, c, by rw [d], by rw [keyAt, d]; exact Nat.div_add_mod ..⟩
include hW
theorem val_toRows : (toRows Z q x).val W e = x.val W (update e Z.B.span (Z.spans * (q.chunks (e q.entry)).1 + e Z.row)) := (Site.reads C hW m).toRows C m he
theorem val_ofKeys [Dims] (key) : (ofKeys Z i q key).val W e = W ⟨.cell, i, key⟩ [e Z.B.card, e Z.B.slot, 32 * Z.spans * (q.chunks (e q.entry)).2 + (32 * e Z.column + e Axis.key), e hA, e pA, e cA] := by
  rw [ofKeys, (Site.reads C hW m).toColumns C m he]; simp [earlier, mul_add, mul_assoc, add_assoc]
theorem val_under : (Ex.sum Z.row (Z.inRow q.own * x)).val W e = x.val W (update e Z.row (Z.spot q.own (e (Z.tile q.own))).1) := by
  have a := Site.spot_le C.ok (he (Z.tile q.own)); have := C.ok.sizes
  rw [Ex.val_sum, sum_congr rfl fun s n => by rw [Ex.val_mul, (Site.reads C hW m).inRow _ (he.update (Nat.le_of_lt_succ (mem_range.1 n)))]]
  simp only [update_self, update_other (show (Z.tile q.own).name ≠ Z.row.name by simp), ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]
  exact if_pos (by omega)
theorem val_score [Dims] : let s := Z.spot q.own (e (Z.tile q.own)); (D.score Z i q).val W e = D.boost * ∑ p ∈ range 2, ∑ c ∈ range 64,
    W ⟨.cell, i, "q"⟩ [e Z.B.card, e Z.B.slot, rowAt Z q (update e Z.row s.1), e gA, e hA, p, c] * W ⟨.cell, i, "k"⟩ [e Z.B.card, e Z.B.slot, 32 * Z.spans * (q.chunks (e q.entry)).2 + keyAt Z q (e (Z.tile q.own)) (e Axis.key), e hA, p, c] := by
  intro s
  have a := Site.spot_le C.ok (he (Z.tile q.own)); have := C.ok.sizes
  simp only [score, Ex.val_mul, Ex.val_num, Ex.sums_cons, Ex.sums_nil, Ex.val_sum]
  congr 1
  have f (r) (hr : r ∈ range (Z.row.top + 1)) (c) (hc : c ∈ range (Z.column.top + 1)) (p) (hp : p ∈ range (pA.top + 1)) (d) (hd : d ∈ range (cA.top + 1)) :=
    (((he.update (Nat.le_of_lt_succ (mem_range.1 hr))).update (Nat.le_of_lt_succ (mem_range.1 hc))).update (Nat.le_of_lt_succ (mem_range.1 hp))).update (Nat.le_of_lt_succ (mem_range.1 hd))
  rw [sum_congr rfl fun r hr => sum_congr rfl fun c hc => sum_congr rfl fun p hp => sum_congr rfl fun d hd => by
    rw [(Site.reads C hW m).both _ (f r hr c hc p hp d hd), val_toRows C m hW (f r hr c hc p hp d hd), val_ofKeys C m hW (f r hr c hc p hp d hd)]]
  rw [sum_eq_single s.1 (fun r _ n => by simp [s, Prod.ext_iff, n.symm]) (by simp only [mem_range, s]; omega), sum_eq_single s.2 (fun r _ n => by simp [s, Prod.ext_iff, n.symm]) (by simp only [mem_range, s]; omega)]
  simp [s, rowAt, keyAt, row]
theorem val_later (own : q.own) : let s := Z.spot q.own (e (Z.tile q.own)); Z.later.val W e = if keyAt Z q (e (Z.tile q.own)) (e Axis.key) ≤ lastAt Z q (update e Z.row s.1) then 0 else 1 := by
  intro s
  have a := Site.spot_le C.ok (he (Z.tile q.own)); have := C.ok.sizes; have := sizes C m he
  rw [(Site.reads C hW m).later _ he, lastAt_eq C m (he.update (by simp only [s]; omega))]
  simp only [s, keyAt, own, Site.spot, Site.seen, if_true, update_self, update_other (show pos.name ≠ Z.row.name by simp)] at *
  split_ifs <;> omega
/-- x at the keys of the row is F, and 0 at later ones. -/
def Sees (Z : Site) (q : Piece) (e : Env) (x : ℕ → ℕ → ℤ) (F : ℕ → ℤ) : Prop :=
  ∀ u ≤ (Z.tile q.own).top, (Z.spot q.own u).1 = e Z.row → ∀ j < 32, x u j = if keyAt Z q u j ≤ lastAt Z q e then F (keyAt Z q u j) else 0
theorem val_count (H : Sees Z q e (fun u j => x.val W (onKey Z q e u j)) F) : (count Z q x).val W e = ∑ r ∈ range (lastAt Z q e + 1), F r := by
  obtain ⟨a, b, -⟩ := sizes C m he
  rw [← Site.sum_keys C.ok a b (lastAt_eq C m he) H]
  simp only [count, Ex.sums_cons, Ex.sums_nil, Ex.val_sum]
  refine sum_congr rfl fun u n => ?_
  rw [sum_congr rfl fun j n' => by rw [← onKey, Ex.val_mul, (Site.reads C hW m).inRow _ (onKey_ok he (Nat.le_of_lt_succ (mem_range.1 n)) (mem_range.1 n'))]]
  split_ifs with c <;> simp [onKey, c]
theorem val_seen (H : Sees Z q e (fun u j => x.val W (onKey Z q (update e Z.column (Z.spot q.own u).2) u j)) F) :
    ((Z.both q.own * x).sums [Z.tile q.own, Z.column, Axis.key]).val W e = ∑ r ∈ range (lastAt Z q e + 1), F r := by
  obtain ⟨a, b, -⟩ := sizes C m he
  rw [← Site.sum_keys C.ok a b (lastAt_eq C m he) H]
  simp only [Ex.sums_cons, Ex.sums_nil, Ex.val_sum]
  refine sum_congr rfl fun u n => ?_
  have n := Nat.le_of_lt_succ (mem_range.1 n); have a := Site.spot_le C.ok n; have := C.ok.sizes
  rw [sum_congr rfl fun c n' => sum_congr rfl fun j n'' => by
    rw [Ex.val_mul, (Site.reads C hW m).both _ (((he.update n).update (Nat.le_of_lt_succ (mem_range.1 n'))).update (Nat.le_of_lt_succ (mem_range.1 n'')))],
    sum_eq_single (Z.spot q.own u).2 (fun r _ n => by simp [Prod.ext_iff, n.symm]) (by simp only [mem_range]; omega), update_comm (fun z => by simpa using congrArg Var.name z)]
  split_ifs with c <;> simp [onKey, c, Prod.ext_iff]
theorem val_total [Dims] (H : Sees Z q e (fun u j => (onTile Z i k q "piece/P").val W (onKey Z q e u j)) F) : (total Z i k q).val W e = ∑ r ∈ range (lastAt Z q e + 1), F r :=
  val_count C m hW he H
theorem val_mix [Dims] (H : Sees Z q e (fun u j => (onTile Z i k q "piece/P").val W (onKey Z q e u j)) F) : (mix Z i k q).val W e =
    ∑ r ∈ range (lastAt Z q e + 1), F r * W ⟨.cell, i, "v"⟩ [e Z.B.card, e Z.B.slot, 32 * Z.spans * (q.chunks (e q.entry)).2 + r, e hA, e pA, e cA] := by
  refine .trans (by simp [mix, mul_assoc]) (val_seen (x := onTile Z i k q "piece/P" * ofKeys Z i q "v") C m hW he fun u hu s j hj => ?_)
  have a := Site.spot_le C.ok hu; have := C.ok.sizes; have H := H u hu s j hj
  simp only [onTile, val_held, vals_onKey] at H
  simp only [Ex.val_mul, val_ofKeys C m hW (onKey_ok (he.update (v := Z.column) (i := (Z.spot q.own u).2) (by omega)) hu hj), onTile, val_held, vals_onKey]
  simp [onKey, H, keyAt]
end KL.Every.Device
