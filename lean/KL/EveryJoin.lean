-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryJoin.lean: the output of attention by chunks is forced. -/
import KL.EveryOver
import KL.EveryJoinMath
namespace KL.Every.Device
open Finset Function Spec Ints
open Nemotron hiding cell
open Llama (pA cA)
open Ten (Dims gA hA)
open Ten (Soft Join)
variable {D : Device} {Z : Site} {W : World} {e : Env} {a s t i k u : ℕ} {pieces : List Piece} {q : Piece} {scale : Ex} {J : Join}
theorem soft_ok (ok : D.ok) : ({ D.soft with m := 0, rest := 0 } : Soft).ok := curve_ok ok true
theorem octave_le (ok : D.ok) : D.soft.octave ≤ 2 ^ 41 := by
  have o := (of_decide_eq_true (soft_ok ok)).1
  rcases u : D.soft.cells with _ | c <;> simp only [u, Soft.shaped, Soft.octave, Option.elim] at o ⊢; · norm_num
  exact two_pow_le (by have := (of_decide_eq_true o).1; omega)
theorem count_add {n} {x y : Ex} : (count Z q (pow2 n * x + y)).val W e = 2 ^ n * (count Z q x).val W e + (count Z q y).val W e := by
  simp only [count, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul, Ex.val_add, val_pow2, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
theorem _root_.KL.Every.Rows.enter [Dims] {S V b} (ok : Z.ok) (he : Here Z.B a s t e) (R : Rows W b i a s t (e gA) (e hA) S V) (hc : (q.chunks u).1 = t / (32 * Z.spans)) : let E := Z.enter q e u
    Rows W b i (E Z.B.card) (E Z.B.slot) (rowAt Z q E) (E gA) (E hA) S V := by
  dsimp only; rw [Site.enter_row ok he hc]
  simpa [show Z.enter q e u Z.B.card = a by simp [Site.enter, he.card], show Z.enter q e u Z.B.slot = s by simp [Site.enter, he.slot], show Z.enter q e u gA = e gA by simp [Site.enter],
    show Z.enter q e u hA = e hA by simp [Site.enter]] using R
theorem since_shift (n K t : ℕ) : let f := K * (t / n / K); n * f ≤ t ∧ (t - n * f) / n = t / n % K ∧ (∀ j, upTo n t (f + j) = upTo n (t - n * f) j) ∧ ∀ j r, n * (f + j) + r = n * f + (n * j + r) := by
  intro f
  have := Nat.div_add_mod (t / n) K
  exact ⟨(Nat.mul_le_mul_left n (Nat.mul_div_le ..)).trans (Nat.mul_div_le ..), by rw [Nat.sub_mul_div]; omega, fun j => by rw [upTo, upTo, mul_add, Nat.sub_sub], fun j r => by ring⟩
variable (ok : D.ok) (C : Z.Cover D.run pieces) (hW : Based (Z.data pieces) W)
include ok C hW
theorem pair_at [Dims] (m : q ∈ pieces) (h : (D.laid Z i k q).Hold W) (he : Here Z.B a s t e) {S V} (R : Rows W D.boost i a s t (e gA) (e hA) S V) (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans))
    {ρ} (hρ : (D.level Z i k q).val W (Z.enter q e u) = ρ ∧ |ρ| ≤ 2 ^ 64) : let n := 32 * Z.spans; let j := (q.chunks u).2; let l := upTo n t j; let gap r := ρ - S (n * j + r); let E := Z.enter q e u
    (∀ r ≤ l, 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32 ∧ (D.join.isSome → 0 ≤ D.soft.weight (gap r))) ∧ (count Z q (D.marked Z i k q)).val W E = ∑ r ∈ range (l + 1), (if gap r = 0 then 1 else 0) ∧
      (D.join.isSome → (count Z q (D.close Z i k q)).val W E = ∑ r ∈ range (l + 1), if gap r ≤ D.soft.octave then 1 else 0) ∧
      (total Z i k q).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) ∧ (mix Z i k q).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) := by
  simpa only [Site.enter_row C.ok he hc, show Z.enter q e u q.entry = u by simp [Site.enter], show Z.enter q e u pA = e pA by simp [Site.enter], show Z.enter q e u cA = e cA by simp [Site.enter]] using
    pair_forced ok C m hW h (Site.enter_here C.ok he hu).ok (R.enter C.ok he hc) hρ
/-- **A segment's words are forced** under the row's top T. -/
theorem join_forced [Dims] (hJ : D.join = some J) (m : q ∈ pieces) (h : (D.laid Z i k q).Hold W) (h' : (D.joining Z i k q J).Hold W) (he : Here Z.B a s t e) {S V} (R : Rows W D.boost i a s t (e gA) (e hA) S V)
    {T} (hT : W ⟨.cell, i, "row_top"⟩ [a, s, t, e gA, e hA] = T ∧ |T| ≤ 2 ^ 61) (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans)) :
    let n := 32 * Z.spans; let j := (q.chunks u).2; let l := upTo n t j; let E := Z.enter q e u
    ∃ d : ℕ, let gap r := T - d * D.soft.octave - S (n * j + r)
      (∀ r ≤ l, 0 ≤ gap r ∧ (gap r = 0 → d = 0) ∧ 0 ≤ D.soft.weight (gap r) ∧ D.soft.weight (gap r) ≤ 2 ^ 32) ∧ (∃ r ≤ l, gap r ≤ D.soft.octave) ∧
      (D.atTop Z i k q J).val W E = ∑ r ∈ range (l + 1), (if T - S (n * j + r) = 0 then 1 else 0) ∧ (share Z i k q J * onLine Z i k q "piece/total").val W E = J.weight d * ∑ r ∈ range (l + 1), D.soft.weight (gap r) * 1 ∧
      (share Z i k q J * held (i.pair k) "piece/mix" (lined Z q [pA, cA])).val W E = J.weight d * ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) := by
  dsimp only
  have o := ((of_decide_eq_true ok).2 J hJ).1; have H := Site.enter_here C.ok he hu; have oc := octave_le ok; have op := octave_pos D.soft
  have sp := C.ok.2.2.2; have n0 : 0 < 32 * Z.spans ∧ 32 * Z.spans ≤ 2 ^ 13 := by omega
  have jl : (q.chunks u).2 ≤ t / (32 * Z.spans) := by have := ((C.entry q m).2.2 u hu).2.1; split_ifs at this <;> omega
  have ll := (upTo_is n0.1 jl).1 le_rfl
  have b := (h' _ H.ok).bitsOf (.head _); have z : Zero _ W _ := (h' _ H.ok).zero
  simp only [joining, zero_cons] at z
  have n1 : 0 < J.weights.length := Nat.pos_of_ne_zero fun v => (two_pow_pos J.live).ne (by rw [← o.2.2.2.1, Join.weight, List.getD_eq_default _ _ v.le])
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, -⟩ := z
  have top := Site.val_toRows C hW he m hu hc (x := held i "row_top" (words Z i).ixs)
  rw [Ex.val_sub, count_add] at z1; rw [Ex.val_sub, Ex.val_sub, top] at z5
  values [atTop, val_oneOf] at z1 z2 z3 z4 z5
  obtain ⟨d, d1, d2, d3, d4⟩ := words_level rfl b (by omega) (by omega) z3 z4
  have : (d : ℤ) ≤ 2 ^ 21 := by have := Nat.pow_le_pow_right two_pos o.2.2.1; omega
  have dd : |D.soft.octave * d| ≤ 2 ^ 41 * 2 ^ 21 := abs_mul_le (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have ht : W ⟨.cell, i, "row_top"⟩ (vals (Z.enter q e u) (words Z i).ixs) = T := by rw [words, heads, ixs_cell, H.tok]; simpa [Site.enter] using hT.1
  rw [d2, ht] at z5; have := abs_le.1 dd; have := abs_le.1 hT.2
  have lv : (D.level Z i k q).val W (Z.enter q e u) = T - d * D.soft.octave := by rw [level, hJ, mul_comm]; exact eq_of_small z5 (hW.small ..) (by rw [abs_le]; omega)
  have P := pair_at ok C hW m h he R hu hc ⟨lv, by rw [mul_comm, abs_le]; omega⟩
  simp only [hJ, Option.isSome_some, forall_const] at P
  obtain ⟨p1, p2, p3, p4, p5⟩ := P
  simp only [atTop]; clear hc h' top
  generalize (q.chunks u).2 = j at *; generalize 32 * Z.spans = n at *; generalize upTo n t j = l at *
  have k0 : 0 < n.size ∧ n.size ≤ 20 ∧ (l : ℤ) + 1 < 2 ^ n.size := ⟨Nat.size_pos.2 n0.1, Nat.size_le.2 (by omega), by have := n.lt_size_self; exact_mod_cast (show l + 1 < 2 ^ n.size by omega)⟩
  have f1 := sum_flags (fun r => T - d * D.soft.octave - S (n * j + r) = 0) (l + 1); have f2 := sum_flags (fun r => T - d * D.soft.octave - S (n * j + r) ≤ D.soft.octave) (l + 1)
  rw [p2, p3] at z1
  obtain ⟨c1, c2, c3⟩ := words_count b le_rfl ⟨k0.1, k0.2.1⟩ ⟨f1.1, by push_cast at f1; omega⟩ ⟨f2.1, by push_cast at f2; omega⟩ z1 z2
  have hit (r) (y : r ≤ l) (x : T - d * D.soft.octave - S (n * j + r) = 0) : d = 0 := d4 (c3 fun v => by
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> simp).1 v r (mem_range.2 (by omega)); simp [x] at this)
  obtain ⟨r, hr, near⟩ := exists_of_sum_ne c2
  have s1 := (abs_sum_le (n := l + 1) fun r y => (p1 r (by omega)).2.1).trans (show _ ≤ 2 ^ 126 by omega)
  have s2 := (abs_sum_le (n := l + 1) fun r y => abs_mul_le (p1 r (by omega)).2.1 ((R.value (n * j + r) (by omega) _ (Nat.lt_succ_of_le (he.ok pA)) _ (Nat.lt_succ_of_le (he.ok cA))).2)).trans (show _ ≤ 2 ^ 126 by omega)
  rw [Ex.val_sub, p4] at z6; rw [Ex.val_sub, p5] at z7
  refine ⟨d, fun r y => ⟨(p1 r y).1, hit r y, (p1 r y).2.2, (le_abs_self _).trans (p1 r y).2.1⟩, ⟨r, by omega, by simpa using near⟩, ?_, ?_, ?_⟩
  · refine (Cell.val_number ..).trans (c1.trans (sum_congr rfl fun r y => if_congr ⟨fun x => ?_, fun x => ?_⟩ rfl rfl))
    · rw [hit r (Nat.le_of_lt_succ (mem_range.1 y)) x] at x; simpa using x
    · have := (p1 r (Nat.le_of_lt_succ (mem_range.1 y))).1; have := mul_nonneg (Int.natCast_nonneg d) op.le; omega
  · rw [Ex.val_mul, eq_of_small z6 (hW.small ..) s1, ← d3]; values [share, mul_one]
  · rw [Ex.val_mul, eq_of_small z7 (hW.small ..) s2, ← d3]; values [share]
/-- **The row's sum sums its run.** -/
theorem joined_at [Dims] (hJ : D.join = some J) (h : ∀ p ∈ pieces.zipIdx, (D.laid Z i p.2 p.1).Hold W ∧ (D.joining Z i p.2 p.1 J).Hold W) (he : Here Z.B a s t e) {S V} (R : Rows W D.boost i a s t (e gA) (e hA) S V)
    {T} (hT : W ⟨.cell, i, "row_top"⟩ [a, s, t, e gA, e hA] = T ∧ |T| ≤ 2 ^ 61) (one : Z.first = false) (seen : Z.skip ≤ t / (32 * Z.spans) ∧ t / (32 * Z.spans) < Z.stop) {x} (hx : 0 ≤ x ∧ x ≤ 2 ^ 20) (y : prime ∣ (gathered Z pieces fun k q => D.atTop Z i k q J).val W e - 1 - x) :
    let n := 32 * Z.spans; let o := n * D.opening n t; let sum := joined D.soft J n (t - o) (S <| o + ·); let whole := sum fun _ => 1; let mixed := sum (fun r => V (o + r) (e pA) (e cA))
    (gathered Z pieces fun k q => share Z i k q J * onLine Z i k q "piece/total").val W e = whole ∧ (gathered Z pieces fun k q => share Z i k q J * held (i.pair k) "piece/mix" (lined Z q [pA, cA])).val W e = mixed ∧
      ((0 ≤ whole ∧ whole ≤ 2 ^ 75) ∧ |mixed| ≤ whole * 2 ^ 15) ∧ (D.factor Z).val W e = if t - o < n then 2 ^ J.finer else 1 := by
  dsimp only [opening]
  have oj := ((of_decide_eq_true ok).2 J hJ).1; have pl := Site.place C.ok he; have sp := C.ok.2.2.2
  have n0 : 0 < 32 * Z.spans ∧ 32 * Z.spans ≤ 2 ^ 13 ∧ t / (32 * Z.spans) < 256 := by omega
  have fst {p} (m : p ∈ pieces.zipIdx) : p.1 ∈ pieces := List.fst_mem_of_mem_zipIdx m
  have P (p) (m : p ∈ pieces.zipIdx) (u) (hu : u < p.1.count) (hc) := join_forced ok C hW hJ (fst m) (h p m).1 (h p m).2 he R hT hu hc
  have each (j) (hj : j ≤ t / (32 * Z.spans) % D.run) := C.onto _ pl.2.2.2.1 (D.run * (t / (32 * Z.spans) / D.run) + j) (by have := Nat.div_add_mod (t / (32 * Z.spans)) D.run; omega) (Nat.le_add_right ..) seen
  have sums {f F} (h) := (Site.val_over C hW he (f := f) (F := F) h).trans (if_pos seen)
  have fr (p) (m : p ∈ pieces.zipIdx) (u) (hu : u < p.1.count) (hc : (p.1.chunks u).1 = t / (32 * Z.spans)) := hc ▸ ((C.entry _ (fst m)).2.2 u hu).2.2
  obtain ⟨p0, m0, -⟩ := each 0 (Nat.zero_le _)
  have co := (Site.reads C hW (fst m0)).coarser _ oj.2.1 e he.ok one
  simp only [(C.entry _ (fst m0)).2.1.1, pl.2.2.1, seen.1.not_gt, false_or] at co
  obtain ⟨lo, dv, up, sh⟩ := since_shift (32 * Z.spans) D.run t
  have hv (k) (m : k ≤ t) := (R.value k m _ (Nat.lt_succ_of_le (he.ok pA)) _ (Nat.lt_succ_of_le (he.ok cA))).2
  simp only [factor, hJ, Option.elim, co]
  rw [← dv] at each sums ⊢
  have : t < 2 ^ 21 := by have := (Nat.div_lt_iff_lt_mul n0.1).1 n0.2.2; omega
  have tl : (t - 32 * Z.spans * (D.run * (t / (32 * Z.spans) / D.run))) / (32 * Z.spans) < 256 := (Nat.div_le_div_right (Nat.sub_le ..)).trans_lt n0.2.2
  clear co pl sp h R he dv seen
  generalize D.run * (t / (32 * Z.spans) / D.run) = f at *; generalize 32 * Z.spans = n at *
  obtain ⟨τ, rfl⟩ := Nat.exists_eq_add_of_le lo
  simp only [Nat.add_sub_cancel_left] at *
  rw [sums (F := fun j => ∑ r ∈ range (upTo n (n * f + τ) j + 1), if T - S (n * j + r) = 0 then 1 else 0) fun p m u a b => by obtain ⟨d, x⟩ := P p m u a b; exact x.2.2.1] at y
  simp only [up, sh] at y
  rw [sum_chunks n0.1 fun r => if T - S (n * f + r) = 0 then 1 else 0] at y
  have fl := sum_flags (fun r => T - S (n * f + r) = 0) (τ + 1)
  obtain ⟨j, hj, hj'⟩ := exists_of_sum_ne (f := fun r => if T - S (n * f + r) = 0 then 1 else 0) (n := τ + 1) (by have := zero_of_le y (by omega) (by omega); omega)
  have top : largest (S <| n * f + ·) τ = T := largest_eq (fun k m => by
    have c := chunk_of n0.1 m; obtain ⟨p, m, u, hu, hc⟩ := each _ c.1; obtain ⟨d, x, -⟩ := P p m u hu (by rw [hc])
    have := (x (k % n) (by rw [hc, up]; exact c.2)).1; have := mul_nonneg (Int.natCast_nonneg d) (octave_pos D.soft).le
    simp only [hc, sh, Nat.div_add_mod] at *; omega) ⟨j, by omega, by omega⟩
  have Q (p) (m : p ∈ pieces.zipIdx) (u) (hu : u < p.1.count) (hc) (j) (hj : (p.1.chunks u).2 = f + j) := (P p m u hu hc).elim fun d x => by
    simp only [hj, up, sh] at x
    exact drop_eq top (fun k y => (x.1 k y).1) x.2.1 (fun k y => (x.1 k y).2.1) ▸ top ▸ And.intro x.1 x.2.2.2
  refine ⟨?_, ?_, joined_small ⟨n0.1, n0.2.1, tl⟩ (fun e => (weight_le oj.2.2.2.2.2 e).imp_right (·.trans (two_pow_le oj.1))) (fun j hj k hk => ?_) fun k m => hv _ (by omega), by simp [n0.1.ne']⟩
  · rw [sums (F := fun j => J.weight (drop D.soft n τ (S <| n * f + ·) (j - f)) * part D.soft n τ (S <| n * f + ·) (fun _ => 1) (j - f)) fun p m u a b => (Q p m u a b _ (Nat.add_sub_cancel' (fr p m u a b)).symm).2.1]
    simp only [Nat.add_sub_cancel_left, joined]
  · rw [sums (F := fun j => J.weight (drop D.soft n τ (S <| n * f + ·) (j - f)) * part D.soft n τ (S <| n * f + ·) (fun r => V (n * f + r) (e pA) (e cA)) (j - f)) fun p m u a b => (Q p m u a b _ (Nat.add_sub_cancel' (fr p m u a b)).symm).2.2]
    simp only [Nat.add_sub_cancel_left, joined]
  · obtain ⟨p, m, u, hu, hc⟩ := each j hj; exact ((Q p m u hu (by rw [hc]) j (by rw [hc])).1 k hk).2.2
/-- A piece without a join, under the row's top T. -/
theorem plain_at [Dims] (hJ : D.join = none) (m : q ∈ pieces) (h : (D.laid Z i k q).Hold W) (he : Here Z.B a s t e) {S V} (R : Rows W D.boost i a s t (e gA) (e hA) S V)
    {T} (hT : W ⟨.cell, i, "row_top"⟩ [a, s, t, e gA, e hA] = T ∧ |T| ≤ 2 ^ 61) (hu : u < q.count) (hc : (q.chunks u).1 = t / (32 * Z.spans)) :
    let n := 32 * Z.spans; let j := (q.chunks u).2; let l := upTo n t j; let gap r := T - S (n * j + r); let E := Z.enter q e u
    (∀ r ≤ l, 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32) ∧ (count Z q (D.marked Z i k q)).val W E = ∑ r ∈ range (l + 1), (if gap r = 0 then 1 else 0) ∧
      (total Z i k q).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) ∧ (mix Z i k q).val W E = ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) :=
  have P := pair_at ok C hW m h he R hu hc (ρ := T) ⟨by
    rw [level, hJ]; refine (Site.val_toRows C hW he m hu hc).trans ?_; rw [val_held, words, heads, ixs_cell, (Site.enter_here C.ok he hu).tok]; simpa [Site.enter] using hT.1, hT.2.trans (by norm_num)⟩
  ⟨fun r y => (P.1 r y).imp_right And.left, P.2.1, P.2.2.2⟩
omit C hW in
theorem attention_forced [Dims] (C : D.Covers Z pieces) (hW : Based (D.data Z pieces) W) (h : (D.attention Z i pieces scale).Hold W) (he : Here Z.B a s t e) {S V}
    (R : Rows W D.boost i a s t (e gA) (e hA) S V) {σ} (hσ : scale.val W e = σ * 2 ^ D.more ∧ |σ| ≤ 2 ^ 60) : let o := D.attend Z.skip (32 * Z.spans) t σ S (V · (e pA) (e cA))
    W ⟨.cell, i, "o/back"⟩ [a, s, t, e gA, e hA, e pA, e cA] + 128 = o ∧ |o| ≤ 2 ^ 15 := by
  dsimp only
  have hL := data_lead hW; have seen := C.seen he; have plus {x k f} := val_plus C hW he (x := x) (k := k) (f := f); replace hW := data_rest hW
  obtain ⟨C, ⟨one, sk⟩, CL, more'⟩ := C
  have o := of_decide_eq_true ok; have so := (of_decide_eq_true (soft_ok ok)).2.2; have pl := Site.place C.ok he; have sp := C.ok.2.2.2
  have h0 := (h e he.ok).of_all (.head _)
  have w := h0.bitsOf (.head _); have y : Zero _ W e := h0.zero
  have ob := abs_le.1 ((Soft.abs_signedOf (h0.bitsOf (.tail _ (.head _)))).trans (Soft.half_le (soft_ok ok) :))
  obtain ⟨r, z⟩ := tab_at ((h e he.ok).of_all (.tail _ (.head _)))
  have rules (p) (m : p ∈ pieces.zipIdx) := h.of_all (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map.2 ⟨p, m, rfl⟩))))
  have first (n : Z.skip ≠ 0) : (D.plain.laid Z.lead i pieces.length .lead).Hold W := h.of_all (.tail _ (.tail _ (List.mem_append_right _ (by simp [leading, n]))))
  simp only [zero_cons] at y
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, -⟩ := y
  rw [Ex.val_sub, Ex.val_sub] at y1; rw [Ex.val_sub, Ex.val_mul, Ex.val_mul] at y2; rw [Ex.val_sub] at y4
  generalize h1 : (D.plus Z pieces _ _ _).val W e = marks at y1; generalize h2 : (D.plus Z pieces _ _ _).val W e = whole at y2; generalize h4 : (D.plus Z pieces _ _ _).val W e = mixed at y4
  rw [plus] at h1 h2 h4
  values [words, heads, rowTop, he.tok, hσ.1] at w r z y1 y2 y3 y4 y5 y6 y7
  have y5 := eq_of_small y5 (hW.small ..) (by rw [abs_le]; omega); have y6 := eq_of_small y6 (hW.small ..) (by rw [abs_le]; omega)
  rw [y6, ← y5]
  have u : |W ⟨.cell, i, "o/value"⟩ [a, s, t, e gA, e hA, e pA, e cA] + 128| ≤ 2 ^ 15 := by rw [abs_le]; omega
  refine (fun x => ⟨x, x ▸ u⟩) ?_
  have tp := w.spell 0 D.soft.top; have := two_pow_le (show D.soft.top ≤ 60 from so.1); have bd : _ ≤ D.soft.bound ∧ D.soft.bound ≤ _ := abs_le.1 so.2.1
  have y7 := eq_of_small y7 (hW.small ..) (by rw [abs_le]; omega)
  generalize hT : spell _ 0 D.soft.top - D.soft.bound = T at y7
  have bT : |T| ≤ 2 ^ 61 := by rw [abs_le]; omega
  have ti := w.spell D.soft.top D.ties; have := two_pow_le o.1.2.1; have sh : 0 < D.soft.shift ∧ D.soft.shift ≤ 60 := so.2.2.2.2.2
  have n0 : 0 < 32 * Z.spans ∧ 32 * Z.spans ≤ 2 ^ 13 ∧ t / (32 * Z.spans) < 256 := by omega
  have hv (k) (m : k ≤ t) := (R.value k m _ (Nat.lt_succ_of_le (he.ok pA)) _ (Nat.lt_succ_of_le (he.ok cA))).2
  have fst {p} (m : p ∈ pieces.zipIdx) : p.1 ∈ pieces := List.fst_mem_of_mem_zipIdx m
  clear h h0 plus tp bd y5 y6 ob hT so
  unfold attend
  split_ifs at h1 h2 h4 ⊢ with ht
  · have n : Z.skip ≠ 0 := by rintro n; simp [n] at ht
    obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 (sk.resolve_right n); have oj := (o.2 J hJ).1
    have none {f} : (gathered Z pieces f).val W e = 0 := (Site.val_over C hW he (F := 0) fun p m u a b => absurd (b ▸ C.inside _ (fst m) u a) (by rw [seen]; omega)).trans (by simp)
    have t0 : t < 32 * Z.lead.spans ∧ 32 * Z.lead.spans ≤ 2 ^ 13 := ⟨mul_assoc 32 _ _ ▸ ht, by have := (CL n).ok.2.2.2; omega⟩
    obtain ⟨g, p1, p2, p4⟩ := plain_at (plain_ok ok) (CL n) (hL n) rfl (.head _) (first n) he R ⟨y7, bT⟩ one_pos (Nat.div_eq_of_lt t0.1).symm
    obtain ⟨p, m, -⟩ := C.onto _ more' _ le_rfl (Nat.mul_div_le ..) ⟨le_rfl, by rwa [Site.stop, one]⟩
    have co := (Site.reads C hW (fst m)).coarser _ oj.2.1 e he.ok one
    rw [(C.entry _ (fst m)).2.1.1, pl.2.2.1, if_pos (.inl ((Nat.div_lt_iff_lt_mul n0.1).2 (mul_comm _ Z.skip ▸ ht)))] at co
    simp only [show (Piece.lead.chunks 0).2 = 0 from rfl, upTo, mul_zero, zero_add, Nat.sub_zero, show min t (32 * Z.lead.spans - 1) = t by omega, show D.plain.soft = D.soft from rfl] at g p1 p2 p4
    simp only [none, p1, p2, p4, zero_add, pow_zero, one_mul, live, hJ, Option.elim] at h1 h2 h4
    simp only [hJ, factor, more, Option.elim, co, inside, Soft.attend, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, mul_zero, zero_add] at y2 y3 z r ⊢
    have f := sum_flags (fun r => T - S r = 0) (t + 1)
    obtain ⟨j, hj, hj'⟩ := exists_of_sum_ne (h1.trans_ne (by have := zero_of_le y1 (by omega) (by omega); omega))
    rw [largest_eq (x := T) (fun k m => by have := g k m; omega) ⟨j, by omega, by omega⟩]
    have w0 (r) (m : r ∈ range (t + 1)) := weight_nonneg ok (hJ ▸ rfl) (g r (Nat.le_of_lt_succ (mem_range.1 m))).1
    have b0 := sum_nonneg w0; have b1 := (le_abs_self _).trans (abs_sum_le (n := t + 1) fun r m => (g r (by omega)).2)
    have b2 : |∑ r ∈ range (t + 1), D.soft.weight (T - S r) * V r (e pA) (e cA)| ≤ _ * 2 ^ 15 := (abs_sum_le_sum_abs ..).trans
      ((sum_le_sum fun r m => abs_mul_le (abs_of_nonneg (w0 r m)).le (hv r (Nat.le_of_lt_succ (mem_range.1 m)))).trans_eq (sum_mul ..).symm)
    generalize ∑ r ∈ range (t + 1), D.soft.weight (T - S r) = A at *; generalize ∑ r ∈ range (t + 1), D.soft.weight (T - S r) * V r (e pA) (e cA) = M at *
    have l : |(2 : ℤ) ^ J.live| ≤ 2 ^ 22 := (abs_of_pos (two_pow_pos _)).trans_le (two_pow_le oj.1)
    have E : |(2 : ℤ) ^ (J.live + J.finer)| ≤ 2 ^ 30 := (abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (by omega))
    rw [eq_of_small y4 (hW.small ..) (h4 ▸ (abs_mul_le l b2).trans (by omega)), mul_comm _ (spell ..), mul_assoc, ← h4, ← mul_assoc (2 ^ J.finer), ← pow_add, add_comm J.finer] at z
    rw [← h2, ← mul_assoc (2 ^ J.finer), ← pow_add, add_comm J.finer] at y2
    rw [averaged w le_rfl r (by omega) D.soft.near_is ((abs_mul_le E (A := 2 ^ 30) (B := 2 ^ 46) (by rw [abs_le]; omega)).trans (by norm_num))
      (.inr ((abs_mul_le (abs_of_pos (two_pow_pos _)).le b2).trans_eq (mul_assoc ..).symm)) ((abs_mul_le hσ.2 E).trans (by norm_num)) u y2 y3 z, finer_out sh.1]
  rw [add_zero] at h1 h2 h4; replace seen := seen.2 ht
  rcases hJ : D.join with _ | J
  · have own := upTo_own (t := t) n0.1; have one : D.run = 1 := o.1.2.2.2.2.resolve_left (by simp [hJ])
    have P (p) (m : p ∈ pieces.zipIdx) (u) (hu : u < p.1.count) (hc) := plain_at ok C hW hJ (fst m) ((rules p m).of_all (.head _)) he R ⟨y7, bT⟩ hu hc
    simp only [hJ, Option.elim] at h1 h2 h4
    rw [Site.val_over C hW he (F := fun j => ∑ r ∈ range (upTo _ t j + 1), if T - S (32 * Z.spans * j + r) = 0 then 1 else 0) fun p m u a b => (P p m u a b).2.1, if_pos seen] at h1
    rw [Site.val_over C hW he (F := fun j => ∑ r ∈ range (upTo _ t j + 1), D.soft.weight (T - S (32 * Z.spans * j + r))) fun p m u a b => (P p m u a b).2.2.1, if_pos seen] at h2
    rw [Site.val_over C hW he (F := fun j => ∑ r ∈ range (upTo _ t j + 1), D.soft.weight (T - S (32 * Z.spans * j + r)) * V (32 * Z.spans * j + r) (e pA) (e cA)) fun p m u a b => (P p m u a b).2.2.2, if_pos seen] at h4
    obtain ⟨p, m, u', hu, hc⟩ := C.onto _ pl.2.2.2.1 _ le_rfl (Nat.mul_div_le ..) seen
    have g := (P p m u' hu (by rw [hc])).1
    simp only [one, Nat.mod_one, Nat.div_one, zero_add, sum_range_one, one_mul, add_zero] at h1 h2 h4
    simp only [hJ, hc, own, factor, more, Option.elim, Ex.val_one, one_mul, add_zero, pow_zero, mul_one, inside, Soft.attend] at h1 h2 h4 g y2 y3 z r ⊢
    have := Nat.div_add_mod t (32 * Z.spans); have := Nat.mod_lt t n0.1
    generalize 32 * Z.spans * (t / (32 * Z.spans)) = b at *; generalize t % (32 * Z.spans) = τ at *
    have f := sum_flags (fun r => T - S (b + r) = 0) (τ + 1)
    obtain ⟨j, hj, hj'⟩ := exists_of_sum_ne (h1.trans_ne (by have := zero_of_le y1 (by omega) (by omega); omega))
    rw [largest_eq (x := T) (fun k m => by have := g k m; omega) ⟨j, by omega, by omega⟩, h2, h4]
    have b1 := h2 ▸ abs_sum_le (n := τ + 1) fun r m => (g r (by omega)).2
    have b2 := h4 ▸ abs_sum_le (n := τ + 1) fun r m => abs_mul_le (g r (by omega)).2 (hv (b + r) (by omega))
    rw [eq_of_small y4 (hW.small ..) (by omega)] at z
    exact averaged w le_rfl r (by omega) D.soft.near_is (by omega) (.inl (by omega)) (by omega) u y2 y3 z
  · have oj := (o.2 J hJ).1
    simp only [hJ, Option.elim] at h1 h2 h4 rules
    obtain ⟨j2, j4, b, co⟩ := joined_at ok C hW hJ (fun p m => ⟨(rules p m).of_all (.head _), (rules p m).of_all (.tail _ (.head _))⟩) he R ⟨y7, bT⟩ one seen ⟨ti.1, by omega⟩ (h1 ▸ y1)
    rw [h2] at j2; rw [h4] at j4
    simp only [hJ, more, Option.elim, since, across, Every.more, ← j2, ← j4, co] at b y2 y3 z r ⊢
    generalize t - 32 * Z.spans * D.opening (32 * Z.spans) t = τ at *
    rw [eq_of_small y4 (hW.small ..) (by omega), mul_comm _ (spell ..), mul_assoc] at z
    have c : 0 ≤ (if τ < 32 * Z.spans then (2 : ℤ) ^ J.finer else 1) ∧ (if τ < 32 * Z.spans then (2 : ℤ) ^ J.finer else 1) ≤ 2 ^ 8 := by have := two_pow_le oj.2.1; have := two_pow_pos J.finer; split_ifs <;> omega
    rw [averaged w le_rfl r (by omega) D.soft.near_is ((abs_mul_le ((abs_of_nonneg c.1).trans_le c.2) ((abs_of_nonneg b.1.1).trans_le b.1.2)).trans (by norm_num))
      (.inr ((abs_mul_le (abs_of_nonneg c.1).le b.2).trans_eq (mul_assoc ..).symm)) ((abs_mul_le hσ.2 ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (m := 30) (by omega)))).trans (by norm_num)) u y2 y3 z]
    split_ifs
    · rw [pow_add, ← mul_assoc σ, ← add_assoc, finer_out (by omega), add_zero]
    · simp only [one_mul]
end KL.Every.Device
