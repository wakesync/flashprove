-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryJoinFill.lean: attention by segments meets its rules. -/
import KL.EveryRowFill
import KL.EveryOver
namespace KL.Every.Device
open Finset Function Spec Ten
open Ints hiding gap weighed mix averaged headFields weighed_range attend_le weight Norm Heads largest
open Nemotron hiding cell
open Llama (pA cA Tables Stores made)
set_option linter.unusedSectionVars false
section
variable (D : Device) (Z : Site) (G : Given) (q : Piece)
/-- The row's scores and values from the start of its run. -/
abbrev scoresAt (a s g h t : ℕ) : ℕ → ℤ := (G.score a s g h t <| 32 * Z.spans * D.opening (32 * Z.spans) t + ·)
abbrev valuesAt (a s h t p c : ℕ) : ℕ → ℤ := fun r => G.value a s h (32 * Z.spans * D.opening (32 * Z.spans) t + r) p c
def rowTables : Tables := let m := D.soft.shift + D.more; [("heads", fun | [a, s, t, g, h] => D.headFields (32 * (Z.at t).spans) (D.late (Z.at t) t) (G.scale g h) (D.scoresAt (Z.at t) G a s g h t) | _ => []),
  ("o/rest", fun | [a, s, t, g, h, p, c] => [(m, (D.averagedAt (32 * (Z.at t).spans) (D.late (Z.at t) t) (G.scale g h) (D.scoresAt (Z.at t) G a s g h t) (D.valuesAt (Z.at t) G a s h t p c) + 2 ^ (m - 1)) % 2 ^ m)] | _ => []),
  ("o", fun | [a, s, t, g, h, p, c] => D.soft.signedFields (D.attend Z.skip (32 * Z.spans) t (G.scale g h) (G.score a s g h t) (G.value a s h · p c)) | _ => [])]
def rowStores : Stores := let back : List ℕ → ℤ := fun | [a, s, t, g, h, p, c] => D.attend Z.skip (32 * Z.spans) t (G.scale g h) (G.score a s g h t) (G.value a s h · p c) - 128 | _ => 0
  [("row_top", fun | [a, s, t, g, h] => Ints.largest (D.scoresAt (Z.at t) G a s g h t) (D.late (Z.at t) t) | _ => 0),
    ("mix", fun | [a, s, t, g, h, p, c] => joined D.soft D.joiner (32 * (Z.at t).spans) (D.late (Z.at t) t) (D.scoresAt (Z.at t) G a s g h t) (D.valuesAt (Z.at t) G a s h t p c) | _ => 0), ("o/value", back), ("o/back", back)]
/-- A function of these and the segment, at a piece's line. -/
def lineOf {α} (f : (t : ℕ) → (S U : ℕ → ℤ) → ℕ → α) (a s u r p g h p' c : ℕ) : α := let t := 32 * (Z.spans * (q.chunks u).1 + r) + p
  f (D.late Z t) (D.scoresAt Z G a s g h t) (D.valuesAt Z G a s h t p' c) ((q.chunks u).2 - D.opening (32 * Z.spans) t)
def lineTables : Tables := [("piece/tops", fun | [a, s, u, r, p, g, h] => D.lineOf Z G q (fun t S _ j => D.topFields (32 * Z.spans) t S j D.joiner) a s u r p g h 0 0 | _ => [])]
def lineStores : Stores := let n := 32 * Z.spans; [("piece/top", fun | [a, s, u, r, p, g, h] => D.lineOf Z G q (fun t S _ => Every.level D.soft n t S) a s u r p g h 0 0 | _ => 0),
  ("piece/total", fun | [a, s, u, r, p, g, h] => D.lineOf Z G q (fun t S _ => part D.soft n t S fun _ => 1) a s u r p g h 0 0 | _ => 0),
  ("piece/mix", fun | [a, s, u, r, p, g, h, p', c] => D.lineOf Z G q (part D.soft n) a s u r p g h p' c | _ => 0)]
end
variable {D : Device} {Z : Site} {G : Given} {peak : ℤ} {pieces : List Piece} {W : World} {e : Env} {i k a s t g h : ℕ} {q : Piece} {J : Join} {scale : Ex}
theorem heads_lt [Dims] (he : Ok e) : e gA < Dims.queries ∧ e hA < Dims.heads ∧ e pA < 2 ∧ e cA < 64 := ⟨Ten.gA_lt he, Ten.hA_lt he, Nat.lt_succ_of_le (he pA), Nat.lt_succ_of_le (he cA)⟩
theorem rowAt_is (C : Z.Cover D.run pieces) (m : q ∈ pieces) (he : Ok e) : let j := (q.chunks (e q.entry)).2; let t := rowAt Z q e; let b := D.opening (32 * Z.spans) t
    t < 32 * Z.B.spans ∧ b ≤ j ∧ j ≤ t / (32 * Z.spans) ∧ j - b ≤ D.late Z t / (32 * Z.spans) := by
  obtain ⟨c0, -, c⟩ := C.entry q m; obtain ⟨c2, c3, c4⟩ := c (e q.entry) (by have : _ ≤ q.count - 1 := he q.entry; omega)
  have : _ ≤ Z.spans - 1 := he Z.row; have : _ ≤ 31 := he pos; have := C.ok.2.2.2.1; have := Nat.mul_le_mul_left Z.spans (Nat.succ_le_of_lt c2); rw [← C.ok.sizes.1, Nat.mul_succ] at this
  have d : rowAt Z q e / (32 * Z.spans) = (q.chunks (e q.entry)).1 := Nat.div_eq_of_lt_le (by rw [mul_comm, mul_assoc]; unfold rowAt; omega) (by rw [mul_comm, mul_assoc, mul_add]; unfold rowAt; omega)
  simp only [late, Nat.sub_mul_div, d]
  exact ⟨by unfold rowAt; omega, by rw [opening, d]; exact c4, by split_ifs at c3 <;> omega, by split_ifs at c3 <;> omega⟩
theorem at_piece (C : Z.Cover D.run pieces) (m : q ∈ pieces) (he : Ok e) : Z.at (rowAt Z q e) = Z := by
  have := Nat.mul_le_mul_left Z.spans (C.inside q m (e q.entry) (Nat.lt_of_le_sub_one (C.entry q m).1 (he q.entry))).1
  exact if_neg (by rw [mul_assoc, rowAt]; omega)
theorem shifted_first (c : D.opening (32 * Z.spans) t = 0) (p d) : D.scoresAt Z G a s g h t = G.score a s g h t ∧ D.valuesAt Z G a s h t p d = (G.value a s h · p d) := by
  constructor <;> funext r <;> simp only [scoresAt, valuesAt, c, mul_zero, zero_add]
theorem lead_row (C : Z.lead.Cover 1 [.lead]) (he : Ok e) : e (Piece.entry .lead) = 0 ∧ rowAt Z.lead .lead e < 32 * Z.spans * Z.skip := by
  have u : e (Piece.entry .lead) = 0 := Nat.le_zero.1 (he _); have : _ ≤ Z.spans * Z.skip - 1 := he Z.lead.row; have : _ ≤ 31 := he pos; have : 0 < Z.spans * Z.skip := C.ok.2.2.2.1
  refine ⟨u, ?_⟩; rw [rowAt, u, mul_assoc]; show 32 * (_ * 0 + _) + _ < _; omega
variable [Dims] (ok : D.ok) (full : D.full Z) (C : D.Covers Z pieces) (good : G.Good D Z peak) (hW : Based (Z.data pieces) W) (M : Llama.Made W i (D.rowTables Z G) (D.rowStores Z G))
include ok full C good
attribute [local irreducible] Ints.largest top Every.level Soft.weight
theorem scores_le (ht : t < 32 * Z.B.spans) (hg : g < Dims.queries) (hh : h < Dims.heads) : ∀ r ≤ D.late (Z.at t) t, |D.scoresAt (Z.at t) G a s g h t r| ≤ D.soft.bound :=
  fun r m => good.score a s g hg h hh t ht _ (by have := (at_is C (of_decide_eq_true full).2.1.1 t).2.1; unfold late at m; omega)
include M
theorem row_kept (ht : t < 32 * Z.B.spans) (hg : g < Dims.queries) (hh : h < Dims.heads) (p c) : let o := D.attend Z.skip (32 * Z.spans) t (G.scale g h) (G.score a s g h t) (G.value a s h · p c); let S := D.scoresAt (Z.at t) G a s g h t
    (W ⟨.cell, i, "row_top"⟩ [a, s, t, g, h] = Ints.largest S (D.late (Z.at t) t) ∧ |Ints.largest S (D.late (Z.at t) t)| ≤ D.soft.bound) ∧
    W ⟨.cell, i, "mix"⟩ [a, s, t, g, h, p, c] = joined D.soft D.joiner (32 * (Z.at t).spans) (D.late (Z.at t) t) S (D.valuesAt (Z.at t) G a s h t p c) ∧ |o| < 2 ^ D.soft.half ∧
    W ⟨.cell, i, "o/value"⟩ [a, s, t, g, h, p, c] = o - 128 ∧ W ⟨.cell, i, "o/back"⟩ [a, s, t, g, h, p, c] = o - 128 := by
  have N := M.2; simp only [rowStores, List.forall_mem_cons] at N
  obtain ⟨U1, U2, U3, U4, -⟩ := N
  have su := of_decide_eq_true (good.scale g hg h hh); have o := (attend_le ok full C ht (S := G.score a s g h t) su.1 (good.value a s h · p c)).trans_lt su.2.2.2.1
  have hf := Soft.half_le (tame_ok ok); change 2 ^ D.soft.half ≤ _ at hf
  have sc := scores_le (a := a) (s := s) ok full C good ht hg hh; have y := at_is C (of_decide_eq_true full).2.1.1 t
  have tp : |Ints.largest (D.scoresAt (Z.at t) G a s g h t) (D.late (Z.at t) t)| ≤ D.soft.bound := by unfold Ints.largest; exact sc _ (first_is ..).1
  have bd : |D.soft.bound| ≤ _ := (of_decide_eq_true (tame_ok ok)).2.2.2.1
  obtain ⟨⟨-, b⟩, ⟨c0, d⟩, -⟩ := row_is ok full C.skip.2 y.1 y.2.2.2 (σ := 0) (S := D.scoresAt (Z.at t) G a s g h t) (U := D.valuesAt (Z.at t) G a s h t p c) fun _ => good.value ..
  have := (of_decide_eq_true full).1.2.2.2.2.2.2; have := two_pow_le (of_decide_eq_true ok).1.2.2.2.1; have := le_abs_self D.soft.bound
  have := (le_mul_of_one_le_left (abs_nonneg _) c0).trans (d.trans (mul_le_mul (show _ ≤ (2 : ℤ) ^ 80 by omega) su.2.2.1 ((abs_nonneg _).trans (good.value a s h 0 p c)) (by norm_num)))
  have o' : |D.attend Z.skip (32 * Z.spans) t (G.scale g h) (G.score a s g h t) (G.value a s h · p c) - 128| ≤ 2 ^ 126 := by rw [abs_lt] at o; rw [abs_le]; omega
  exact ⟨⟨U1 [a, s, t, g, h] (tp.trans (by omega)), tp⟩, U2 [a, s, t, g, h, p, c] (this.trans (by norm_num)), o, U3 [a, s, t, g, h, p, c] o', U4 [a, s, t, g, h, p, c] o'⟩
/-- The first piece's level is the row's top. -/
theorem lead_kept (k0 : Z.skip ≠ 0) (hL : Based (Z.lead.data [.lead]) W) (he : Ok e) : let t := rowAt Z.lead .lead e; let x := Ints.largest (G.score (e Z.B.card) (e Z.B.slot) (e gA) (e hA) t) t
    t < 32 * Z.B.spans ∧ (D.plain.level Z.lead i k .lead).val W e = x ∧ |x| ≤ D.soft.bound := by
  obtain ⟨hg, hh, -⟩ := heads_lt he; have r := (rowAt_is (D := D.plain) (C.lead k0) (.head _) he).1; obtain ⟨y, -, c⟩ := at_first (D := D) (lead_row (C.lead k0) he).2
  have := (row_kept (a := e Z.B.card) (s := e Z.B.slot) ok full C good M r hg hh 0 0).1
  simp only [y, late, (shifted_first c 0 0).1, c, mul_zero, Nat.sub_zero] at this
  exact ⟨r, ((Site.reads (C.lead k0) hL (.head _)).toRows (C.lead k0) (.head _) he).trans (by simp [words, heads, vals_tok, row]; exact this.1), this.2⟩
theorem lead_sums (k0 : Z.skip ≠ 0) (hL : Based (Z.lead.data [.lead]) W) (held' : G.Held D Z i W) (laid : (D.plain.laid Z.lead i k .lead).Hold W) (he : Ok e) :
    let n := 32 * Z.lead.spans; let t := rowAt Z.lead .lead e; let S := G.score (e Z.B.card) (e Z.B.slot) (e gA) (e hA) t; (count Z.lead .lead (D.plain.marked Z.lead i k .lead)).val W e = D.tiesAt n t S 0 ∧
    (total Z.lead i k .lead).val W e = part D.soft n t S (fun _ => 1) 0 ∧ (mix Z.lead i k .lead).val W e = part D.soft n t S (G.value (e Z.B.card) (e Z.B.slot) (e hA) · (e pA) (e cA)) 0 := by
  obtain ⟨hg, hh, -⟩ := heads_lt he; obtain ⟨r, l, b⟩ := lead_kept (k := k) ok full C good M k0 hL he; obtain ⟨u, v⟩ := lead_row (C.lead k0) he
  have R := held' (e Z.B.card) (e Z.B.slot) _ hg _ hh _ r; have bd : |D.soft.bound| ≤ _ := (of_decide_eq_true (tame_ok ok)).2.2.2.1
  obtain ⟨-, x, -, y⟩ := pair_forced (plain_ok ok) (C.lead k0) (.head _) hL laid he ⟨fun r m => R.score r (by omega), fun r m => R.value r (by omega)⟩ ⟨l, b.trans ((le_abs_self _).trans (bd.trans (by norm_num)))⟩
  rw [u] at x y
  simp only [tiesAt, part, mul_one, (level_first D.soft (at_first (D := D) v).2.1).2.1]; exact ⟨x, y⟩
section
variable (m : q ∈ pieces) (L : Llama.Made W (i.pair k) (D.lineTables Z G q) (D.lineStores Z G q))
include hW m L
theorem line_kept (he : Ok e) : let n := 32 * Z.spans; let t := D.late Z (rowAt Z q e); let S := D.scoresAt Z G (e Z.B.card) (e Z.B.slot) (e gA) (e hA) (rowAt Z q e); let j := (q.chunks (e q.entry)).2 - D.opening n (rowAt Z q e)
    (toRows Z q (held i "row_top" (words Z i).ixs)).val W e = Ints.largest S t ∧ ((D.level Z i k q).val W e = Every.level D.soft n t S j ∧ |Every.level D.soft n t S j| ≤ 2 ^ 64) ∧
    (onLine Z i k q "piece/top").val W e = Every.level D.soft n t S j ∧ (onLine Z i k q "piece/total").val W e = part D.soft n t S (fun _ => 1) j ∧
    (held (i.pair k) "piece/mix" (lined Z q [pA, cA])).val W e = part D.soft n t S (D.valuesAt Z G (e Z.B.card) (e Z.B.slot) (e hA) (rowAt Z q e) (e pA) (e cA)) j := by
  intro n t S j
  obtain ⟨hg, hh, -⟩ := heads_lt he; obtain ⟨r1, r2, r3, hj⟩ := rowAt_is C.cover m he; have hn : 0 < n := by have := C.cover.ok.2.2.2.1; omega
  have N := L.2; simp only [lineStores, List.forall_mem_cons] at N
  obtain ⟨U1, U2, U3, -⟩ := N
  have bd : |D.soft.bound| ≤ _ := (of_decide_eq_true (tame_ok ok)).2.2.2.1
  have lv : |Every.level D.soft n t S j| ≤ 2 ^ 64 := (levelAt_eq ok hn r2 r3 ▸ (levelAt_le ok hn r2 r3 fun r m => good.score (e Z.B.card) (e Z.B.slot) _ hg _ hh _ r1 r (by omega)).1 :).trans ((le_abs_self _).trans (bd.trans (by norm_num)))
  obtain ⟨p1, p2⟩ := part_le' ok full (S := S) (U := D.valuesAt Z G (e Z.B.card) (e Z.B.slot) (e hA) (rowAt Z q e) (e pA) (e cA)) hn hj; replace p2 := p2 fun r _ => good.value ..
  have : n * D.soft.heaviest ≤ 2 ^ 13 * 2 ^ 32 := have k := (of_decide_eq_true full).1.2.2.2; mul_le_mul (by have := C.cover.ok.2.2.2.2.1; omega) k.2.2.1 (by omega) (by norm_num)
  have p3 := p2.trans (mul_le_mul (p1.2.trans this) (of_decide_eq_true (good.scale _ hg _ hh)).2.2.1 ((abs_nonneg _).trans (good.value 0 0 0 0 0 0)) (by norm_num))
  have tp : (toRows Z q (held i "row_top" (words Z i).ixs)).val W e = Ints.largest S t := ((Site.reads C.cover hW m).toRows C.cover m he).trans (by
    have := (row_kept (a := e Z.B.card) (s := e Z.B.slot) ok full C good M r1 hg hh 0 0).1.1
    rw [at_piece C.cover m he] at this; simp [words, heads, vals_tok, row]; exact this)
  have l : (onLine Z i k q "piece/top").val W e = Every.level D.soft n t S j := by values [onLine]; exact U1 [_, _, _, _, _, _, _] (lv.trans (by norm_num))
  refine ⟨tp, ⟨?_, lv⟩, l, by values [onLine]; exact U2 [_, _, _, _, _, _, _] ((abs_of_nonneg p1.1).trans_le (p1.2.trans (this.trans (by norm_num)))),
    by values []; exact U3 [_, _, _, _, _, _, _, _, _] (p3.trans (by norm_num))⟩
  unfold level; split_ifs with u; · exact l
  have a := alone ok u (t := rowAt Z q e) hn
  rw [tp, show j = 0 from Nat.sub_eq_zero_of_le (a.1 ▸ r3), (level_first D.soft a.2).2.1]
theorem words_at (u : D.join = some J) (he : Ok e) : let n := 32 * Z.spans; let t := D.late Z (rowAt Z q e); let S := D.scoresAt Z G (e Z.B.card) (e Z.B.slot) (e gA) (e hA) (rowAt Z q e); let j := (q.chunks (e q.entry)).2 - D.opening n (rowAt Z q e)
    let d := drop D.soft n t S j; let b := (tops Z i k q).bits W e; let l := J.weights.length
    (∀ w, Bits b w) ∧ (∀ x < l + 1, b x = if x = min d l then 1 else 0) ∧ spell b (l + 1) D.past = (d - l : ℕ) ∧ (D.atTop Z i k q J).val W e = D.tiesAt n t S j ∧
      spell b (l + 1 + D.past + n.size) (n.size - 1) = D.closeAt n t S j - 1 ∧ (share Z i k q J).val W e = J.weight d ∧ (D.tiesAt n t S j = 0 ∨ d = 0) := by
  intro n t S j d b l
  obtain ⟨hg, hh, -⟩ := heads_lt he; obtain ⟨r1, -, -, hj⟩ := rowAt_is C.cover m he; have sc := scores_le (a := e Z.B.card) (s := e Z.B.slot) ok full C good r1 hg hh
  have hn : 0 < n := by have := C.cover.ok.2.2.2.1; omega
  rw [at_piece C.cover m he] at sc
  obtain ⟨w1, w2, w3, w4⟩ := words_le (D := D) (n := n) (t := t) (j := j) (S := S) hn hj sc
  have T : Laid W ⟨.cell, i.pair k, "piece/tops"⟩ (vals e (lined Z q)) (D.topFields n t S j D.joiner) := by values []; exact L.1 _ (.head _) [_, _, _, _, _, _, _]
  rw [joiner, u] at T
  obtain ⟨p, z1, z2, z3, -⟩ := spells_singles T.2 fun _ _ => by omega
  obtain ⟨-, f1, f2⟩ := (of_decide_eq_true full).2.2 (by rw [u]; rfl)
  have s1 : (n : ℤ) < 2 ^ n.size := by exact_mod_cast Nat.lt_size_self n
  have s2 : 2 * (n : ℤ) ≤ 2 ^ (n.size - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (Nat.size_pos.2 hn)]; exact_mod_cast f2
  simp only [zero_add, Option.getD] at p z1 z2 z3
  refine ⟨T.1, p, z1 (by omega) (by omega), (Cell.val_number ..).trans (z2 w1.1 (by omega)), z3 (by omega) (by omega), ?_, w3⟩
  rw [share, Ex.val_upTo, sum_congr rfl (g := fun x => if x = min d l then J.weight x else 0) fun x y => by
    rw [Ex.val_mul, Ex.val_num, Cell.val_plane, show (tops Z i k q).bits W e x = _ from p x (by have := mem_range.1 y; omega), mul_ite, mul_one, mul_zero], sum_ite_eq']
  by_cases v : d < l
  exacts [by rw [min_eq_left v.le, if_pos (mem_range.2 v)], by rw [min_eq_right (by omega), if_neg notMem_range_self, Join.weight, List.getD_eq_default _ _ (by omega)]]
variable (held' : G.Held D Z i W) (laid : (D.laid Z i k q).Hold W)
include held' laid
theorem sums_at (he : Ok e) : let n := 32 * Z.spans; let t := D.late Z (rowAt Z q e); let S := D.scoresAt Z G (e Z.B.card) (e Z.B.slot) (e gA) (e hA) (rowAt Z q e); let j := (q.chunks (e q.entry)).2 - D.opening n (rowAt Z q e)
    (count Z q (D.marked Z i k q)).val W e = D.tiesAt n t S j ∧ (D.join.isSome → (count Z q (D.close Z i k q)).val W e = D.closeAt n t S j) ∧
    (total Z i k q).val W e = part D.soft n t S (fun _ => 1) j ∧ (mix Z i k q).val W e = part D.soft n t S (D.valuesAt Z G (e Z.B.card) (e Z.B.slot) (e hA) (rowAt Z q e) (e pA) (e cA)) j := by
  obtain ⟨hg, hh, -⟩ := heads_lt he; obtain ⟨r1, r2, -⟩ := rowAt_is C.cover m he; have R := held' (e Z.B.card) (e Z.B.slot) _ hg _ hh _ r1; have sh := shifted (n := 32 * Z.spans) (t := rowAt Z q e) r2
  obtain ⟨-, a⟩ := pair_forced ok C.cover m hW laid he ⟨fun r m => R.score r (by omega), fun r m => R.value r (by omega)⟩ (line_kept ok full C good hW M m L he).2.1
  simpa only [tiesAt, closeAt, part, mul_one, sh.1, sh.2.1, scoresAt, valuesAt] using a
theorem joining_at (u : D.join = some J) (he : Ok e) : (D.joining Z i k q J).At W e := by
  have u' : D.join.isSome := by rw [u]; rfl
  obtain ⟨l1, -, l2, l3, l4⟩ := line_kept ok full C good hW M m L he; obtain ⟨w0, w1, w2, w3, w4, -, w5⟩ := words_at ok full C good hW M m L u he
  obtain ⟨s1, s2, s3, s4⟩ := sums_at ok full C good hW M m L held' laid he; replace s2 := s2 u'
  have c {x y : Ex} {a} : (count Z q (pow2 a * x + y)).val W e = 2 ^ a * (count Z q x).val W e + (count Z q y).val W e := by
    simp only [count, Ex.sums_cons, Ex.sums_nil, Ex.val_sum, Ex.val_mul, Ex.val_add, val_pow2, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have k (g : ℕ → ℤ) : ∑ x ∈ range (J.weights.length + 1), g x * (tops Z i k q).bits W e x = _ :=
    (sum_congr rfl fun x y => by rw [w1 x (mem_range.1 y), mul_ite, mul_one, mul_zero]).trans ((sum_ite_eq' (range (J.weights.length + 1)) _ g).trans (if_pos (mem_range.2 (by omega))))
  have k1 := k fun _ => 1; have k2 := k fun x => x
  simp only [one_mul] at k1
  refine ⟨show Zero _ W e from ?_, List.forall_mem_singleton.2 (w0 _), nofun⟩
  values [joining, val_oneOf, c, s1, s2, s3, s4, l1, l2, l3, l4, w2, w3, w4, k1, k2, w1 0 (by omega), w1 J.weights.length (by omega)]
  refine ⟨dvd_eq (by ring), dvd_or (w5.imp_right fun v => by simp [v]), dvd_or (by split_ifs <;> omega), dvd_eq rfl, dvd_eq ?_, dvd_eq rfl, dvd_eq rfl⟩
  rw [Every.level, mul_comm]; congr 2; omega
end
variable (P : ∀ q ∈ pieces.zipIdx, Llama.Made W (i.pair q.2) (D.lineTables Z G q.1) (D.lineStores Z G q.1) ∧ (D.laid Z i q.2 q.1).Hold W) (held' : G.Held D Z i W)
  (L : Z.skip ≠ 0 → Based (Z.lead.data [.lead]) W ∧ (D.plain.laid Z.lead i pieces.length .lead).Hold W)
include hW P held' L
theorem attention_at (H : Here Z.B a s t e) (hs : scale.val W e = G.scale (e gA) (e hA) * 2 ^ D.more) : (D.attention Z i pieces scale).At W e := by
  obtain ⟨hg, hh, -⟩ := heads_lt H.ok; have pl := Site.place C.cover.ok H; have ht : t < 32 * Z.B.spans := by omega
  have hn : 0 < 32 * Z.spans := by have := C.cover.ok.2.2.2.1; omega
  have ya := at_is C (of_decide_eq_true full).2.1.1 t; have op := (opening_le (t := t) hn (of_decide_eq_true full).2.1.1).2.2.2
  have low : t / (32 * Z.spans) < Z.skip ↔ t < 32 * Z.spans * Z.skip := by rw [Nat.div_lt_iff_lt_mul hn, mul_comm]
  have st : Z.stop = Z.chunks := if_neg (by simp [C.skip.1])
  have ov {f : ℕ → Piece → Ex} {F : ℕ → ℤ} {n g} (k : ∀ p ∈ pieces.zipIdx, ∀ e', Here Z.B a s t e' → rowAt Z p.1 e' = t → [gA, hA, pA, cA].map e' = [gA, hA, pA, cA].map e →
      (f p.2 p.1).val W e' = F ((p.1.chunks (e' p.1.entry)).2 - D.opening (32 * Z.spans) t)) (k' : Z.skip ≠ 0 → ∀ e', Here Z.B a s t e' → rowAt Z.lead .lead e' = t → [gA, hA, pA, cA].map e' = [gA, hA, pA, cA].map e →
      2 ^ n * (g D.plain Z.lead pieces.length .lead).val W e' = F 0) : (D.plus Z pieces (gathered Z pieces f) n g).val W e = ∑ j ∈ range (D.late (Z.at t) t / (32 * (Z.at t).spans) + 1), F j := by
    have x := Site.val_over (F := fun j => F (j - D.opening (32 * Z.spans) t)) C.cover hW H fun p m u hu hc =>
      (k p m _ (Site.enter_here C.cover.ok H hu) (Site.enter_row C.cover.ok H hc) (by simp [Site.enter])).trans (by simp [Site.enter])
    have y (k0) := Site.val_fromRows (x := g D.plain Z.lead pieces.length .lead) (C.lead k0) (L k0).1 H (.head _)
    simp only [show Piece.lead.count = 1 from rfl, sum_range_one, show (Piece.lead.chunks 0).1 = 0 from rfl] at y
    by_cases v : t < 32 * Z.spans * Z.skip
    · have k0 : Z.skip ≠ 0 := by rintro z; simp [z] at v
      obtain ⟨b, c, d⟩ := at_first (D := D) v; have z := (Nat.div_eq_of_lt c).symm
      rw [plus, if_neg k0, Ex.val_add, Ex.val_mul, val_pow2, x, if_neg (by omega), y k0, if_pos z, zero_add, b, late, d, mul_zero, Nat.sub_zero, ← z, zero_add, sum_range_one]
      exact k' k0 _ (Site.enter_here (C.lead k0).ok H one_pos) (Site.enter_row (C.lead k0).ok H z) (by simp [Site.enter])
    rw [if_pos (by omega)] at x; rw [Site.at, if_neg v, late, op]; simp only [opening, Nat.add_sub_cancel_left] at x
    unfold plus; split; · exact x
    rename_i k0; rw [Ex.val_add, Ex.val_mul, x, y k0, if_neg, mul_zero, add_zero]
    exact fun z => v (mul_assoc 32 _ _ ▸ (Nat.div_eq_zero_iff_lt (Nat.mul_pos (by omega) (C.lead k0).ok.2.2.2.1)).1 z.symm)
  have first (k0 : Z.skip ≠ 0) (e') (H' : Here Z.B a s t e') (r : rowAt Z.lead .lead e' = t) (x : [gA, hA, pA, cA].map e' = [gA, hA, pA, cA].map e) :
      let n := 32 * (Z.at t).spans; let τ := D.late (Z.at t) t; let S := D.scoresAt (Z.at t) G a s (e gA) (e hA) t; let γ := D.joiner.weight (drop D.soft n τ S 0)
      2 ^ 0 * (count Z.lead .lead (D.plain.marked Z.lead i pieces.length .lead)).val W e' = D.tiesAt n τ S 0 ∧ 2 ^ D.live * (total Z.lead i pieces.length .lead).val W e' = γ * part D.soft n τ S (fun _ => 1) 0 ∧
      2 ^ D.live * (mix Z.lead i pieces.length .lead).val W e' = γ * part D.soft n τ S (D.valuesAt (Z.at t) G a s (e hA) t (e pA) (e cA)) 0 := by
    have y := lead_sums ok full C good M k0 (L k0).1 held' (L k0).2 H'.ok; obtain ⟨b, c, d⟩ := at_first (D := D) (r ▸ (lead_row (C.lead k0) H'.ok).2); have j := joiner_is ok C.skip.2
    simp only [List.map_cons, List.cons.injEq] at x
    simp only [r, H'.card, H'.slot, x.1, x.2.1, x.2.2.1, x.2.2.2.1] at y
    simp only [b, late, (shifted_first d 0 0).1, (shifted_first (g := 0) d _ _).2, d, mul_zero, Nat.sub_zero, (level_first D.soft c).1, j.1.1, y, pow_zero, one_mul, live, j.2.2.1, and_self]
  have all (p) (m : p ∈ pieces.zipIdx) (e') (H' : Here Z.B a s t e') (r : rowAt Z p.1 e' = t) (x : [gA, hA, pA, cA].map e' = [gA, hA, pA, cA].map e) :
      let S := D.scoresAt (Z.at t) G a s (e gA) (e hA) t; let j := (p.1.chunks (e' p.1.entry)).2 - D.opening (32 * Z.spans) t; let γ := D.joiner.weight (drop D.soft (32 * (Z.at t).spans) (D.late (Z.at t) t) S j)
      (D.join.elim (count Z p.1 (D.marked Z i p.2 p.1)) (D.atTop Z i p.2 p.1)).val W e' = D.tiesAt (32 * (Z.at t).spans) (D.late (Z.at t) t) S j ∧
      (D.join.elim (total Z i p.2 p.1) (share Z i p.2 p.1 · * onLine Z i p.2 p.1 "piece/total")).val W e' = γ * part D.soft (32 * (Z.at t).spans) (D.late (Z.at t) t) S (fun _ => 1) j ∧
      (D.join.elim (mix Z i p.2 p.1) (share Z i p.2 p.1 · * held (i.pair p.2) "piece/mix" (lined Z p.1 [pA, cA]))).val W e' = γ * part D.soft (32 * (Z.at t).spans) (D.late (Z.at t) t) S (D.valuesAt (Z.at t) G a s (e hA) t (e pA) (e cA)) j := by
    have m' := List.fst_mem_of_mem_zipIdx m
    rw [show Z.at t = Z from r ▸ at_piece C.cover m' H'.ok]
    have l := (line_kept ok full C good hW M m' (P p m).1 H'.ok).2.2.2; have y := sums_at ok full C good hW M m' (P p m).1 held' (P p m).2 H'.ok
    have w (J) (u : D.join = some J) := (words_at ok full C good hW M m' (P p m).1 u H'.ok).2.2.2; have rw := (rowAt_is (D := D) C.cover m' H'.ok).2.2.1
    simp only [List.map_cons, List.cons.injEq] at x
    simp only [r, H'.card, H'.slot, x.1, x.2.1, x.2.2.1, x.2.2.2.1] at l y w rw
    rcases u : D.join with _ | J <;> simp only [joiner, u, Option.elim, Option.getD]
    · have a := alone ok (by simp [u]) (t := t) hn
      rw [show (p.1.chunks (e' p.1.entry)).2 - D.opening (32 * Z.spans) t = 0 by omega] at y ⊢
      rw [(level_first D.soft a.2).1]; exact ⟨y.1, y.2.2.1.trans (one_mul _).symm, y.2.2.2.trans (one_mul _).symm⟩
    exact ⟨(w J u).1, by rw [Ex.val_mul, (w J u).2.2.1, l.1], by rw [Ex.val_mul, (w J u).2.2.1, l.2]⟩
  have s1 := ov (f := fun k q => D.join.elim (count Z q (D.marked Z i k q)) (D.atTop Z i k q)) (g := fun D Z k q => count Z q (D.marked Z i k q)) (fun p m e' a b c => (all p m e' a b c).1) fun k e' a b c => (first k e' a b c).1
  have s2 : _ = joined D.soft D.joiner (32 * (Z.at t).spans) (D.late (Z.at t) t) (D.scoresAt (Z.at t) G a s (e gA) (e hA) t) fun _ => 1 :=
    ov (f := fun k q => D.join.elim (total Z i k q) (share Z i k q · * onLine Z i k q "piece/total")) (g := fun _ Z => total Z i) (fun p m e' a b c => (all p m e' a b c).2.1) fun k e' a b c => (first k e' a b c).2.1
  have s3 : _ = joined D.soft D.joiner (32 * (Z.at t).spans) (D.late (Z.at t) t) (D.scoresAt (Z.at t) G a s (e gA) (e hA) t) (D.valuesAt (Z.at t) G a s (e hA) t (e pA) (e cA)) :=
    ov (f := fun k q => D.join.elim (mix Z i k q) (share Z i k q · * held (i.pair k) "piece/mix" (lined Z q [pA, cA]))) (g := fun _ Z => mix Z i) (fun p m e' a b c => (all p m e' a b c).2.2) fun k e' a b c => (first k e' a b c).2.2
  have fc : (D.factor Z).val W e = D.factorAt (32 * (Z.at t).spans) (D.late (Z.at t) t) := by
    unfold factor factorAt joiner; rcases u : D.join with _ | J; · exact (ite_self _).symm
    obtain ⟨p, m, -⟩ := C.cover.onto _ C.more _ le_rfl (Nat.mul_div_le ..) ⟨le_rfl, st ▸ C.more⟩; have m := List.fst_mem_of_mem_zipIdx m
    have := (Site.reads C.cover hW m).coarser _ ((of_decide_eq_true ok).2 J u).1.2.1 e H.ok C.skip.1
    rw [(C.cover.entry _ m).2.1.1, pl.2.2.1, ← op] at this
    refine this.trans (if_congr ?_ rfl rfl)
    by_cases v : t < 32 * Z.spans * Z.skip; · obtain ⟨b, c, -⟩ := at_first (D := D) v; exact iff_of_true (.inl (low.2 v)) (b.symm ▸ (Nat.sub_le ..).trans_lt c)
    rw [Site.at, if_neg v, or_iff_right (mt low.1 v)]; exact Nat.div_eq_zero_iff_lt hn
  obtain ⟨⟨u1, tp⟩, u2, u3, u4, u5⟩ := row_kept (a := a) (s := s) ok full C good M ht hg hh (e pA) (e cA)
  obtain ⟨⟨r1, r2⟩, -, r3⟩ := row_is ok full C.skip.2 ya.1 ya.2.2.2 (σ := G.scale (e gA) (e hA)) (S := D.scoresAt (Z.at t) G a s (e gA) (e hA) t) (U := D.valuesAt (Z.at t) G a s (e hA) t (e pA) (e cA)) fun _ => good.value ..
  replace r3 := (attend_eq ok C.cover.ok (U := (G.value a s (e hA) · (e pA) (e cA)))).trans r3
  have T1 := M.1 _ (.head _) [a, s, t, e gA, e hA]; have T2 := M.1 _ (.tail _ (.head _)) [a, s, t, e gA, e hA, e pA, e cA]; have T3 := M.1 _ (.tail _ (.tail _ (.head _))) [a, s, t, e gA, e hA, e pA, e cA]
  have oc := Soft.signed_fill (W := W) (e := e) (c := cell i "o" (Q Z)) (by values [H.tok]; exact T3.2) u3
  obtain ⟨f, ⟨-, f'⟩, -⟩ := of_decide_eq_true full; have su := of_decide_eq_true (good.scale _ hg _ hh); have ti := ties_le (D := D) (t := D.late (Z.at t) t) (S := D.scoresAt (Z.at t) G a s (e gA) (e hA) t) ya.1.1
  have f' : ((D.late (Z.at t) t + 1 : ℕ) : ℤ) ≤ 2 ^ D.ties := by exact_mod_cast (Nat.succ_le_of_lt ya.2.2.1).trans f'
  obtain ⟨b, w1, w2, w3, w4, w5, -⟩ := T1
  have p6 := spell_mod T2.2
  have l0 := mul_pos f.2.2.2.1 (two_pow_pos (D.join.elim 0 (·.live))); have := mul_nonneg su.1 (two_pow_pos D.more).le
  rw [averagedAt] at r3 p6; rw [abs_le] at tp
  have e0 : D.factorAt (32 * (Z.at t).spans) (D.late (Z.at t) t) * joined D.soft D.joiner (32 * (Z.at t).spans) (D.late (Z.at t) t) (D.scoresAt (Z.at t) G a s (e gA) (e hA) t) (fun _ => 1) = D.wholeAt (32 * (Z.at t).spans) (D.late (Z.at t) t) (D.scoresAt (Z.at t) G a s (e gA) (e hA) t) := rfl
  simp only [zero_add] at w1 w2 w3 w4 w5
  generalize D.wholeAt .. = T at *; generalize G.scale (e gA) (e hA) * 2 ^ D.more = σ at *
  have nr : 0 ≤ D.soft.near * T ∧ 2 * σ + D.soft.near * T < 2 ^ D.soft.m * (2 * T) := by
    have := su.2.1; rcases D.soft.near_is with n | n <;> simp only [n, zero_mul, one_mul] at this ⊢
    exacts [⟨le_rfl, this.trans_le (mul_le_mul_of_nonneg_left (by omega) (two_pow_pos _).le)⟩, ⟨by omega, Soft.more this r1 (two_pow_pos _)⟩]
  have := Int.emod_nonneg (2 * σ + D.soft.near * T) (show 2 * T ≠ 0 by omega); have := Int.emod_lt_of_pos (2 * σ + D.soft.near * T) (show 0 < 2 * T by omega)
  replace w1 := w1 (by omega) (by omega); replace w2 := w2 (by omega) (by omega); replace w3 := w3 (Int.ediv_nonneg (by omega) (by omega)) (Int.ediv_lt_of_lt_mul (by omega) nr.2)
  replace w4 := w4 (by omega) (by omega); replace w5 := w5 (by omega) (by omega)
  refine .all (List.forall_mem_cons.2 ⟨⟨show Zero _ W e from ?_, List.forall_mem_cons.2 ⟨by values [words, heads, H.tok]; exact b _, List.forall_mem_singleton.2 (by values [H.tok]; exact T3.1 _)⟩, nofun⟩,
    List.forall_mem_cons.2 ⟨tab_of (by values [H.tok]; exact T2.1) ?_, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun p m => .all (List.forall_mem_cons.2 ⟨(P p m).2 e H.ok, List.forall_mem_singleton.2 ?_⟩),
      by unfold leading; split; exacts [nofun, List.forall_mem_singleton.2 ((L ‹_›).2 e H.ok)]⟩⟩⟩)
  · values [s1, s2, s3, fc, e0, oc, hs, rowTop, words, heads, H.tok, u1, u2, u4, u5, w1, w2, w3, w4, w5]
    exact ⟨dvd_eq rfl, dvd_eq (by ring), dvd_eq (by linear_combination 2 * Int.mul_ediv_add_emod (2 * σ + D.soft.near * T) (2 * T)), dvd_eq rfl, dvd_eq rfl, dvd_eq rfl, dvd_eq (by ring)⟩
  · values [fc, words, heads, H.tok, u2, u4, w3, p6, sub_add_cancel, r3]
    exact dvd_eq (sub_eq_of_eq_add (Int.mul_ediv_add_emod ..).symm)
  · rcases u : D.join with _ | J; exacts [⟨nofun, nofun, nofun⟩, joining_at ok full C good hW M (List.fst_mem_of_mem_zipIdx m) (P p m).1 held' (P p m).2 u H.ok]
omit hW M P held' L
/-- **From q, k and v to o.** attend_le bounds o. -/
theorem attention_fill (i) (scale : Ex) : Fills (Attends i) fun W => Based (D.data Z pieces) W → G.Held D Z i W →
    (∀ e, Ok e → scale.val W e = G.scale (e gA) (e hA) * 2 ^ D.more) → (D.attention Z i pieces scale).Hold W ∧ ∀ a s, ∀ t < 32 * Z.B.spans, ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ p c,
      W ⟨.cell, i, "o/back"⟩ [a, s, t, g, h, p, c] + 128 = D.attend Z.skip (32 * Z.spans) t (G.scale g h) (G.score a s g h t) (G.value a s h · p c) := by
  have apart : ∀ x ∈ rowKeys, x ∉ tileKeys ++ lineKeys := by decide +kernel
  let lay (D : Device) (Z : Site) (l k q) (W : World) := Based (Z.data l) W → G.Held D Z i W → (∀ e, Ok e → (D.level Z i k q).val W e =
    D.levelAt (32 * Z.spans) (rowAt Z q e) (G.score (e Z.B.card) (e Z.B.slot) (e gA) (e hA) (rowAt Z q e)) (q.chunks (e q.entry)).2) → (D.laid Z i k q).Hold W
  have one (k) : Fills (KeyedAt (i.pair k) (tileKeys ++ lineKeys)) fun W => (∀ q ∈ pieces[k]?, lay D Z pieces k q W ∧ Llama.Made W (i.pair k) (D.lineTables Z G q) (D.lineStores Z G q)) ∧
      (k = pieces.length ∧ Z.skip ≠ 0 → lay D.plain Z.lead [.lead] k .lead W) := by
    rcases u : pieces[k]? with _ | q; swap
    · exact ((pair_fill ok (tamed full) C.cover (List.mem_of_getElem? u) good.score i k).appendAt (made (keys := lineKeys) _ _ _ rfl)).imp fun W h =>
        ⟨fun _ m => Option.some.inj m ▸ h, fun v => absurd v.1 (List.getElem?_eq_some_iff.1 u).1.ne⟩
    by_cases v : k = pieces.length ∧ Z.skip ≠ 0; swap; · exact .none fun _ => ⟨nofun, (absurd · v)⟩
    exact (pair_fill (plain_ok ok) ⟨(tamed full).1, nofun⟩ (C.lead v.2) (.head _) good.score i k).more.imp fun W h => ⟨nofun, fun _ => h⟩
  refine ((made (keys := rowKeys) i (D.rowTables Z G) (D.rowStores Z G) rfl).and (Fills.all one fun _ _ _ a b => (Nat.pair_eq_pair.1 (a.1.symm.trans b.1)).2) fun _ a ⟨_, b⟩ => apart _ a.2.2 b.2.2).imp fun W ⟨M, P⟩ hD held' hs => ?_
  have hW := hD.mono (List.subset_append_left ..)
  have hL (k0 : Z.skip ≠ 0) : Based (Z.lead.data [.lead]) W := hD.mono fun x m => List.mem_append_right _ (by simpa [leading, k0] using m)
  refine ⟨fun e he => attention_at ok full C good hW M (fun q m => have p := (P q.2).1 q.1 (List.mem_zipIdx_iff_getElem?.1 m)
      ⟨p.2, p.1 hW held' fun e he => have r := rowAt_is C.cover (List.fst_mem_of_mem_zipIdx m) he
        (line_kept ok full C good hW M (List.fst_mem_of_mem_zipIdx m) p.2 he).2.1.1.trans (levelAt_eq ok (by have := C.cover.ok.2.2.2.1; omega) r.2.1 r.2.2.1).symm⟩) held'
      (fun k0 => ⟨hL k0, (P _).2 ⟨rfl, k0⟩ (hL k0) held' fun e he => (lead_kept ok full C good M k0 (hL k0) he).2.1.trans ?_⟩) ⟨he, rfl, rfl, rfl⟩ (hs e he),
    fun a s t ht g hg h hh p c => eq_sub_iff_add_eq.1 (row_kept ok full C good M ht hg hh p c).2.2.2.2⟩
  obtain ⟨u, v⟩ := lead_row (C.lead k0) he
  rw [u, levelAt, if_neg nofun, top, show (Piece.lead.chunks 0).2 = 0 from rfl, (level_first D.soft (S := 0) (at_first (D := D) v).2.1).2.2]; simp only [mul_zero, zero_add]; rfl
end KL.Every.Device
