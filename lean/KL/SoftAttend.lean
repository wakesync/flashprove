-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SoftAttend.lean: attention's output is forced (after IntsAttend). -/
import KL.SoftRules
import KL.CellsOk
namespace KL.Ten
open Finset Function Spec
open Nemotron hiding cell
open Ints hiding coarse_far
variable {W W' : World} {e : Env} {B : Batch} {a s t i : ℕ} {D : Data}
theorem round_le {x A : ℤ} {n} (h : |x| ≤ A) : |round x n| ≤ A / 2 ^ n + 1 := by
  have p := two_pow_pos n; have := two_pow_pos (n - 1); have := two_pow_le (Nat.sub_le n 1); have := Int.lt_ediv_add_one_mul_self A p
  rw [abs_le] at *
  exact ⟨Int.le_ediv_of_mul_le p (by linarith), Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul p (by linarith))⟩
namespace Soft
section
variable (S : Soft)
/-- Keys above the window have no weight. -/
def curved : Bool := (S.exp.ok ∧ S.exp.offset = -1 ∧ S.coarse.reads S.exp.low S.exp.gates.length ∧ S.fine.reads S.exp.low S.exp.gates.length ∧ S.coarse.size ≤ 2 ^ 16 ∧ S.fine.size ≤ 2 ^ 16 ∧
  S.exp.scan S.exp.lowest 1 0 [(S.coarse, 0, 0)]) ∧ S.exp.low ≤ 40 ∧ S.far ≤ 20 ∧ S.mask < S.far
def shaped : Bool := match S.cells with | none => S.curved | some c => c.ok S.far
def ok : Bool := S.shaped ∧ S.bits ≤ 16 ∧ S.top ≤ 60 ∧ |S.bound| ≤ 2 ^ 60 ∧ |S.ceiling| ≤ 2 ^ 60 ∧ S.m ≤ 30 ∧ S.rest ≤ 50 ∧ 0 < S.shift ∧ S.shift ≤ 60
end
variable {A : Soft} {H C K : List Var} {score scale : Ex}
theorem last (A : Soft) : A.placed.last = A.exp.low + 2 + A.far + A.exp.gates.length := by simp [Placed.last, Placed.place, placed]
theorem coarse_far (ok : A.curved) {x : ℤ} (h : 0 < (x + -1) / 2 ^ A.exp.low) : A.exp.value A.coarse x = 0 := by
  have o := (of_decide_eq_true ok).1
  have := (Curve.above o.2.2.2.2.2.2 h).2 _ (.head _)
  rw [Curve.value_eq, o.2.1]; exact le_antisymm this.2 this.1
/-- What an entry holds that keeps the rules. -/
theorem laid (ok : A.ok) {c : Cell} (r : Bits (c.bits W e) A.width) (z : Zero (A.entry c) W e) {x} (hx : x = (A.argument c).val W e) : (0 ≤ x ∧ x ≤ 2 ^ 62) ∧ ((A.stepOf c).val W e = A.step x ∧ |A.step x| ≤ 2 ^ 16) ∧
    ((A.factorOf c).val W e = A.factor x ∧ |A.factor x| ≤ 2 ^ 16) ∧ c.bits W e A.mark = (if x = 0 then 1 else 0) ∧ (c.bits W e A.late = 0 ∨ c.bits W e A.late = 1 ∧ A.step x = 0 ∧ x ≠ 0) := by
  replace ok := (of_decide_eq_true ok).1
  rcases u : A.cells with _ | u <;> simp only [u, shaped, width, entry, argument, stepOf, factorOf, step, factor, mark, late, Option.elim] at ok r z hx ⊢; swap
  · obtain ⟨a, g, -⟩ := Cells.lays ok r le_rfl z hx; obtain ⟨b, d, f⟩ := Cells.forms ok r le_rfl z hx; have o := (of_decide_eq_true ok).1
    rw [Cells.width] at r
    refine ⟨by omega, b, d, f, (r _ (by omega)).imp_right fun m => ⟨m, (Cells.far ok a.1 (.inl ?_)).imp_right And.left⟩⟩
    have := r.spell 0 (A.far - 1)
    rw [← g, ← Nat.sub_add_cancel (show 1 ≤ A.far by omega), spell_succ, zero_add, m, mul_one]
    exact (two_pow_le (by omega)).trans (le_add_of_nonneg_left this.1)
  obtain ⟨⟨xo, off, rc, rf, sc, sf, -⟩, n⟩ := of_decide_eq_true ok
  have last := A.last; have zr := (zero_cons.1 z).2; have pl := two_pow_le n.1
  have g : |_ + A.exp.offset| ≤ 2 ^ A.exp.low + 2 ^ A.exp.low * 2 ^ 20 := Placed.abs_argument r le_rfl ⟨n.2.1, Nat.zero_le _⟩
  have far : A.placed.far ≤ 60 ∧ A.placed.under ≤ 60 := ⟨show A.far ≤ 60 by omega, Nat.zero_le _⟩
  have v := Placed.value (c := A.placed) xo r le_rfl far zr rc
  have f := Placed.value (c := A.placed) xo r le_rfl far zr rf
  have c' := (Placed.abs_form (c := A.placed) r le_rfl rc le_rfl).trans sc
  have f' := (Placed.abs_form (c := A.placed) r le_rfl rf le_rfl).trans sf
  obtain ⟨ov, -, p⟩ := Placed.lays (c := A.placed) xo r le_rfl far zr rfl
  have ab : c.bits W _ (0 + A.exp.low) = if 0 < (_ + A.exp.offset) / 2 ^ A.exp.low then 1 else 0 := p .above rfl
  have be : c.bits W _ (0 + A.exp.low + 1) = if (_ + A.exp.offset) / 2 ^ A.exp.low < 0 then 1 else 0 := p .below rfl
  have ov : (c.number (0 + A.exp.low + 2) A.far).val W _ = max ((_ + A.exp.offset) / 2 ^ A.exp.low - 1) 0 := ov
  have ar : x = (Cell.number _ 0 A.exp.low + pow2 A.exp.low * (Cell.plane _ (0 + A.exp.low) + Cell.number _ (0 + A.exp.low + 2) A.far - Cell.plane _ (0 + A.exp.low + 1) - 0) - .num A.exp.offset).val W _ := hx
  rw [v, ← hx] at c'; rw [f, ← hx] at f'
  values [zero_add, off, ← hx, abs_le] at z v f ab be ov ar g
  have lo := r.spell 0 A.exp.low
  have sg : 0 ≤ x ∧ c.bits W e (A.exp.low + 1) = if x = 0 then 1 else 0 := by
    have := never (A := 1) (B := 2 ^ 40) z.1 (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    by_cases u : (x + -1) / 2 ^ A.exp.low < 0
    · rw [ab, be, ov, if_neg (by omega), if_pos u, max_eq_right (by omega)] at ar; omega
    · have : ¬x + -1 < 0 := fun v => u (Int.ediv_neg_of_neg_of_pos v (two_pow_pos _))
      omega
  refine ⟨by omega, ⟨(Placed.val_form _).trans v, c'⟩, ⟨(Placed.val_form _).trans f, f'⟩, sg.2, (r _ (by omega)).imp_right fun m => ?_⟩
  have : 0 < (x + -1) / 2 ^ A.exp.low := by
    by_contra
    have := r.zero (first := A.exp.low + 2) (n := A.far) (k := A.mask) (by omega) (by omega)
    omega
  exact ⟨m, coarse_far ok this, by omega⟩
theorem unique (ok : A.ok) {c : Cell} (r : Bits (c.bits W e) A.width) (r' : Bits (c.bits W' e) A.width) (z : Zero (A.entry c) W e) (z' : Zero (A.entry c) W' e)
    (hx : (A.argument c).val W' e = (A.argument c).val W e) {k} (hk : k < A.width) : c.bits W' e k = c.bits W e k := by
  replace ok := (of_decide_eq_true ok).1
  rcases u : A.cells with _ | u <;> simp only [u, shaped, width, entry, argument, Option.elim] at ok r r' z z' hx hk
  · have o := of_decide_eq_true ok
    exact Placed.one (c := A.placed) o.1.1 r r' le_rfl ⟨show A.far ≤ 60 by omega, Nat.zero_le _⟩ (zero_cons.1 z).2 (zero_cons.1 z').2 hx (Nat.zero_le _) hk
  · exact Cells.unique ok r r' le_rfl z z' hx hk
theorem near_is (A : Soft) : A.near = 0 ∨ A.near = 1 := by unfold near; split_ifs <;> simp
theorem half_le (ok : A.ok) : (2 : ℤ) ^ A.half ≤ 2 ^ 15 := two_pow_le (by have := (of_decide_eq_true ok).2.1; unfold half; split_ifs <;> omega)
theorem abs_signedOf {c : Cell} (r : Bits (c.bits W e) (A.half + 1)) : |(A.signedOf c).val W e| ≤ 2 ^ A.half := by
  unfold signedOf; split_ifs with q
  · rw [show A.half = 15 from if_pos q] at r ⊢; have := r.spell 0 16; values [abs_le]; omega
  · simpa using abs_signed r
variable [Reach] [Fold]
theorem scores_one (ok : A.ok) {Format} (hs : ∀ n ∈ score.names, n.key ≠ "scores") : (A.scores B i H score).One D Format := by
  intro W W' e _ _ _ _ same0 h h' k hk
  have same (n : Nm) (m : n.key ≠ "scores") : W' n = W n := same0 _ (by cases n; simp_all [scores, tab, cell])
  have same' : planes W' ⟨.cell, i, "heads"⟩ = planes W ⟨.cell, i, "heads"⟩ := by unfold planes; rw [same _ (by simp)]
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  have := (laid ok r (zero_cons.1 (zero_cons.1 z).2).2 rfl).1
  have := (laid ok r' (zero_cons.1 (zero_cons.1 z').2).2 rfl).1
  have lt : (later B).val W' e = (later B).val W e := Ex.val_congr _ e fun n m => same0 n (by have := later_names n m; cases n; simp_all [scores, tab, cell])
  values [Ex.val_sum, heads, lt, inRow, datum, Ex.val_leaf, same', same ⟨.data, 0, "tile_row"⟩ (by simp),
    score.val_congr e fun n m => same n (hs n m)] at z z'
  have := zero_of_le (z.1.sub z'.1) (by omega) (by omega)
  exact unique ok r r' z.2.2 z'.2.2 (by omega) hk
omit [Reach] [Fold] in
theorem output_one (ok : A.ok) {Format} : (A.output B i H C).One D Format := by
  intro W W' e _ _ _ _ same0 h h' k hk
  have same (n : Nm) (m : n.key ≠ "o/rest") : W' n = W n := same0 _ (by cases n; simp_all [output, tab, cell])
  have same' : planes W' ⟨.cell, i, "heads"⟩ = planes W ⟨.cell, i, "heads"⟩ := by unfold planes; rw [same _ (by simp)]
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  values [output, tab, heads, same', same ⟨.cell, i, "mix"⟩ (by simp), same ⟨.cell, i, "o/value"⟩ (by simp)] at r r' z z' hk ⊢
  have := two_pow_le (of_decide_eq_true ok).2.2.2.2.2.2.2.2
  have := r.spell 0 A.shift
  have := r'.spell 0 A.shift
  have := zero_of_le (z.sub z') (by omega) (by omega)
  exact r.inj r' (first := 0) (n := A.shift) (by omega) (by omega) (by omega)

theorem attention_forced [Folds B] (ok : A.ok) (hB : B.tiled) (hW : Based (tileData B) W) {L} (hL : Lays B L W) {o τ} (h : (A.attention B i H C K score scale).Hold W) (he : Here B a s t e) (ht : t = o + τ) (st : B.start L a s t = o) (hv : ∀ v ∈ H ++ K, 5 < v.name ∧ v.name ≠ 19)
    {S V : ℕ → ℤ} (hS : ∀ k, Near (e B.span) k → ∀ j < 32, o ≤ 32 * k + j ∧ 32 * k + j ≤ t → score.val W (atKey B e k j) = S (32 * k + j - o)) (hS' : ∀ r ≤ τ, |S r| ≤ 2 ^ 126)
    (hV : ∀ r ≤ τ, W ⟨.cell, i, "v"⟩ (a :: s :: (o + r) :: K.map e) = V r ∧ |V r| ≤ 2 ^ 15) (hσ : |scale.val W e| ≤ 2 ^ 60) :
    W ⟨.cell, i, "o/value"⟩ (a :: s :: t :: (H.map e ++ C.map e)) + 128 = A.attend (scale.val W e) S V τ ∧ |A.attend (scale.val W e) S V τ| ≤ 2 ^ 15 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.span hB
  have n := (of_decide_eq_true ok).2.2
  have bd := abs_le.1 n.2.1; have ce := abs_le.1 n.2.2.1
  have sp := he.start hB hL.admits st
  have long : Reach.spans ≤ 256 := by have := Reach.is; omega
  have ties : tieBits B ≤ 13 := Nat.size_le.2 (by omega)
  have up {l : List Var} (m : l ⊆ H ++ K) (e : Env) (v : Var) (k) (q : v.name ≤ 5 ∨ v.name = 19) : l.map (update e v k) = l.map e := map_update fun u x => by have := hv u (m x); omega
  have uH := up (List.subset_append_left ..)
  have uK := up (List.subset_append_right ..)
  have h0 := (h e he.ok).of_all (.tail _ (.tail _ (.head _)))
  have w := h0.bitsOf (.head _)
  values [heads, he.tok] at w
  have tp := w.spell 0 A.top
  generalize hT : spell _ 0 A.top = T at tp
  have entry (k) (hk : Near (e B.span) k) (j) (hj : j < 32) : let l := vals (atKey B e k j) (tiled B H); let gap := T - A.bound - S (32 * k + j - o)
      W ⟨.cell, i, "P"⟩ l = (if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then A.weight gap else 0) ∧ (A.marked B i H).val W (atKey B e k j) = (if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then if gap = 0 then 1 else 0 else 0) ∧
      (o ≤ 32 * k + j ∧ 32 * k + j ≤ t → 0 ≤ gap ∧ |A.weight gap| ≤ 2 ^ 32) := by
    have he' := he.atKey hB hk hj
    have tl := tile_to hB h1 hk.2 hk.1
    obtain ⟨r, z⟩ := tab_at ((h _ he'.ok).of_all (.head _))
    have y : Zero _ W _ := ((h _ he'.ok).of_all (.tail _ (.tail _ (.head _)))).zero
    have top (x : ℤ) (c : ℤ) : (Ex.sum B.span (inRow B * ((heads B i H).number 0 A.top - .num x - .num c))).val W (atKey B e k j) = T - x - c := by
      rw [Ex.val_sum, sum_eq_single (e B.span) (fun l m q => by rw [Ex.val_mul, val_inRow hW (he'.ok.update (Nat.lt_succ_iff.1 (mem_range.1 m)))]; simp [atKey, tl.1, q]) (by simp; omega),
        show e B.span = atKey B e k j B.span by simp [atKey], update_eq_self]
      values [val_inRow hW he'.ok, heads, he'.tok]
      simp [atKey, tl.1, uH, hT]
    have lt : (later B).val W (atKey B e k j) = if o ≤ 32 * k + j ∧ 32 * k + j ≤ t then 0 else 1 := by
      rw [val_unseen hB hL he'.ok hW, he'.card, he'.slot]; simp [atKey, tl.1, tl.2.1]
      rw [Batch.start, show t / 32 = e B.span by omega] at st; split_ifs <;> omega
    obtain ⟨g, ⟨c, c'⟩, ⟨f, f'⟩, mk, la⟩ := laid ok r (zero_cons.1 (zero_cons.1 z).2).2 rfl
    values [top, lt, c, f] at z y mk la
    generalize (A.argument (cell i "scores" (tiled B H))).val W (atKey B e k j) = x at *
    have P' := abs_mul_le c' f'
    have P := y.2.2.2.1
    rw [eq_of_small y.1 (hW.small ..) (c'.trans (by norm_num)), eq_of_small y.2.1 (hW.small ..) (f'.trans (by norm_num))] at P
    have P := eq_of_small P (hW.small ..) (P'.trans (by norm_num))
    have tp := eq_of_small y.2.2.1 (by unfold marked; split_ifs <;> exact hW.small ..) (by rw [abs_le]; omega)
    by_cases q : o ≤ 32 * k + j ∧ 32 * k + j ≤ t
    · have := abs_le.1 (hS' (32 * k + j - o) (by omega))
      have z := z.1
      simp only [q, and_self, if_true, zero_mul, hS k hk j hj q] at z ⊢
      have := two_pow_le n.1
      have := zero_of_le z (by omega) (by omega)
      rw [show T - _ - S _ = x by omega]
      exact ⟨P, by omega, fun _ => ⟨by omega, P'⟩⟩
    · have z := z.2.1
      simp only [q, if_false] at z ⊢
      have := zero_of_le z (by omega) (by omega)
      exact ⟨by rw [P]; exact mul_eq_zero_of_left (by omega) _, by omega, by simp⟩
  generalize T - A.bound = T at entry
  have row (r) (m : r ≤ τ) : 0 ≤ T - S r ∧ |A.weight (T - S r)| ≤ 2 ^ 32 := by
    have := (entry ((o + r) / 32) (by have := Fold.le_most (e B.span); omega) ((o + r) % 32) (by omega)).2.2
    rw [Nat.div_add_mod, Nat.add_sub_cancel_left] at this; exact this (by omega)
  have tl (k j) : vals (update (atKey B e k j) (Axis.keyspan B) k) (tiled B H) = vals (atKey B e k j) (tiled B H) := by simp [tiled, uH]
  have s1 := sum_seen hB hW he ht sp.1 (x := held i "P" (tiled B H)) (f := fun r => A.weight (T - S r)) fun k m j m' => by rw [val_held, tl]; exact (entry k m j m').1
  have s2 := sum_seen hB hW he ht sp.1 (x := held i "P" (tiled B H) * held i "v" (earlier B K)) (f := fun r => A.weight (T - S r) * V r) fun k m j m' => by
    rw [Ex.val_mul, val_held, tl, (entry k m j m').1]
    split_ifs with q
    · rw [← (hV _ (by omega)).1]; simp [atKey, uK, he.card, he.slot, q.1]
    · simp
  have s2 : ((triangle B * held i "P" (tiled B H) * held i "v" (earlier B K)).sums [Axis.tile B, Axis.keyspan B, Axis.key]).val W e = _ := .trans (by simp [mul_assoc]) s2
  have s3 := sum_in_row hB hW he ht sp.1 (x := A.marked B i H) (f := fun r => if T - S r = 0 then 1 else 0) fun k m j m' => (entry k m j m').2.1
  have y : Zero _ W _ := h0.zero
  have o := abs_le.1 ((abs_signedOf (h0.bitsOf (.tail _ (.head _)))).trans (half_le ok))
  obtain ⟨r, z⟩ := tab_at ((h e he.ok).of_all (.tail _ (.head _)))
  values [s1, s2, s3, heads, he.tok] at y r z
  obtain ⟨-, -, -, -, y1, y2, y3, y4, y5⟩ := y
  have b3 := abs_le.1 (abs_sum_le (n := τ + 1) (A := 1) (f := fun r => if T - S r = 0 then 1 else 0) fun _ _ => by split_ifs <;> simp)
  have b1 := abs_le.1 (abs_sum_le (n := τ + 1) fun r m => (row r (by omega)).2)
  have b2 := (abs_sum_le (n := τ + 1) fun r m => abs_mul_le (row r (by omega)).2 (hV r (by omega)).2).trans (show _ ≤ 2 ^ 60 by omega)
  have := w.spell A.top (tieBits B)
  have := two_pow_le ties
  have := zero_of_le y1 (by omega) (by omega)
  obtain ⟨j, hj, hj'⟩ := exists_of_sum_ne (n := τ + 1) (f := fun r => if T - S r = 0 then 1 else 0) (by omega)
  have top : largest S τ = T := largest_eq (fun k m => by have := row k m; omega) ⟨j, by omega, by omega⟩
  have m := w.spell (A.top + tieBits B) A.m
  have := w.spell (A.top + tieBits B + A.m) A.rest
  have := w.spell (A.top + tieBits B + A.m + A.rest) A.rest
  have := two_pow_le (n := A.m) (m := 30) (by omega); have := two_pow_le (n := A.rest) (m := 50) (by omega); have p := two_pow_le (n := A.shift) (m := 60) (by omega)
  have y2 := zero_of_le y2 (by omega) (by omega)
  rw [← sub_eq_zero.1 y2] at y3
  rw [eq_of_small y4 (hW.small ..) (b2.trans (by norm_num))] at z
  have := A.near_is
  have := eq_of_small y5 (hW.small ..) (by rw [abs_le]; omega)
  simp only [Soft.attend, top]
  generalize spell _ (A.top + tieBits B) A.m = M at *
  generalize ∑ r ∈ range (τ + 1), A.weight (T - S r) = total at *
  have := abs_le.1 (abs_mul_le (x := 2 * M - A.near) (y := 2 * total) (A := 2 ^ 31) (B := 2 ^ 47) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
  rw [abs_le] at hσ
  have y3 := zero_of_le y3 (by omega) (by omega)
  rw [(floor_eq (q := M) (r := spell _ (A.top + tieBits B + A.m) A.rest) (by linarith) (by omega) (by omega)).1]
  have := abs_le.1 (abs_mul_le (x := M) (A := 2 ^ 30) (by rw [abs_le]; omega) b2)
  have := r.spell 0 A.shift; have := two_pow_le (Nat.sub_le A.shift 1); have := two_pow_pos (A.shift - 1)
  have u : |W ⟨.cell, i, "o/value"⟩ (a :: s :: t :: (H.map e ++ C.map e)) + 128| ≤ 2 ^ 15 := by rw [abs_le]; omega
  have := abs_le.1 (abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le p) u)
  have := zero_of_le z (by omega) (by omega)
  have q := round_eq r (sub_eq_zero.1 this).symm
  exact ⟨q, q ▸ u⟩
end Soft
end KL.Ten
