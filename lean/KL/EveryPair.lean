-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryPair.lean: what a piece lays under a level is forced. -/
import KL.EverySums
namespace KL.Every.Device
open Finset Function Spec Ints
open Nemotron hiding cell
open Llama (pA cA)
open Ten (Dims gA hA)
open Ten (Soft)
variable {D : Device} {Z : Site} {W W' : World} {e : Env} {i k : ℕ} {pieces : List Piece} {q : Piece} {A : Soft} {t : Cell} {x : ℤ}
theorem curve_ok (ok : D.ok) (own) : ({ D.curve own with m := 0, rest := 0 } : Soft).ok := (of_decide_eq_true ok).1.1 own
theorem curve_same (D : Device) (own) : (D.curve own).weight = D.soft.weight ∧ (D.curve own).cells = D.soft.cells ∧ (D.curve own).octave = D.soft.octave := by cases own <;> exact ⟨rfl, rfl, rfl⟩
theorem cells_ok (ok : D.ok) (h : D.join.isSome) : ∃ c, D.soft.cells = some c ∧ c.marksOctave ∧ 0 ≤ c.step 0 * c.factor 0 ∧ ∀ x ∈ c.weights, 0 ≤ x := by
  obtain ⟨J, m⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨c, a, b⟩ := (Option.any_eq_true ..).1 ((of_decide_eq_true ok).2 J m).2
  exact ⟨c, a, of_decide_eq_true b⟩
theorem plain_ok (ok : D.ok) : D.plain.ok := have o := (of_decide_eq_true ok).1; decide_eq_true ⟨⟨o.1, o.2.1, o.2.2.1, o.2.2.2.1, .inr rfl⟩, nofun⟩
theorem weight_nonneg (ok : D.ok) (h : D.join.isSome) (hx : 0 ≤ x) : 0 ≤ D.soft.weight x := by
  obtain ⟨c, a, -, b, d⟩ := cells_ok ok h; have o := (of_decide_eq_true (curve_ok ok true)).1
  simp only [curve, if_true, a, Soft.shaped, Soft.weight, Soft.step, Soft.factor, Option.elim] at o ⊢
  exact hx.eq_or_lt.elim (· ▸ b) fun u => List.forall_mem_cons.2 ⟨le_rfl, d⟩ _ (Cells.listed o u)
theorem code_last {c : Cells} (h : c.marksOctave) : bit (c.code x) (c.size - 1) = if x ≤ 2 ^ (c.cell + 1) then 1 else 0 := by
  obtain ⟨-, a, b⟩ := of_decide_eq_true h; have p := two_pow_pos c.cell
  have n : ((x - 1) / 2 ^ c.cell).toNat < 2 ↔ x ≤ 2 ^ (c.cell + 1) := by rw [Int.toNat_lt' (by omega), Int.ediv_lt_iff_lt_mul p, pow_succ]; omega
  rw [← Cells.test_eq, Cells.test, Cells.code]
  rcases u : c.unit x with _ | u
  · have := List.getElem?_eq_none_iff.1 u; rw [if_neg (show ¬x ≤ _ by omega)]; simp
  · simp only [Option.elim, b (_, ((x - 1) / 2 ^ c.cell).toNat) (List.mem_zipIdx_iff_getElem?.2 u), decide_eq_true_eq, n]
/-- The last plane of the code is set within an octave, which later keys lie beyond. -/
theorem close_laid (ok : ({ A with m := 0, rest := 0 } : Soft).ok) {c} (hc : A.cells = some c) (h : c.marksOctave) (r : Bits (t.bits W e) A.width) (z : Zero (A.entry t) W e) (hx : x = (A.argument t).val W e) :
    t.bits W e (A.mark - 1) = (if x ≤ A.octave then 1 else 0) ∧ (t.bits W e A.late = 1 → A.octave < x) ∧ (0 < x → A.weight x ∈ 0 :: c.weights) := by
  replace ok := (of_decide_eq_true ok).1
  simp only [hc, Soft.shaped, Soft.width, Soft.entry, Soft.argument, Soft.mark, Soft.late, Soft.octave, Soft.weight, Soft.step, Soft.factor, Option.elim] at ok r z hx ⊢
  obtain ⟨a, g, u⟩ := Cells.lays ok r le_rfl z hx; have o := (of_decide_eq_true ok).1; have s := of_decide_eq_true h
  refine ⟨by rw [Nat.add_sub_assoc s.1, u _ (by omega), Cells.above, Cells.upper, if_pos (by omega), code_last h], fun m => ?_, Cells.listed ok⟩
  rw [Cells.width] at r
  have := r.spell 0 (A.far - 1); have p := two_pow_pos c.cell
  have y : 2 ^ (c.cell + c.pins) ≤ c.gap x := by
    rw [← g, ← Nat.sub_add_cancel (show 1 ≤ A.far by omega), spell_succ, zero_add, m, mul_one]
    exact (two_pow_le (by omega)).trans (le_add_of_nonneg_left this.1)
  have := (Cells.far ok a.1 (.inl y)).2.2; have := two_pow_pos (c.cell + c.pins); have := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ c.units.length by omega) p.le
  rw [pow_succ]; omega
theorem level_onKey [Dims] {K} (C : Z.Cover K pieces) (m : q ∈ pieces) (hW : Based (Z.data pieces) W) (he : Ok e) {u j} (hu : u ≤ (Z.tile q.own).top) (hj : j < 32) :
    (D.level Z i k q).val W (update (onKey Z q e u j) Z.row (e Z.row)) = (D.level Z i k q).val W e := by
  unfold level; split_ifs; · simp [onLine, onKey]
  rw [val_toRows C m hW he, val_toRows C m hW ((onKey_ok he hu hj).update (he _))]; simp [onKey, words, heads, row]
theorem pair_forced [Dims] (ok : D.ok) (C : Z.Cover D.run pieces) (m : q ∈ pieces) (hW : Based (Z.data pieces) W) (h : (D.laid Z i k q).Hold W) (he : Ok e) {S V}
    (R : Rows W D.boost i (e Z.B.card) (e Z.B.slot) (rowAt Z q e) (e gA) (e hA) S V) {ρ} (hρ : (D.level Z i k q).val W e = ρ ∧ |ρ| ≤ 2 ^ 64) :
    let n := 32 * Z.spans; let j := (q.chunks (e q.entry)).2; let l := upTo n (rowAt Z q e) j; let gap r := ρ - S (n * j + r)
    (∀ r ≤ l, 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32 ∧ (D.join.isSome → 0 ≤ D.soft.weight (gap r))) ∧
      (count Z q (D.marked Z i k q)).val W e = ∑ r ∈ range (l + 1), (if gap r = 0 then 1 else 0) ∧
      (D.join.isSome → (count Z q (D.close Z i k q)).val W e = ∑ r ∈ range (l + 1), if gap r ≤ D.soft.octave then 1 else 0) ∧
      (total Z i k q).val W e = ∑ r ∈ range (l + 1), D.soft.weight (gap r) ∧ (mix Z i k q).val W e = ∑ r ∈ range (l + 1), D.soft.weight (gap r) * V (n * j + r) (e pA) (e cA) := by
  intro n j l gap
  have ok' := curve_ok ok q.own; obtain ⟨s1, s2, s3⟩ := curve_same D q.own; have ce := abs_le.1 (show |(D.curve q.own).ceiling| ≤ _ from (of_decide_eq_true ok').2.2.2.2.1); have la := lastAt_le C m he; have hρ' := abs_le.1 hρ.2
  have entry (u) (hu : u ≤ (Z.tile q.own).top) (hs : (Z.spot q.own u).1 = e Z.row) (c) (hc : c < 32) : let r := keyAt Z q u c; let e' := onKey Z q e u c
      (onTile Z i k q "piece/P").val W e' = (if r ≤ lastAt Z q e then D.soft.weight (gap r) else 0) ∧ (D.marked Z i k q).val W e' = (if r ≤ lastAt Z q e then if gap r = 0 then 1 else 0 else 0) ∧
      (D.join.isSome → (D.close Z i k q).val W e' = if r ≤ lastAt Z q e then if gap r ≤ D.soft.octave then 1 else 0 else 0) ∧
      (r ≤ lastAt Z q e → 0 ≤ gap r ∧ |D.soft.weight (gap r)| ≤ 2 ^ 32 ∧ (D.join.isSome → 0 ≤ D.soft.weight (gap r))) := by
    intro r e'
    have he' : Ok e' := onKey_ok he hu hc
    obtain ⟨b, z⟩ := tab_at ((h _ he').of_all (.head _))
    have y : Zero _ W _ := ((h _ he').of_all (.tail _ (.head _))).zero
    obtain ⟨z, ze⟩ := zero_append.1 z
    obtain ⟨g, ⟨c1, c2⟩, ⟨f1, f2⟩, mk, lt⟩ := Soft.laid ok' b ze rfl
    change (Soft.stepOf (D.curve q.own) _).val W e' = (D.curve q.own).step ((Soft.argument (D.curve q.own) _).val W e') at c1
    change (Soft.factorOf (D.curve q.own) _).val W e' = (D.curve q.own).factor ((Soft.argument (D.curve q.own) _).val W e') at f1
    change |(D.curve q.own).step ((Soft.argument (D.curve q.own) _).val W e')| ≤ _ at c2
    change |(D.curve q.own).factor ((Soft.argument (D.curve q.own) _).val W e')| ≤ _ at f2
    change Cell.bits _ W e' (D.curve q.own).mark = if (Soft.argument (D.curve q.own) _).val W e' = 0 then 1 else 0 at mk
    change Cell.bits _ W e' (D.curve q.own).late = 0 ∨ Cell.bits _ W e' (D.curve q.own).late = 1 ∧ (D.curve q.own).step ((Soft.argument (D.curve q.own) _).val W e') = 0 ∧ (Soft.argument (D.curve q.own) _).val W e' ≠ 0 at lt
    change 0 ≤ (Soft.argument (D.curve q.own) _).val W e' ∧ (Soft.argument (D.curve q.own) _).val W e' ≤ _ at g
    have cl (J : D.join.isSome) := let ⟨c, a, d⟩ := cells_ok ok J
      have v := close_laid ok' (s2.trans a) d.1 b ze rfl
      And.intro (And.intro v.1 v.2.1) (show 0 ≤ (D.curve q.own).weight _ from g.1.eq_or_lt.elim (fun u => by rw [← u, s1]; simpa [Soft.weight, Soft.step, Soft.factor, a] using d.2.1) fun u => List.forall_mem_cons.2 ⟨le_rfl, d.2.2⟩ _ (v.2.2 u))
    have tu : e' (Z.tile q.own) = u := by simp [e', onKey]
    have sc := val_score (D := D) (i := i) C m hW he'
    have un (x) := val_under (x := x) C m hW he'
    have lv := level_onKey (D := D) (i := i) (k := k) C m hW he hu hc
    simp only [tu, hs] at sc un
    have sc : r ≤ lastAt Z q e → (D.score Z i q).val W e' = S (n * j + r) ∧ |S (n * j + r)| ≤ 2 ^ 126 := fun v => by
      have := R.score (n * j + r) (by simp only [n, j]; omega)
      exact ⟨sc.trans (.trans (by simp [e', onKey, rowAt, n, j, r]) this.1), this.2⟩
    simp only [zero_cons, Ex.val_sub, Ex.val_mul, c1, f1, Cell.val_plane, mk, close, s3] at y cl ⊢
    have key : if r ≤ lastAt Z q e then ((D.curve q.own).argument (table Z i k q)).val W e' = gap r else (table Z i k q).bits W e' (D.curve q.own).late = 1 := by
      by_cases own : q.own
      · have lt' := val_later C m hW he' own
        simp only [tu, hs] at lt'
        rw [show lastAt Z q _ = lastAt Z q e by simp [lastAt, rowAt, e', onKey], show e' Axis.key = c by simp [e', onKey]] at lt'
        rw [if_pos own] at z
        simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, un, lt', show Ex.val W _ (update e' _ _) = _ from lv, hρ.1, Cell.val_plane] at z
        split_ifs at z ⊢ with v
        · have s := sc v; have := abs_le.1 s.2; rw [s.1] at z; have := zero_of_le z.1 (by omega) (by omega); simp only [gap]; omega
        · have := zero_of_le z.2.1 (by omega) (by omega); omega
      · have a := Site.spot_le C.ok hu; have v : r ≤ lastAt Z q e := by rw [lastAt_eq C m he, if_neg own]; simp only [r, keyAt]; omega
        rw [if_neg own] at z
        simp only [zero_cons, Ex.val_sub, un, show Ex.val W _ (update e' _ _) = _ from lv, hρ.1] at z
        have s := sc v; have := abs_le.1 s.2; rw [s.1] at z; have := zero_of_le z.1 (by omega) (by omega); simp only [gap, if_pos v]; omega
    generalize ((D.curve q.own).argument (table Z i k q)).val W e' = x at *
    have P' := abs_mul_le c2 f2
    have P := y.2.2.2.1
    rw [eq_of_small y.1 (hW.small ..) (c2.trans (by norm_num)), eq_of_small y.2.1 (hW.small ..) (f2.trans (by norm_num))] at P
    have P := eq_of_small P (hW.small ..) (P'.trans (by norm_num))
    have tp := eq_of_small y.2.2.1 (by unfold marked; dsimp only; split_ifs <;> exact hW.small ..) (by split_ifs <;> norm_num)
    rw [← s1, P, tp]
    split_ifs at key with v <;> simp only [v, if_true, if_false]
    · subst key; exact ⟨rfl, rfl, fun J => (cl J).1.1, fun _ => ⟨g.1, P', fun J => (cl J).2⟩⟩
    · exact ⟨mul_eq_zero_of_left (by omega) _, if_neg (by omega), fun J => (cl J).1.1.trans (if_neg ((cl J).1.2 key).not_ge), nofun⟩
  refine ⟨fun r hr => ?_, val_count C m hW he fun u a b c d => (entry u a b c d).2.1, fun J => val_count C m hW he fun u a b c d => (entry u a b c d).2.2.1 J,
    val_total C m hW he fun u a b c d => (entry u a b c d).1, (val_mix (F := fun r => D.soft.weight (gap r)) C m hW he fun u a b c d => (entry u a b c d).1).trans (sum_congr rfl fun r hr => ?_)⟩
  · obtain ⟨u, a, b, c⟩ := key_onto C m he hr
    have := (entry u a b _ (Nat.mod_lt r (by omega))).2.2.2
    rw [c] at this; exact this hr
  · rw [(R.value _ (by have : r < lastAt Z q e + 1 := mem_range.1 hr; omega) _ (Nat.lt_succ_of_le (he pA)) _ (Nat.lt_succ_of_le (he cA))).1]

/-! ## One setting -/
section
/-- What reads no stored tensor under these keys has the same value. -/
theorem apart {key ixs w keys zero within} (same : ∀ u ∉ (tab (cell i key ixs) w keys zero within).cell.table :: (tab (cell i key ixs) w keys zero within).inner, W' u = W u) (x : Ex)
    (h : ∀ u ∈ x.names, u.kind = .cell → u.key ∉ key :: keys) (e) : x.val W' e = x.val W e := x.val_congr e fun u m => same u fun q => by
  have := h u m; simp only [tab, cell, List.mem_cons, List.mem_map] at q; rcases q with rfl | ⟨_, _, rfl⟩ <;> simp_all
variable {X : Data} {Format : Tensors → Prop}
theorem scores_one [Dims] (ok : D.ok) : (D.scores Z i k q).One X Format := by
  intro W W' e _ _ _ _ same h h' j hj
  have ok' := curve_ok ok q.own; have d := Site.names_data (Z := Z) (own := q.own) (q := q) (j := 0) (k := 0)
  simp only [List.forall_mem_cons] at d
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := d
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  obtain ⟨z, ze⟩ := zero_append.1 z
  obtain ⟨z', ze'⟩ := zero_append.1 z'
  have g : 0 ≤ ((D.curve q.own).argument (table Z i k q)).val W e ∧ ((D.curve q.own).argument (table Z i k q)).val W e ≤ _ := (Soft.laid ok' r ze rfl).1
  have g' : 0 ≤ ((D.curve q.own).argument (table Z i k q)).val W' e ∧ ((D.curve q.own).argument (table Z i k q)).val W' e ≤ _ := (Soft.laid ok' r' ze' rfl).1
  have lv : ∀ u ∈ (D.level Z i k q).names, u.kind = .cell → u.key ∉ ["piece/scores"] := by
    unfold level; split_ifs <;> simp +contextual [onLine, toRows, or_imp, d4]
  have sc := apart same (D.score Z i q) (by simp +contextual [score, toRows, ofKeys, or_imp, d1, d4, d5]) e
  have un (c) := apart same (.sum Z.row (Z.inRow q.own * (D.level Z i k q - .num c))) (by simpa +contextual [or_imp, d2] using lv) e
  have un' := apart same (.sum Z.row (Z.inRow q.own * D.level Z i k q)) (by simpa +contextual [or_imp, d2] using lv) e
  have lt := apart same Z.later (by simp +contextual [d3]) e
  refine Soft.unique ok' r r' ze ze' (show ((D.curve q.own).argument (table Z i k q)).val W' e = ((D.curve q.own).argument (table Z i k q)).val W e from ?_) hj
  split_ifs at z z' <;> simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, sc, un, un', lt] at z z' <;>
    have := zero_of_le (z.1.sub z'.1) (by omega) (by omega) <;> omega
theorem output_one [Dims] (ok : D.ok) : (D.output Z i).One X Format := by
  intro W W' e _ _ _ _ same h h' j hj
  obtain ⟨r, z⟩ := tab_at h
  obtain ⟨r', z'⟩ := tab_at h'
  have f : ∀ u ∈ (D.factor Z).names, u.kind = .data := by
    unfold factor; cases D.join; exacts [nofun, Site.names_data (Z := Z) (own := true) (q := default) _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))]
  have a : D.soft.shift ≤ 60 := (of_decide_eq_true (curve_ok ok true)).2.2.2.2.2.2.2.2
  have b : D.more ≤ 30 := by
    unfold more; rcases u : D.join with _ | J; · simp
    have := ((of_decide_eq_true ok).2 J u).1; simp only [Option.elim]; omega
  simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, val_pow2, apart same (held i "mix" _) (by simp), apart same (held i "o/value" _) (by simp), apart same (D.factor Z) (by simp +contextual [f]),
    apart same ((words Z i).number (D.soft.top + D.ties) D.soft.m) fun u m _ => by simp [names_number m, words, heads, cell]] at z z'
  simp only [Cell.val_number] at z z'
  have := two_pow_le (show D.soft.shift + D.more ≤ 90 by omega); have := r.spell 0 (D.soft.shift + D.more); have := r'.spell 0 (D.soft.shift + D.more)
  have := zero_of_le (z.1.sub z'.1) (by omega) (by omega)
  exact (r.inj (k := j) r' (first := 0) (n := D.soft.shift + D.more) (by omega) (by omega) (by rwa [zero_add]) :)
end
theorem tabs_one [Dims] (ok : D.ok) {X Format} : ∀ T ∈ D.tabs Z i pieces, T.One X Format :=
  List.forall_mem_cons.2 ⟨output_one ok, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => scores_one ok, by
    unfold leading; split; exacts [nofun, List.forall_mem_singleton.2 (scores_one (plain_ok ok))]⟩⟩
end KL.Every.Device
