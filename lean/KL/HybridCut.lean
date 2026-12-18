-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridCut.lean: a cut's rules force its step and the code, and can be met. After SuperCut and SuperFillCut. -/
import KL.HybridKit
import KL.SuperFillCut
namespace KL.Super.Hybrid
open Finset Function Spec Super.Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries
variable {W W' : World} {B : Batch} {a s n : ℕ} {e : Env} {u : Ex} {S : Site} {ε Y H : ℤ}
def Site.ok (S : Site) : Prop := S.C.ok ∧ S.C.width = S.axis.top + 1 ∧
  (S.X.low ≤ 12 ∧ S.X.held ≤ 10 ∧ 0 < S.X.held ∧ S.X.excess ≤ 14 ∧ S.X.low + S.X.held ≤ 14 ∧ 0 ≤ S.X.middle ∧ S.X.middle ≤ 2 ^ 14) ∧ 4 ≤ S.axis.name
theorem root_iff (g : S.grain.val W e = S.C.grain * S.C.width) : (S.root B u).At W e ↔ (S.C.root (S.words B "root") u).At W e := by
  constructor <;> exact fun h => ⟨by simpa only [Site.root, Cut.root, padded, laid, List.forall_mem_append, List.forall_mem_cons, Ex.val_sub, Ex.val_mul, Ex.val_num, g] using h.zero, h.bits, h.within⟩
/-- The code has bits, and x is its form. -/
def Site.Coded (S : Site) (B : Batch) (W : World) (e : Env) : Prop := let n := S.X.low + S.X.held; Bits ((S.value B).bits W e) n ∧ (S.x B).val W e = spell ((S.value B).bits W e) 0 n - S.X.middle
def Site.Pins (S : Site) (B : Batch) (W : World) (e : Env) (r : Row) : Prop := spell ((S.value B).bits W e) 0 (S.X.low + S.X.held) = r.code (e S.axis) ∧
  (S.step B).val W e = r.step ∧ |r.step| ≤ 2 ^ (S.C.cap + 1) ∧ (S.marker B).val W e = r.marker ∧ 0 ≤ r.marker ∧ r.marker ≤ 1
theorem forms_val {K : Code} {t v} {r : Row} {c} (k : K.ok n) (b : Bits (t.bits W e) n) (h : spell (t.bits W e) 0 n = r.code c) (i : e v < K.forms.length) : (forms K t v).val W e = r.feature K (e v) c := by
  rw [Row.feature, ← weigh_congr (b := t.bits W e) (first := K.first) _ fun j hj => by have := (k.form i).1; simpa [← h] using b.bit_spell (first := 0) (n := n) (k := K.first + j) (by omega)]
  simp [forms, i]
/-- What the box takes off, in steps of its held bits. -/
def _root_.KL.Super.Box.over (X : Box) (a : ℤ) : ℤ := let q := (a + X.middle) / 2 ^ X.low; q - max 0 (min q (2 ^ X.held - 1))
def Site.Over (S : Site) (B : Batch) (W : World) (e : Env) (ε : ℤ) (V : ℕ → ℤ) : Prop := let d := S.C.step ε V
  (taken (S.left B) S.C.shift S.X.held S.X.excess).val W e = S.X.over (S.C.value ε V (e S.axis)) ∧ spell ((S.words B "root").bits W e) (S.C.cap + 1) S.C.top = d - min d (2 ^ (S.C.cap + 1) - 1)
theorem cut_lays (ho : S.ok) {V : ℕ → ℕ → ℤ} {ε E} (g : ∀ e, S.grain.val W e = S.C.grain * S.C.width) (value : ∀ e, In B a s n e → S.Coded B W e) (small : ∀ n l, 2 * |W n l| < prime) (hold : (S.rules B u ε).Hold W) (hε : ∀ e, ε.val W e = E) (hE : 0 ≤ E ∧ E ≤ 2 ^ 100)
    (hu : ∀ e, In B a s n e → u.val W e = V (row B e) (e S.axis) ∧ |V (row B e) (e S.axis)| ≤ 2 ^ 56) (e) (he : In B a s n e) : S.Pins B W e (S.C.row S.X E (V (row B e))) ∧ S.Over B W e E (V (row B e)) := by
  obtain ⟨o, c0, ⟨x0, x1, x2, x3, x4, x5, x6⟩, n0⟩ := ho
  have c1 := o.1; have c5 := o.2.2.1
  have rest (e) (he : In B a s n e) := laid_at ((hold e he.ok).of_all (.head _))
  have more (e) (he : In B a s n e) {R} := ((hold e he.ok).of_all (.tail _ (.head _))).of_all (R := R)
  have sums (e) (he : In B a s n e) : (S.sums B).val W e = V (row B e) (e S.axis) ∧ |V (row B e) (e S.axis)| ≤ 2 ^ 56 :=
    have v := hu e he; ⟨eq_of_small (by simpa [v.1] using (more e he (.tail _ (.tail _ (.head _)))).zero _ (.head _)) (small ..) (by omega), v.2⟩
  have root (e) (he : In B a s n e) := by
    have k (j) (hj : j ∈ range (S.axis.top + 1)) := sums _ (he.update (Nat.le_of_lt_succ (mem_range.1 hj)) n0)
    simp only [update_self, row_update (v := S.axis) (by omega) (by omega)] at k
    have l := abs_le.1 (abs_sum_le (n := S.C.width) fun j hj => abs_mul_le (k j (mem_range.2 (c0 ▸ hj))).2 (k j (mem_range.2 (c0 ▸ hj))).2); have := o.2.2.2.2.2.1
    exact Cut.root_forces o (d := S.C.step E (V (row B e))) ((root_iff (g e)).1 (more e he (.head _))) (by rw [Ex.val_add, hε, Ex.val_sum, c0]; exact congrArg (· + E) (sum_congr rfl fun j hj => by rw [Ex.val_mul, (k j hj).1])) (add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) hE.1) (by omega) rfl
  refine And.imp (fun k => ⟨k, by have := (root e he).2; simp only [Site.step, Site.marker, Cut.row, Cell.val_number, Cell.val_plane]; omega⟩)
    (fun k => ⟨k, by have := root e he; simp only [Cut.full, Ex.val_add, Cell.val_number] at this; omega⟩) ?_
  focus
    have f := Cut.factor_forces o (more e he (.tail _ (.head _))) (root e he).1
    obtain ⟨b, z⟩ := rest e he
    obtain ⟨v, x2⟩ := value e he
    have v1 := spell_le v 0 (S.X.low + S.X.held) 14; have v2 := v.spell S.X.low S.X.held; have v3 := (spell_cut v 0 (S.X.low + S.X.held) S.X.low).1
    simp only [List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number, Cell.val_plane, (sums e he).1] at z f
    obtain ⟨z1, z3, z4, -⟩ := z
    obtain ⟨k1, k2⟩ := box_lay b z1 (by omega) (by omega)
    have b1 := b.spell 0 S.C.shift; have b2 := b.spell S.C.shift S.X.held
    have p1 := two_pow_le x1; have p2 := two_pow_le x3; have p3 := two_pow_le c5; have p4 := two_pow_le x0; have p5 := two_pow_pos S.C.shift; have p6 := two_pow_pos S.X.low
    rw [f.1, x2] at z4; rw [sub_eq_zero.1 (zero_of_le z3 (by omega) (by omega))] at k2
    generalize (taken ..).val W e = G at *
    have m1 := abs_le.1 (abs_mul_le (x := 2 ^ S.C.shift) (y := spell ((S.value B).bits W e) 0 (S.X.low + S.X.held) - S.X.middle) (A := 2 ^ 45) (B := 2 ^ 14) (abs_le.2 (by omega)) (abs_le.2 (by omega)))
    have m2 := abs_le.1 (abs_mul_le (abs_mul_le (x := 2 ^ S.C.shift) (y := 2 ^ S.X.low) (A := 2 ^ 45) (B := 2 ^ 12) (abs_le.2 (by omega)) (abs_le.2 (by omega))) (k1.trans p2))
    have m3 := abs_le.1 (abs_mul_le (sums e he).2 (f.2.trans (two_pow_le (show _ ≤ 46 by omega))))
    have e4 := zero_of_le z4 (by omega) (by omega)
    suffices y : S.C.value E (V (row B e)) (e S.axis) + S.X.middle = _ + 2 ^ S.X.low * G from have t := (v3.trans (by simp)).symm
      ⟨(box_eq t k2 y).symm, by rw [Box.over, y, Int.add_mul_ediv_left _ _ p6.ne', ← t, ← k2, add_sub_cancel_left]⟩
    rw [Cut.value, near_eq (q := spell ((S.value B).bits W e) 0 (S.X.low + S.X.held) - S.X.middle + 2 ^ S.X.low * G) (by linarith) b1.1 b1.2]; ring
theorem cut_forces (ho : S.ok) {V : ℕ → ℕ → ℤ} {ε E} (g : ∀ e, S.grain.val W e = S.C.grain * S.C.width) (value : ∀ e, In B a s n e → S.Coded B W e) (small : ∀ n l, 2 * |W n l| < prime) (hold : (S.rules B u ε).Hold W) (hε : ∀ e, ε.val W e = E) (hE : 0 ≤ E ∧ E ≤ 2 ^ 100)
    (hu : ∀ e, In B a s n e → u.val W e = V (row B e) (e S.axis) ∧ |V (row B e) (e S.axis)| ≤ 2 ^ 56) (e) (he : In B a s n e) : S.Pins B W e (S.C.row S.X E (V (row B e))) := (cut_lays ho g value small hold hε hE hu e he).1
theorem rest_one {D F} (ho : S.ok) (apart : S.code ≠ S.name "rest" ∧ S.out ≠ S.name "rest") : (S.rest B).One D F := one_of fun W W' e H => by
    obtain ⟨o, c0, ⟨x0, x1, x2, x3, x4, x5, x6⟩, n0⟩ := ho
    have c5 := o.2.2.1
    have o (k ixs) (hk : k ≠ S.name "rest") := H.outer (.leaf k ixs) (by simp [Ex.names, Site.left, hk])
    have f (k ixs f n) (hk) : spell (Cell.bits (W := W') (e := e) ⟨k, ixs⟩) f n = spell (Cell.bits (W := W) (e := e) ⟨k, ixs⟩) f n := spell_congr fun j _ => o k (.num _ :: _) hk
    have q (r) (m) := dvd_sub (H.zero' r m) (H.zero r m)
    simp only [List.forall_mem_cons, Site.x, Site.words, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number, Cell.val_plane, Site.sums, o (S.name "sums") _ (by simp [Site.name]), f (S.name "factor") _ _ _ (by simp [Site.name]), o _ _ apart.2] at q
    obtain ⟨-, q1, q2, -⟩ := q
    rw [show spell ((S.value B).bits W' e) _ _ = spell ((S.value B).bits W e) _ _ from f _ _ _ _ apart.1] at q1
    have g (b : ℕ → ℤ) (h : Bits b (S.C.shift + S.X.held + S.X.excess)) := And.intro (h.spell 0 S.C.shift) (spell_le h S.C.shift S.X.held 10)
    have g1 := g _ H.bits; have g2 := g _ H.bits'
    have p2 := two_pow_le x3; have p3 := two_pow_le c5; have p4 := two_pow_le x0; have p5 := two_pow_pos S.C.shift; have p6 := two_pow_pos S.X.low
    have m {y : ℤ} (hy : |y| ≤ 2 ^ S.X.excess) := abs_le.1 (abs_mul_le (abs_mul_le (x := 2 ^ S.C.shift) (y := 2 ^ S.X.low) (A := 2 ^ 45) (B := 2 ^ 12) (abs_le.2 (by omega)) (abs_le.2 (by omega))) (hy.trans p2))
    have m1 := m (box_lay H.bits (H.zero _ (.head _)) (by omega) le_rfl).1; have m2 := m (box_lay H.bits' (H.zero' _ (.head _)) (by omega) le_rfl).1
    have last := box_same H.bits H.bits' (by have := zero_of_le q1 (by omega) (by omega); omega) (hc := x2) (hw := le_rfl)
    generalize (taken ..).val W e = G, (taken ..).val W' e = G' at *
    have e2 := zero_of_le q2 (by omega) (by omega)
    have u := floor_eq (q := 2 ^ S.X.low * G) rfl g1.1.1 g1.1.2
    have u' := floor_eq (q := 2 ^ S.X.low * G') (x := spell ((S.left B).bits W e) 0 S.C.shift + 2 ^ S.C.shift * (2 ^ S.X.low * G)) (by linarith) g2.1.1 g2.1.2
    exact (same_of H.bits H.bits' _ _ (u'.2.symm.trans u.2)).trans (last (mul_left_cancel₀ p6.ne' (u'.1.symm.trans u.1)))
def Site.keys (S : Site) : List String := ["rest", "root", "factor", "sums"].map (S.scope ++ ·)
/-- The excess over the box has its bits. The row's length is under Y + H. -/
def Site.boxed (S : Site) (Y H : ℤ) : Prop := let C := S.C; C.grain * C.width * (2 * 2 ^ C.top) ≤ (2 : ℤ) ^ C.room ∧
  (0 ≤ Y ∧ 0 ≤ H ∧ C.grain * C.width * (2 ^ C.top) ^ 2 ≤ (2 ^ C.shift * Y) ^ 2 ∧ C.width ≤ 4 * H ^ 2) ∧
  -2 ^ S.X.excess < (S.X.middle - (Y + H)) / 2 ^ S.X.low ∧ (Y + H + S.X.middle) / 2 ^ S.X.low - (2 ^ S.X.held - 1) < 2 ^ S.X.excess
theorem Site.fill (ho : S.ok) (hb : S.boxed Y H) (V : ℕ → ℕ → ℕ → ℕ → ℤ) (hε : 0 ≤ ε) (fits : ∀ a s t, S.C.Fits ε (V a s t)) {v : Ex} :
    Fills (KeyedAt S.layer S.keys) fun W => (∀ e, Ok e → u.val W e = V (e B.card) (e B.slot) (row B e) (e S.axis)) → (∀ e, v.val W e = ε) → (∀ e, S.grain.val W e = S.C.grain * S.C.width) →
      (∀ e, Ok e → S.Coded B W e ∧ spell ((S.value B).bits W e) 0 (S.X.low + S.X.held) = (S.C.row S.X ε (V (e B.card) (e B.slot) (row B e))).code (e S.axis)) → (S.rules B u v).Hold W := by
  obtain ⟨o, c0, ⟨x0, x1, x2, x3, x4, x5, x6⟩, n0⟩ := ho
  obtain ⟨hr, k1, k2, k3⟩ := hb
  let hi (x : ℤ) := (x + S.X.middle) / 2 ^ S.X.low; let top (x : ℤ) := max 0 (min (hi x) (2 ^ S.X.held - 1))
  refine (fills_all [(S.scope ++ "rest", fun | [a, s, t, c] => remainder S.C.shift (V a s t c * (2 ^ S.C.top / S.C.step ε (V a s t))) :: boxing S.X.held S.X.excess (hi (S.C.value ε (V a s t) c)) [] | _ => []),
    (S.scope ++ "root", fun | [a, s, t] => S.C.roots ε (V a s t) | _ => []), (S.scope ++ "factor", fun | [a, s, t] => divided (S.C.top + 1) S.C.top (2 ^ S.C.top) (S.C.step ε (V a s t)) | _ => [])]
    [(S.scope ++ "sums", fun | [a, s, t, c] => V a s t c | _ => 0)] (by simp)).imp fun W ⟨T, U⟩ hu hv' hg hc e he => ?_
  simp only [List.forall_mem_cons] at T U
  have lt {e} (he : Ok e) : e S.axis < S.C.width := by have := he S.axis; omega
  have sums {e} (he : Ok e) : (S.sums B).val W e = V (e B.card) (e B.slot) (row B e) (e S.axis) := by
    rw [Site.sums, Ex.val_leaf, vals_tok]; exact U.1 _ ((fits ..).1 _ (lt he))
  have sq : (Ex.sum S.axis (S.sums B * S.sums B)).val W e = S.C.squares (V (e B.card) (e B.slot) (row B e)) := by
    rw [Ex.val_sum, Cut.squares, c0]
    exact sum_congr rfl fun c hc => by rw [Ex.val_mul, sums (ok_at he hc), update_self, row_update (by omega) (by omega), update_other (by simp; omega), update_other (by simp; omega)]
  obtain ⟨b1, s2, s6⟩ := T.1 (S.left B) e _ rfl (vals_tok _)
  obtain ⟨b2, s3⟩ := T.2.1 (S.words B "root") e _ rfl (vals_tok _)
  obtain ⟨b3, s4⟩ := T.2.2.1 (S.words B "factor") e _ rfl (vals_tok _)
  obtain ⟨⟨b4, x⟩, s5⟩ := hc e he
  rw [s5] at x
  have f := Super.Cut.step_lt o.2.2.2.2.1 hε (fits (e B.card) (e B.slot) (row B e)); have v' := hu e he; have y := sums he
  simp only [List.map] at s3 s4
  generalize V (e B.card) (e B.slot) (row B e) = R at *
  have l := abs_le.1 (entry_le (by omega) (S.C.length o.2.2.2.2.1 hε R k1) (lt he)); have d0 := (S.C.step_is o.2.2.2.2.1 hε R).1; have p0 := two_pow_pos S.C.top
  obtain ⟨r1, L⟩ := Cut.root_of o hε hr f b2 s3 ((Ex.val_add ..).trans (congrArg₂ _ sq (hv' e)))
  obtain ⟨r2, q⟩ := divide_of (n := .num (2 ^ S.C.top)) s4 rfl L p0.le d0 f.le (by rw [pow_succ]; nlinarith)
  have g := two_pow_pos S.X.low; have p1 := two_pow_pos S.X.held; have p3 := two_pow_le x4
  have h0 := k2.trans_le (Int.ediv_le_ediv g (show _ ≤ S.C.value ε R (e S.axis) + S.X.middle by omega)); have h1 := Int.ediv_le_ediv g (show S.C.value ε R (e S.axis) + S.X.middle ≤ Y + H + S.X.middle by omega)
  have m0 := Int.emod_nonneg (S.C.value ε R (e S.axis) + S.X.middle) g.ne'; have m1 := Int.emod_lt_of_pos (S.C.value ε R (e S.axis) + S.X.middle) g; have m2 := Int.mul_ediv_add_emod (S.C.value ε R (e S.axis) + S.X.middle) (2 ^ S.X.low)
  have m3 := mul_le_mul_of_nonneg_left (show top (S.C.value ε R (e S.axis)) ≤ 2 ^ S.X.held - 1 by simp only [top]; omega) g.le; have m4 := mul_nonneg g.le (le_max_left 0 (min (hi (S.C.value ε R (e S.axis))) (2 ^ S.X.held - 1)))
  have cd : S.X.code (S.C.value ε R (e S.axis)) = 2 ^ S.X.low * top (S.C.value ε R (e S.axis)) + (S.C.value ε R (e S.axis) + S.X.middle) % 2 ^ S.X.low := rfl
  simp only [remainder, zero_add] at s2 s6
  obtain ⟨z, s7, s8⟩ := box_of b1 s6 x2 ⟨h0, by simp only [hi]; omega⟩
  replace s2 : spell _ _ S.C.shift = _ % _ := s2 (Int.emod_nonneg _ (two_pow_pos _).ne') (Int.emod_lt_of_pos _ (two_pow_pos _))
  have hv : spell ((S.value B).bits W e) S.X.low S.X.held = top (S.C.value ε R (e S.axis)) := by
    have := (spell_cut b4 0 (S.X.low + S.X.held) S.X.low).1
    rw [s5, zero_add, Nat.add_sub_cancel_left] at this; rw [← this]; exact (floor_eq (cd.trans (add_comm ..)) m0 m1).1
  refine .all (List.forall_mem_cons.2 ⟨laid_of b1 nofun ?_, List.forall_mem_singleton.2 (.all (List.forall_mem_cons.2 ⟨(root_iff (hg e)).2 r1, List.forall_mem_cons.2 ⟨padded_of b3 (by simpa using s4.2.2.2) r2,
    List.forall_mem_singleton.2 ⟨by simp [y, v'], nofun, nofun⟩⟩⟩))⟩)
  · have k := Int.mul_ediv_add_emod (R (e S.axis) * (2 ^ S.C.top / S.C.step ε R) + 2 ^ S.C.shift / 2) (2 ^ S.C.shift)
    rw [← near, ← Cut.value] at k
    simp only [List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number, Cell.val_plane, s2, z, s7, s8, hv, x, y, q, Cut.row, cd,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and]
    exact ⟨sub_self _, by linear_combination k + 2 ^ S.C.shift * m2⟩
end KL.Super.Hybrid
