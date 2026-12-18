-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperBounds.lean: no row is long, and what the bounds on lines give. -/
import KL.SuperKit
import KL.NemFillKit
import KL.NemFormat
namespace KL.Super
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries
open Nemotron.Axis
variable {w : Layer} {L : List Weight} {ρ : Row} {l : List ℕ} {C : Cut} {V : ℕ → ℤ} {ε : ℤ}

def Cut.squares (C : Cut) (V : ℕ → ℤ) : ℤ := ∑ c ∈ range C.width, V c * V c
theorem Cut.step_is (ho : 0 < C.grain * C.width) (hε : 0 ≤ ε) (V) : let g : ℤ := C.grain * C.width; 0 < C.step ε V ∧ g * ((C.step ε V - 1) * (C.step ε V - 1)) ≤ C.squares V + ε ∧ C.squares V + ε < g * (C.step ε V * C.step ε V) := by
  have g : (0 : ℤ) < C.grain * C.width := by exact_mod_cast ho
  have q : 0 ≤ C.squares V := sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := (C.squares V + ε) / (C.grain * C.width)) (Int.ediv_nonneg (add_nonneg q hε) g.le)
  have l := Nat.lt_succ_sqrt m; have l' := Nat.sqrt_le m
  have st : C.step ε V = m.sqrt + 1 := by rw [Cut.step, ← Cut.squares, hm, Int.sqrt, Int.toNat_natCast]
  zify at l l'; rw [← hm, ← st, Int.ediv_lt_iff_lt_mul g] at l; rw [← hm, Int.le_ediv_iff_mul_le g] at l'
  exact ⟨by omega, by rw [st, add_sub_cancel_right, mul_comm]; exact l', by rwa [mul_comm]⟩
/-- Rounding lengthens a row by at most half a unit in each entry. -/
theorem near_scaled {n k : ℕ} {x : ℕ → ℤ} {s Y H : ℤ} (hY : 0 ≤ Y) (hH : 0 ≤ H) (h : s ^ 2 * ∑ c ∈ range n, x c ^ 2 ≤ (2 ^ k * Y) ^ 2) (hn : s ^ 2 * n ≤ 4 * H ^ 2) : s ^ 2 * ∑ c ∈ range n, near (x c) k ^ 2 ≤ (Y + H) ^ 2 := by
  have p := two_pow_pos k
  have d (c) : |2 * (2 ^ k * near (x c) k - x c)| ≤ 2 ^ k := by
    have := Int.mul_ediv_add_emod (x c + 2 ^ k / 2) (2 ^ k); have := Int.emod_nonneg (x c + 2 ^ k / 2) p.ne'; have := Int.emod_lt_of_pos (x c + 2 ^ k / 2) p
    cases k with
    | zero => simp [near]
    | succ k => rw [near, abs_le]; simp only [pow_succ] at *; omega
  have q : ∑ c ∈ range n, (s * (2 * (2 ^ k * near (x c) k - x c))) ^ 2 ≤ (2 * (2 ^ k * H)) ^ 2 :=
    (sum_le_card_nsmul _ _ (s ^ 2 * (2 ^ k) ^ 2) fun c _ => (mul_pow ..).trans_le (mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (d c)).1 (abs_le.1 (d c)).2) (sq_nonneg _))).trans
      (by simp only [card_range, nsmul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg ((2 : ℤ) ^ k))])
  rw [mul_sum, sum_congr rfl fun c _ => (mul_pow s (x c) 2).symm] at h
  have m := abs_le.1 (cauchy (n := n) (f := fun c => s * x c) (g := fun c => s * (2 * (2 ^ k * near (x c) k - x c))) (A := 2 ^ k * Y * (2 * (2 ^ k * H))) (by positivity)
    (by rw [mul_pow]; exact mul_le_mul h q (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)))
  refine le_of_mul_le_mul_left (a := 4 * (2 ^ k) ^ 2) ?_ (by positivity)
  rw [mul_sum, mul_sum, sum_congr rfl (g := fun c => 4 * (s * x c) ^ 2 + 4 * (s * x c * (s * (2 * (2 ^ k * near (x c) k - x c)))) + (s * (2 * (2 ^ k * near (x c) k - x c))) ^ 2) fun c _ => by ring,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  nlinarith [m.2]
theorem near_length {n k : ℕ} {x : ℕ → ℤ} {Y H : ℤ} (hY : 0 ≤ Y) (hH : 0 ≤ H) (h : ∑ c ∈ range n, x c ^ 2 ≤ (2 ^ k * Y) ^ 2) (hn : n ≤ 4 * H ^ 2) : ∑ c ∈ range n, near (x c) k ^ 2 ≤ (Y + H) ^ 2 := by
  simpa using near_scaled (s := 1) hY hH (by simpa using h) (by simpa using hn)
theorem Cut.length (ho : 0 < C.grain * C.width) (hε : 0 ≤ ε) (V) {Y H : ℤ} (h : 0 ≤ Y ∧ 0 ≤ H ∧ C.grain * C.width * (2 ^ C.top) ^ 2 ≤ (2 ^ C.shift * Y) ^ 2 ∧ C.width ≤ 4 * H ^ 2) : ∑ c ∈ range C.width, C.value ε V c ^ 2 ≤ (Y + H) ^ 2 := by
  obtain ⟨d0, -, d2⟩ := C.step_is ho hε V
  refine near_length h.1 h.2.1 (le_trans ?_ h.2.2.1) h.2.2.2
  have f0 : 0 ≤ 2 ^ C.top / C.step ε V := Int.ediv_nonneg (two_pow_pos _).le d0.le; have f1 := Int.ediv_mul_le (2 ^ C.top) d0.ne'
  rw [sum_congr rfl (g := fun c => V c * V c * (2 ^ C.top / C.step ε V) ^ 2) fun c _ => by ring, ← sum_mul, ← Cut.squares]
  calc _ ≤ C.grain * C.width * (C.step ε V * C.step ε V) * (2 ^ C.top / C.step ε V) ^ 2 := mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
    _ = C.grain * C.width * (2 ^ C.top / C.step ε V * C.step ε V) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg f0 d0.le) f1 2) (by positivity)
theorem entry_le {n c} {x : ℕ → ℤ} {A : ℤ} (hA : 0 ≤ A) (h : ∑ c ∈ range n, x c ^ 2 ≤ A ^ 2) (hc : c < n) : |x c| ≤ A :=
  abs_le_of_sq_le_sq ((single_le_sum (f := (x · ^ 2)) (fun _ _ => sq_nonneg _) (mem_range.2 hc)).trans h) hA
theorem Cut.row_step (ho : 0 < C.grain * C.width) (hε : 0 ≤ ε) (X V) : 0 < (C.row X ε V).step ∧ (C.row X ε V).step < 2 ^ (C.cap + 1) := by
  have := (C.step_is ho hε V).1; have := two_pow_pos C.cap; simp only [Cut.row, pow_succ]; omega
/-- The squares of an entry's features, by its highest bits. -/
def Code.squares (K : Code) (k : ℕ) : ℤ := ((List.range K.forms.length).map fun i => ((K.form i).1 + weigh (bit k) 0 (K.form i).2) ^ 2).sum
theorem features_sum {K : Code} {n m} {a b D : ℤ} (low : ℕ → ℤ) (k : ∀ u < m, ∀ v < 64, D * K.squares (64 * u + v) ≤ a * low (64 * u + v) ^ 2 + b) (h : 0 ≤ a) (hc : ∀ c < n, ∃ k < 64 * m, ρ.code c / 2 ^ K.first = k ∧ |low k| ≤ |ρ.x c|) :
    D * ∑ i ∈ range K.forms.length, ∑ c ∈ range n, ρ.feature K i c ^ 2 ≤ a * ∑ c ∈ range n, ρ.x c ^ 2 + n * b := by
  have p (c) (m : c ∈ range n) : D * ∑ i ∈ range K.forms.length, ρ.feature K i c ^ 2 ≤ a * ρ.x c ^ 2 + b := by
    obtain ⟨j, hj, e, l⟩ := hc c (mem_range.1 m)
    have k := k (j / 64) (by omega) (j % 64) (by omega); rw [Nat.div_add_mod] at k
    refine le_trans (le_of_eq ?_) (k.trans (add_le_add_left (mul_le_mul_of_nonneg_left (sq_le_sq.2 l) h) _))
    rw [Code.squares, sum_map_range, ← e]
    exact congrArg _ (sum_congr rfl fun i _ => congrArg (· ^ 2) (congrArg _ (weigh_congr _ fun j _ => by rw [bit_div, zero_add])))
  have := sum_le_sum p
  rwa [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, sum_comm] at this
theorem features_short {K : Code} {n m} {a b D X A : ℤ} (low : ℕ → ℤ) (k : ∀ u < m, ∀ v < 64, D * K.squares (64 * u + v) ≤ a * low (64 * u + v) ^ 2 + b) (hc : ∀ c < n, ∃ k < 64 * m, ρ.code c / 2 ^ K.first = k ∧ |low k| ≤ |ρ.x c|)
    (hx : ∑ c ∈ range n, ρ.x c ^ 2 ≤ X ^ 2) (h : 0 ≤ a ∧ 0 < D ∧ a * X ^ 2 + n * b ≤ D * A ^ 2 := by norm_num) : ∑ i ∈ range K.forms.length, ∑ c ∈ range n, ρ.feature K i c ^ 2 ≤ A ^ 2 :=
  le_of_mul_le_mul_left ((features_sum low k h.1 hc).trans ((add_le_add_left (mul_le_mul_of_nonneg_left hx h.1) _).trans h.2.2)) h.2.1
theorem stream_squares : ∀ u < 64, ∀ v < 64, 1000000 * streamCode.squares (64 * u + v) ≤ 572 * (fun k : ℕ => max (max (4 * k - 8194 : ℤ) (8191 - 4 * k)) 0) (64 * u + v) ^ 2 + 54610448 := by decide +kernel
/-- A row of the stream is short, and so are its features. -/
structure Short (r : Row) : Prop where
  x : ∑ c ∈ range 4096, r.x c ^ 2 ≤ 92714 ^ 2
  entry : ∀ c, |r.x c| ≤ 8194
  features : ∑ i ∈ range 3, ∑ c ∈ range 4096, r.feature streamCode i c ^ 2 ≤ 2270 ^ 2
  step : 0 < r.step ∧ r.step < 2 ^ 19
/-- The stream's cuts. -/
def Cut.main (C : Cut) : Prop := C ∈ [afterWide, afterNarrow, afterExperts]
theorem mains : afterWide.main ∧ afterNarrow.main ∧ afterExperts.main := by simp [Cut.main]
theorem Cut.main.is (h : C.main) : 0 < C.grain * C.width ∧ C.width = 4096 ∧ C.cap = 18 ∧ C.grain * C.width * (2 ^ C.top) ^ 2 ≤ ((2 : ℤ) ^ C.shift * 92682) ^ 2 := by
  revert C; unfold Cut.main; decide +kernel
theorem row_short (hC : C.main) (hε : 0 ≤ ε) (V) : Short (C.row streamBox ε V) := by
  obtain ⟨ho, hC⟩ := hC.is
  have l := C.length ho hε V (Y := 92682) (H := 32) ⟨by norm_num, by norm_num, hC.2.2, by rw [hC.1]; norm_num⟩
  have k (c) : 0 ≤ streamBox.code (C.value ε V c) ∧ streamBox.code (C.value ε V c) < 2 ^ 14 ∧ |streamBox.code (C.value ε V c) - 8194| ≤ |C.value ε V c| := by
    simp only [Box.code, streamBox]; have := le_abs_self (C.value ε V c); have := neg_abs_le (C.value ε V c); rw [abs_le]; omega
  have x : ∑ c ∈ range 4096, (C.row streamBox ε V).x c ^ 2 ≤ 92714 ^ 2 := (sum_le_sum fun c _ => sq_le_sq.2 (k c).2.2).trans (hC.1 ▸ l)
  refine ⟨x, fun c => by have := k c; simp only [Cut.row, abs_le, show streamBox.middle = 8194 from rfl]; omega,
    features_short (K := streamCode) (m := 64) (a := 572) (b := 54610448) (D := 1000000) (fun k => max (max (4 * k - 8194) (8191 - 4 * k)) 0) stream_squares (fun c _ => ?_) x, by simpa [hC.2.1] using C.row_step ho hε streamBox V⟩
  have := k c
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := streamBox.code (C.value ε V c) / 2 ^ 2) (by omega)
  refine ⟨m, by omega, hm, show _ ≤ |streamBox.code (C.value ε V c) - 8194| from ?_⟩
  have := le_abs_self (streamBox.code (C.value ε V c) - 8194); have := neg_abs_le (streamBox.code (C.value ε V c) - 8194); rw [abs_le]; omega

deriving instance DecidableEq for Bound
/-- Entries and lines are within their bounds. -/
def Kept (L : List Weight) (w : Layer) : Prop := ∀ q ∈ L, q.core.Holds w
theorem sumOver_line (f : List ℕ → ℤ) : ∀ (vs : List Var) (e : Env) (pre : List Var), (pre ++ vs).Nodup → sumOver vs (fun e => f ((pre ++ vs).map e)) e =
    vs.foldr (fun v g l => ∑ j ∈ range (v.top + 1), g (l ++ [j])) f (pre.map e)
  | [], _, _, _ => by simp [sumOver]
  | v :: vs, e, pre, n => sum_congr rfl fun j _ => by
    have := sumOver_line f vs (Function.update e v j) (pre ++ [v]) (by simpa using n)
    rw [List.append_assoc] at this
    rw [show pre ++ v :: vs = pre ++ ([v] ++ vs) from rfl, this, List.map_append, List.map_singleton, update_self,
      List.map_congr_left fun u m => update_of_ne (fun c : u = v => List.disjoint_of_nodup_append n m (c ▸ List.mem_cons_self ..)) ..]
theorem coded_short {k n} {X : ℕ → ℕ → ℤ} {u : List ℕ → ℤ} {A M : ℤ} (hA : 0 ≤ A * M) (hx : ∑ i ∈ range k, ∑ c ∈ range n, X i c ^ 2 ≤ A ^ 2) (hu : ∑ i ∈ range k, ∑ c ∈ range n, u (l ++ [i] ++ [c]) ^ 2 ≤ M ^ 2) : |coded k n X u l| ≤ A * M := by
  refine abs_le_of_sq_le_sq ?_ hA
  simp only [coded, line, ← sum_product'] at *
  exact (sum_mul_sq_le_sq_mul_sq ..).trans ((mul_le_mul hx hu (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq (mul_pow ..).symm)
theorem squares_le {n} {x : ℕ → ℤ} {A : ℤ} (h : ∀ j < n, |x j| ≤ A) : ∑ j ∈ range n, x j ^ 2 ≤ n * (A * A) := by simpa only [pow_two] using (abs_le.1 (abs_sum_le fun j hj => abs_mul_le (h j hj) (h j hj))).2
theorem line_le' {n} {x : ℕ → ℤ} {u : List ℕ → ℤ} {A M : ℤ} (hA : 0 ≤ A * M) (hx : ∑ c ∈ range n, x c ^ 2 ≤ A ^ 2) (hu : ∑ c ∈ range n, u (l ++ [c]) ^ 2 ≤ M ^ 2) : |line n x u l| ≤ A * M :=
  cauchy hA ((mul_le_mul hx hu (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq (mul_pow ..).symm)
theorem curve_range {C : Curve} (ho : C.ok) {a lo hi : ℤ} (ha : C.knots.start 0 ≤ a ∧ a < C.knots.start C.knots.last + 2 ^ C.knots.width C.knots.last)
    (h : ∀ k ≤ C.knots.last, 0 ≤ C.slopes.getD k 0 ∧ lo ≤ C.constants.getD k 0 ∧ C.slopes.getD k 0 * ((2 ^ C.knots.width k - 1) / 2 ^ C.cut) + C.constants.getD k 0 + C.slopes.getD k 0 / 2 ^ C.closer * (2 ^ C.closer - 1) ≤ hi) :
    lo ≤ C.value a ∧ C.value a ≤ hi := by
  obtain ⟨p, q, r⟩ := Pieces.piece_is ho.1 ha.1 ha.2
  have k := h _ p; have c := two_pow_pos C.cut; have c' := two_pow_pos (C.cut - C.closer); have s := Int.ediv_nonneg k.1 (two_pow_pos C.closer).le
  have u0 := Int.ediv_nonneg (Int.emod_nonneg (a - C.knots.start (C.knots.piece a)) c.ne') c'.le
  have u1 : (a - C.knots.start (C.knots.piece a)) % 2 ^ C.cut / 2 ^ (C.cut - C.closer) < 2 ^ C.closer := Int.ediv_lt_of_lt_mul c' (by rw [← pow_add, Nat.add_sub_cancel' ho.2.1]; exact Int.emod_lt_of_pos _ c)
  have := mul_nonneg k.1 (Int.ediv_nonneg (sub_nonneg.2 q) c.le); have := mul_nonneg s u0
  have := mul_le_mul_of_nonneg_left (Int.ediv_le_ediv c (show a - C.knots.start (C.knots.piece a) ≤ 2 ^ C.knots.width (C.knots.piece a) - 1 by omega)) k.1
  have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt u1) s
  simp only [Curve.value]; omega
theorem clamp_range {cut bits} (h : 0 < bits) (a) : -2 ^ bits ≤ clamp cut bits a ∧ clamp cut bits a < 2 ^ bits := by
  have p := two_pow_pos cut; have q := two_pow_pos (bits - 1)
  have r0 := Int.ediv_nonneg (Int.emod_nonneg (a + 2 ^ cut / 2) (two_pow_pos (cut + bits - 1)).ne') p.le
  have r1 : (a + 2 ^ cut / 2) % 2 ^ (cut + bits - 1) / 2 ^ cut < 2 ^ (bits - 1) := Int.ediv_lt_of_lt_mul p (by rw [← pow_add, show bits - 1 + cut = cut + bits - 1 by omega]; exact Int.emod_lt_of_pos _ (two_pow_pos _))
  have e : (2 : ℤ) ^ bits = 2 ^ (bits - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have := mul_le_mul_of_nonneg_left (le_max_left (-2) (min ((a + 2 ^ cut / 2) / 2 ^ (cut + bits - 1)) 1)) q.le
  have := mul_le_mul_of_nonneg_left (show max (-2) (min ((a + 2 ^ cut / 2) / 2 ^ (cut + bits - 1)) 1) ≤ 1 by omega) q.le
  simp only [clamp]; omega
theorem rectify_range {low fine} (h : fine ≤ low) (a) : |rectify low fine a| ≤ 255 * (2 ^ (fine - 1) * 254 + (2 ^ fine - 1)) := by
  have p := two_pow_pos (fine - 1); have q := two_pow_pos (low - fine)
  have r0 := Int.ediv_nonneg (Int.emod_nonneg (a + (2 ^ (low - 1) + 2 ^ (low - fine - 1))) (two_pow_pos low).ne') q.le
  have r1 : (a + (2 ^ (low - 1) + 2 ^ (low - fine - 1))) % 2 ^ low / 2 ^ (low - fine) < 2 ^ fine := Int.ediv_lt_of_lt_mul q (by rw [← pow_add, Nat.add_sub_cancel' h]; exact Int.emod_lt_of_pos _ (two_pow_pos _))
  simp only [rectify]
  generalize hp : max (0 : ℤ) (min _ 255) = x
  rcases (by omega : x = 0 ∨ 1 ≤ x ∧ x ≤ 255) with c | c
  · have := two_pow_pos fine; rw [c, zero_mul, abs_zero]; omega
  have := mul_nonneg p.le (show (0 : ℤ) ≤ x - 1 by omega); have := mul_le_mul_of_nonneg_left (show x - 1 ≤ 254 by omega) p.le
  exact abs_mul_le (abs_le.2 (by omega)) (abs_le.2 (by omega))
end KL.Super
