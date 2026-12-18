-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuTurnsNear.lean: a turning pair is near a rotation, and keys outside a window have no weight. -/
import KL.MenuTurnsOk
import KL.MenuLine
namespace KL.Menu
open Complex
abbrev whole (x : ℤ × ℤ) : ℂ := x.1 + x.2 * I
theorem spin_near (k : ℕ) (a b : ℤ × ℤ) : ‖whole (spin (k + 1) a b) - whole a * (whole b / 2 ^ (k + 1))‖ ≤ 3 / 4 := by
  have one (x : ℤ) : ((Ints.round x (k + 1) : ℝ) - x / 2 ^ (k + 1)) ^ 2 ≤ (1 / 2) ^ 2 := by
    have p : (0 : ℤ) < 2 ^ (k + 1) := by positivity
    have u := Int.mul_ediv_self_le (x := x + 2 ^ k) p.ne'; have v := Int.lt_mul_ediv_self_add (x := x + 2 ^ k) p
    rw [Ints.round, Nat.add_sub_cancel]; generalize (x + 2 ^ k) / 2 ^ (k + 1) = q at *
    have u : (2 : ℝ) ^ (k + 1) * q ≤ x + 2 ^ k := by exact_mod_cast u
    have v : (x : ℝ) + 2 ^ k < 2 ^ (k + 1) * q + 2 ^ (k + 1) := by exact_mod_cast v
    have p : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    refine sq_le_sq' ?_ ?_
    · rw [le_sub_comm, div_le_iff₀ p]; rw [pow_succ] at *; linarith
    · rw [sub_le_comm, le_div_iff₀ p]; rw [pow_succ] at *; linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
  have e : whole (spin (k + 1) a b) - whole a * (whole b / 2 ^ (k + 1)) = ((Ints.round (a.1 * b.1 - a.2 * b.2) (k + 1) : ℝ) - (a.1 * b.1 - a.2 * b.2 : ℤ) / 2 ^ (k + 1) : ℝ) +
      ((Ints.round (a.1 * b.2 + a.2 * b.1) (k + 1) : ℝ) - (a.1 * b.2 + a.2 * b.1 : ℤ) / 2 ^ (k + 1) : ℝ) * I := by
    simp only [whole, spin]; push_cast; ring_nf; rw [I_sq]; ring
  rw [e, Complex.sq_norm, normSq_add_mul_I]; linarith [one (a.1 * b.1 - a.2 * b.2), one (a.1 * b.2 + a.2 * b.1)]
theorem chain {y : ℕ → ℂ} {a ζ ω : ℂ} {A δ ε : ℝ} {N : ℕ} (y0 : y 0 = a) (step : ∀ n, ‖y (n + 1) - y n * ζ‖ ≤ 1) (z : ‖ζ - ω‖ ≤ δ) (o : ‖ω‖ = 1) (ha : ‖a‖ ≤ A) (room : N * ε * δ + A * δ + 1 ≤ ε) (e : 0 ≤ ε) :
    ∀ n ≤ N, ‖y n - a * ω ^ n‖ ≤ n * ε := fun n hn => by
  induction n with
  | zero => simp [y0]
  | succ n ih =>
    have ih := ih (by omega); have d := (norm_nonneg _).trans z
    have le : (n : ℝ) * ε * δ ≤ N * ε * δ := by gcongr; omega
    rw [show y (n + 1) - a * ω ^ (n + 1) = (y (n + 1) - y n * ζ) + (y n - a * ω ^ n) * (ζ - ω) + ((y n - a * ω ^ n) * ω + a * ω ^ n * (ζ - ω)) by ring]
    refine norm_add₃_le.trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
    simp only [norm_mul, norm_pow, o, one_pow, mul_one]; push_cast
    nlinarith [step n, mul_le_mul ih z (norm_nonneg _) (by positivity), mul_le_mul ha z (norm_nonneg _) ((norm_nonneg _).trans ha)]
/-- **The table is a rotation**, rounded: at each of 8,192 positions within 4/5 of the amplitude times the turn by t θ. -/
theorem turnAt_close {a : ℤ} {z : ℤ × ℤ} {ω : ℂ} (ha : 2 ^ 40 ≤ a ∧ a < 2 ^ 46) (o : ‖ω‖ = 1) (near : ‖whole z / 2 ^ 46 - ω‖ ≤ 1 / 2 ^ 42) {t} (ht : t < 8192) : ‖whole (turnAt a z t) - a / 2 ^ 31 * ω ^ t‖ ≤ 4 / 5 := by
  have p := chain (y := fun u => whole (powers z u)) (a := 2 ^ 46) (A := 2 ^ 46) (ε := 32) (N := 32) (by simp [whole, powers]; norm_num) (fun n => (spin_near 45 ..).trans (by norm_num)) near o (by simp) (by norm_num) (by norm_num)
  have q (u) (hu : u ≤ 32) : ‖whole (powers z u) / 2 ^ 46 - ω ^ u‖ ≤ 1 / 2 ^ 36 := by
    rw [show whole (powers z u) / 2 ^ 46 - ω ^ u = (whole (powers z u) - 2 ^ 46 * ω ^ u) / 2 ^ 46 by ring, norm_div, div_le_iff₀ (by simp)]
    have : (u : ℝ) ≤ 32 := by exact_mod_cast hu
    refine (p u hu).trans ?_; simp only [norm_pow, norm_ofNat]; linarith
  have A : ‖(a : ℂ)‖ ≤ 2 ^ 46 := by rw [norm_intCast]; exact_mod_cast abs_le.2 (by omega)
  have s := chain (y := fun s => whole (starts a z s)) (a := a) (ε := 2048) (N := 256) (by simp [whole, starts]) (fun n => (spin_near 45 ..).trans (by norm_num)) (q 32 le_rfl) (by simp [o]) A (by norm_num) (by norm_num) (t / 32) (by omega)
  have le : ((t / 32 : ℕ) : ℝ) ≤ 256 := by exact_mod_cast (by omega : t / 32 ≤ 256)
  have u := q (t % 32) (by omega); have r := spin_near 76 (starts a z (t / 32)) (powers z (t % 32))
  rw [show ω ^ t = (ω ^ 32) ^ (t / 32) * ω ^ (t % 32) by rw [← pow_mul, ← pow_add, Nat.div_add_mod], turnAt]
  have o1 : ‖(ω ^ 32) ^ (t / 32)‖ = 1 := by simp [o]
  have o2 : ‖ω ^ (t % 32)‖ = 1 := by simp [o]
  generalize whole (spin ..) = X, whole (starts ..) = Y, whole (powers ..) = P, (ω ^ 32) ^ (t / 32) = E, ω ^ (t % 32) = F at *
  rw [show X - a / 2 ^ 31 * (E * F) = (X - Y * (P / 2 ^ (76 + 1))) + ((Y - a * E) * (P / 2 ^ 46 - F) + (Y - a * E) * F + a * E * (P / 2 ^ 46 - F)) / 2 ^ 31 by ring]
  refine (norm_add_le _ _).trans (le_trans (add_le_add (d := 1 / 20) r ?_) (by norm_num))
  rw [norm_div, div_le_iff₀ (by simp)]
  refine norm_add₃_le.trans ?_
  simp only [norm_mul, o1, o2, mul_one, norm_pow, norm_ofNat]
  nlinarith [mul_le_mul s u (norm_nonneg _) (by positivity), mul_le_mul A u (norm_nonneg _) (by positivity)]
theorem turnAt_near {a : ℤ} {z : ℤ × ℤ} (ha : 2 ^ 40 ≤ a ∧ a < 2 ^ 46) (hz : |z.1 ^ 2 + z.2 ^ 2 - 2 ^ 92| ≤ 2 ^ 48) : ∃ θ : ℝ, ∀ t < 8192, ‖whole (turnAt a z t) - a / 2 ^ 31 * exp (t * θ * I)‖ ≤ 4 / 5 := by
  refine ⟨arg (whole z), fun t ht => ?_⟩
  have o : ‖exp (arg (whole z) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have near : ‖whole z / 2 ^ 46 - exp (arg (whole z) * I)‖ ≤ 1 / 2 ^ 44 := by
    have n : ‖whole z‖ ^ 2 = (z.1 ^ 2 + z.2 ^ 2 : ℤ) := by rw [Complex.sq_norm, show whole z = (z.1 : ℝ) + (z.2 : ℝ) * I by simp [whole], normSq_add_mul_I]; push_cast; rfl
    have h : |((z.1 ^ 2 + z.2 ^ 2 : ℤ) : ℝ) - 2 ^ 92| ≤ 2 ^ 48 := by exact_mod_cast hz
    rw [← n, abs_le] at h
    nth_rewrite 1 [← norm_mul_exp_arg_mul_I (whole z)]
    rw [mul_div_right_comm, ← sub_one_mul, norm_mul, o, mul_one, show (‖whole z‖ : ℂ) / 2 ^ 46 - 1 = (‖whole z‖ / 2 ^ 46 - 1 : ℝ) by push_cast; rfl, norm_real, Real.norm_eq_abs, abs_le]
    have := norm_nonneg (whole z); generalize ‖whole z‖ = r at *
    constructor <;> nlinarith [h.1, h.2]
  rw [show (t : ℂ) * arg (whole z) * I = (t : ℕ) * (arg (whole z) * I) by ring, exp_nat_mul]
  exact turnAt_close ha o (near.trans (by norm_num)) ht
/-- A pair of a table is silent, or some rotation at an amplitude from 512. -/
theorem Turns.near {n x} (h : Turns n x) (few : n ≤ 8192) : (∀ t < n, x t = 0) ∨ ∃ A θ : ℝ, 512 ≤ A ∧ ∀ t < n, ‖whole (x t) - A * exp (t * θ * I)‖ ≤ 4 / 5 := h.imp_right fun ⟨a, z, ha, hz, is⟩ =>
  let ⟨θ, k⟩ := turnAt_near ha hz
  ⟨a / 2 ^ 31, θ, by rw [le_div_iff₀ (by positivity)]; exact_mod_cast ha.1, fun t m => by rw [is t m]; simpa using k t (by omega)⟩
end KL.Menu
namespace KL.Broad
open Finset Spec KL.Ints
open Sized (Good)
open Wide (yA partner apart keysApart)
theorem power_far {x : ℤ} (h : 2 ^ 23 ≤ x) : power x = 0 := by
  have g (n) (lt : n < 19) : exp.at (x + -1) (.gate n) = (exp.gates.getD n default).val (exp.at (x + -1)) / 2 := Curve.gate_eq exp_ok (x + -1) lt
  have a : exp.at (x + -1) .above = 1 := if_pos (by rw [show exp.low = 22 from rfl]; omega)
  have b : exp.at (x + -1) .below = 0 := if_neg (by rw [show exp.low = 22 from rfl]; omega)
  have l (k) : exp.at (x + -1) (.low k) = 0 ∨ exp.at (x + -1) (.low k) = 1 := bit_bits (x + -1) (k + 1) k (by omega)
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega); have g4 := g 4 (by omega); have g5 := g 5 (by omega); have g6 := g 6 (by omega)
  have := l 19; have := l 20; have := l 21
  rw [power, show exp.value coarse x = coarse.val (exp.at (x + -1)) from rfl]
  generalize exp.at (x + -1) = p at *
  simp [exp, Form.val] at g0 g1 g2 g3 g4 g5 g6
  exact mul_eq_zero_of_left (by simp [coarse, Form.val]; omega) _
variable [Z : Shape] {m w : Layer} {X : ℕ → Row} {t h y n : ℕ}
variable (m w X t h y n) in
/-- Keys from n rows back have the weight 0, and nearer ones lose nothing. -/
def Sees : Prop := ∀ r ≤ t, if n ≤ t - r then power (largest (score m w X t h y) t - score m w X t h y r) = 0 else score m w X t h y r = cross m w X t X r h y 0
variable [Reach]
theorem Sound.sees (S : Sound m w) (G : ∀ r ≤ t, Good m (X r)) (ht : t < 32 * Reach.spans) (H : Head h y 0 0) (some : 0 < n)
    (is : ∀ d < Reach.spans, ∀ e < 64, w "words/far" [d, e] = if 32 + n ≤ 32 * d + e then Menu.beyond else 0) : Sees m w X t h y n := fun r hr => by
  have at' (r) (hr : r ≤ t) : Broad.score m w X t h y r = cross m w X t X r h y 0 - if n ≤ t - r then Menu.beyond else 0 := by
    rw [Broad.score, cross, sub_zero, is _ (by omega) _ (by omega)]; exact congrArg _ (if_congr (by omega) rfl rfl)
  split_ifs with c; swap; · rw [at' r hr, if_neg c, sub_zero]
  have b (r) (hr : r ≤ t) := abs_le.1 (S.short (G t le_rfl) (G r hr) ht (by omega) H)
  have f := S.scores.1 (t / 32 - r / 32) (by omega) (32 + t % 32 - r % 32) (by omega)
  rw [is _ (by omega) _ (by omega), if_pos (by omega)] at f
  have top := (first_is (Broad.score m w X t h y) t).2.1 t le_rfl
  rw [at' t le_rfl, if_neg (by omega)] at top
  have := b t le_rfl; have := b r hr
  refine power_far ?_; rw [at' r hr, if_pos c]; unfold Menu.beyond at *; omega
end KL.Broad
namespace KL.Reach.Int
attribute [local instance] Spec.Reach.far
attribute [local irreducible] Menu.Mask.live
theorem angles [Menu.Depth] [Deal] {c w} (k : fits c) (T : (family c).Tidy w) (f : (family c).Format w) {t y} (ht : t < 8192) (hy : y < 64) : Menu.Small (2 ^ 13) (w 0 "words/cos" [t, y], w 0 "words/sin" [t, y]) := by
  unfold fits at k; obtain ⟨k0, -⟩ := of_decide_eq_true k
  obtain ⟨W, hW, rfl, u⟩ := format_old f; let _ := dial c; have : Spec.Reach.spans = 256 := rfl
  have r := (Sized.shown k0 hW (tidy_old T) u (Nat.zero_le _)).ranges
  exact ⟨(r _ (.head _)).abs (l := [t, y]) (by simp; omega) (by simp), (r _ (.tail _ (.head _))).abs (l := [t, y]) (by simp; omega) (by simp)⟩
end KL.Reach.Int
namespace KL.Menu
open Spec
attribute [local instance] Depth.reach
variable [P : Depth] {D : Llama.Dial} {B : Batch} {w : Tensors}
attribute [local irreducible] Mask.live
theorem both_in (c : checked D B) (f : Depth.fixed) : Depth.parted ∧ (Depth.ints → ints D ∈ families D) ∧ (Depth.broad → broad ∈ families D) := by
  have p : Depth.parted := by obtain ⟨_ | _ | _ | _⟩ := P <;> first | rfl | cases f
  exact ⟨p, fun u => (mem_near (checked.near c)).2 (.inl ⟨p, .inl ⟨u, rfl⟩⟩), fun u => (mem_near (checked.near c)).2 (.inl ⟨p, .inr (.inr ⟨u, rfl⟩)⟩)⟩
theorem wide_seen (i) {k} (m : k ∈ ["words/cos", "words/sin", "words/far"]) : broadParts.seen w i k = w i ("wide/" ++ k) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> funext l <;> exact congrArg (w i · l) (if_pos ⟨rfl, by simp [Parts.shared]⟩)
theorem ints_seen (i) {k} (m : k ∈ ["words/cos", "words/sin"]) : (intsParts D).seen w i k = w i k := by
  rcases List.mem_pair.1 m with rfl | rfl <;> rfl
/-- **All weights in the format of a frame (made or far) have their tables in the families.** -/
theorem line_placed (c : checked D B) (f : Depth.fixed) (h : (body (families D)).Format w) : Placed w := by
  obtain ⟨p, m, m'⟩ := both_in c f
  have k := of_decide_eq_true c; obtain ⟨G, C⟩ := chosen k.2.1 h.1
  refine placed_of f h.1 fun t ht x hx => ⟨fun b => ?_, fun b a ha y hy => ?_⟩
  · have T := tidy_seen (k.2.2.2.2.2.2.2.1 p).1 (C.tidy _ (m b))
    obtain ⟨W, hW, e, o⟩ : Sized.family.Format ((intsParts D).seen w) := h.2 _ (m b)
    have r := (Sized.shown k.2.2.2.1 hW (e ▸ T) o (Nat.zero_le _)).ranges; rw [e] at r
    rw [← ints_seen (D := D) (w := w) 0 (.head _), ← ints_seen (D := D) (w := w) 0 (.tail _ (.head _))]
    exact ⟨(r _ (.head _)).abs (l := [t, x]) (by simp; omega) (by simp), (r _ (.tail _ (.head _))).abs (l := [t, x]) (by simp; omega) (by simp)⟩
  have T' := tidy_seen (k.2.2.2.2.2.2.2.2 b).1 (C.tidy _ (m' b))
  obtain ⟨V, hV, e', o'⟩ : Broad.family.Format (broadParts.seen w) := h.2 _ (m' b)
  have r' := (Broad.shown (k.2.2.2.2.2.2.2.2 b).2.1 hV (e' ▸ T') o' (Nat.zero_le _)).ranges; rw [e'] at r'
  have u := wide_seen (w := w) 0 (.head _); have v := wide_seen (w := w) 0 (.tail _ (.head _))
  simp only [String.reduceAppend] at u v; rw [← u, ← v]
  exact ⟨(r' _ (.head _)).abs (l := [t, a, y, x]) (by simp [Broad.bytes]; omega) (by simp [Broad.bytes]), (r' _ (.tail _ (.head _))).abs (l := [t, a, y, x]) (by simp [Broad.bytes]; omega) (by simp [Broad.bytes])⟩
variable (w) in
/-- In a model of the family wide each layer has a length from the least window, and on any input its heads see just the keys nearer than that. -/
def Windowed : Prop := let v := broadParts.seen w; Depth.broad → Broad.family.on 0 w "family" = 1 → ∀ i < depth w, ∃ n, shortest ≤ n ∧ ∀ u, (∀ t c, |u t c| ≤ (most : ℤ)) → ∀ t < 32 * Reach.spans,
  letI := Broad.shape (i + 1) v; ∀ h y, Broad.Head h y 0 0 → Broad.Sees (v 0) (v (i + 1)) (Broad.rows v u i) t h y n
theorem line_windowed (c : checked D B) (f : Depth.fixed) (h : (body (families D)).Format w) : Windowed w := fun b up i hi => by
  have m' := (both_in c f).2.2 b
  have k := of_decide_eq_true c; obtain ⟨G, C⟩ := chosen k.2.1 h.1; have g := k.2.2.2.2.2.2.2.2 b
  obtain rfl : broad = G := (C.others _ m').resolve_right fun z => one_ne_zero (up.symm.trans z)
  have S := Broad.solid g.2.1 g.2.2.1 (tidy_seen g.1 (C.tidy _ m')) (h.2 _ m') (deep_seen g.1 C.deep)
  obtain ⟨n, le, is⟩ := (line_placed c f h).2.2 b i (hi.trans_le C.deep.1)
  have : 0 < shortest := by have := of_decide_eq_true f; unfold shortest; rcases Reach.is with p | p <;> omega
  refine ⟨n, le, fun u hu t ht a y H => @Broad.Sound.sees (Broad.shape _ _) _ _ _ _ _ _ _ _ (S.2 _ hi i.succ_ne_zero) (fun r hr => (S.good hi.le hu (by omega)).2) ht H (by omega) fun d hd e he => ?_⟩
  rw [wide_seen _ (.tail _ (.tail _ (.head _)))]; exact is d hd e he
/-- The same in the class far, which has no model of the family wide. -/
theorem far_placed (c : reached D B) (f : Depth.fixed) (h : (body (families D)).Format w) : Placed w ∧ Broad.family.on 0 w "family" = 0 := by
  obtain ⟨x, rfl, k, e⟩ := reached.cells c; let _ := Reach.dealOf B
  rw [e] at h; replace h : (body (Reach.families x)).Format w := (congrArg (·.Format w) (Reach.alike k).same).mpr h
  obtain ⟨⟨-, -, o⟩, ⟨-, fit, -⟩, ⟨p, -⟩, -⟩ := of_decide_eq_true k
  obtain ⟨G, C⟩ := chosen o h.1
  have u : Reach.unserved.Format w := h.2 _ ((Reach.mem_families x).2 (.inr (.inr rfl)))
  refine ⟨placed_of f h.1 fun t ht y hy => ⟨fun b => have m := (Reach.mem_families x).2 (.inl ⟨b, rfl⟩); Reach.Int.angles (w := (Reach.intsParts x).seen w) fit (tidy_seen p (C.tidy _ m)) (h.2 _ m) (by rcases Reach.is with p | p <;> omega) hy, fun _ a ha z hz => ?_⟩, Reach.off u⟩
  obtain ⟨W, -, rfl, H⟩ := u
  have r := (H _ ((((ok_zero.update (v := Llama.position) (i := t) (by simp; omega)).update (v := Broad.angles) (Nat.le_of_lt_succ ha)).update (v := Wide.yA) (Nat.le_of_lt_succ hz)).update (v := Llama.cA) (Nat.le_of_lt_succ hy))).within
  have r1 := r _ (.head _); have r2 := r _ (.tail _ (.head _))
  simp [Broad.angles, Wide.yA, Llama.cA] at r1 r2
  exact ⟨abs_le.2 ⟨r1.1, r1.2.trans (by decide)⟩, abs_le.2 ⟨r2.1, r2.2.trans (by decide)⟩⟩
end KL.Menu
