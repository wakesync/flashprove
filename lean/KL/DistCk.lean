-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistCk.lean: the checker of a ladder's row: runs, cells, boxes of weights, and its soundness. -/
import KL.DistCkMix
import KL.DistTop
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat
open Cube2.Ck Cube2.Ck.V Counting.Cert.Dk
noncomputable section

structure Rn where
  (a b i i' z Y Y' : ℕ)
structure De where
  (lo hi V g ks ku tn T tmn who : ℕ) (first : Bool) (runs : List Rn)
structure Ce where
  (o p0 p1 p2 i0 i1 i2 lam um : ℕ)
structure Bo where
  (s0 s1 u0 u1 cap um : ℕ)
inductive Tr
  | x | l (i : ℕ) | n (ax m : ℕ) (l r : Tr)
@[inline] def at' {α : Type} (l : List α) (k : α → Bool) (i : ℕ) : Bool := l[i]?.any k
def tile (no : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (yes : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Tr → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .x, a, b, c, d, e, f => no a b c d e f
  | .l i, a, b, c, d, e, f => yes i a b c d e f
  | .n ax m l r, a, b, c, d, e, f => cond (Nat.beq ax 0) (tile no yes l a m c d e f && tile no yes r (m + 1) b c d e f) (cond (Nat.beq ax 1)
      (tile no yes l a b c m e f && tile no yes r a b (m + 1) d e f) (tile no yes l a b c d e m && tile no yes r a b c d (m + 1) f))
def side (t : Tab) (M Y κ s0 s1 : ℕ) : ℕ := fy t.vl.length fun K => tab (fun i => dec (nth t.vl i)) K fun vl =>
  cond (Nat.beq Y ♮0) (mul (fy (smallV M vl s0) fun x => nrm x ♮320) (pw (upk (♮1 <<. (t.r +. ♮21)) κ ♮128) s0))
    (mul (pw (fy (serH (t.r +. ♮1) (K +. ♮1) t.base Y t.tmn vl) fun x => nrm x ♮320) M)
      (fy (upk (♮1 <<. (t.r +. ♮61)) (Y *. κ) ♮128) fun per => big (pw per s0) (pw per s1)))
def sideOK (t : Tab) (r T tmn : ℕ) (first : Bool) (Y s0 s1 : ℕ) : Bool := decide (t.r = r ∧ t.T = T ∧ t.tmn = tmn ∧ t.first = first ∧
  (Y = 0 → s0 = s1 ∧ s1 ≤ t.vl.length) ∧ Y ≤ tmn * 2 ^ 34)
def ends (N g per a b : ℕ) : ℕ := fy per fun per => big (mul (pw per a) (pw (inv2 N a) g)) (mul (pw per b) (pw (inv2 N b) g))
def gain (x : Mx) (U : ℕ) (r : Rn) : ℕ := cond (Nat.beq r.b ♮0) (nrm ♮1 ♮0) (mul (nth x.E r.z) (ends (x.B *. x.c) ♮1 (upk (♮1 <<. ♮88) (U *. nth x.Z r.z) ♮128) r.a r.b))
def runOK (TB : List Tab) (P : Dl) (x : Mx) (T tmn : ℕ) (first : Bool) (b : Bo) (d : De) (r : Rn) : Bool := at' TB (fun t => at' TB (fun t' =>
  sideOK t P.r T tmn first r.Y b.s0 b.s1 && sideOK t' P.r T tmn first r.Y' b.u0 b.u1 &&
  decide ((2 ^ 48 - t.U) * r.b + t.U * (P.B * P.c) ≤ t'.U * (P.B * P.c) ∧ 0 < P.B * P.c ∧ r.b ≤ P.B * P.c ∧ (r.b ≠ 0 → 0 < r.a ∧ 0 < t.U ∧ r.z < x.Z.length ∧ 0 < nth x.Z r.z)) &&
  Nat.ble (mul (gain x t.U r) (mul (side t P.M r.Y d.ks b.s0 b.s1) (side t' P.M r.Y' d.ku b.u0 b.u1))) d.V) r.i') r.i
def cover (hi : ℕ) : List Rn → ℕ → Bool
  | [], n => decide (hi < n)
  | r :: l, n => decide (r.a ≤ n) && cover hi l (r.b + 1)
def dealOK (TB : List Tab) (MX : List Mx) (b : Bo) (tn T tmn : ℕ) (first : Bool) (P : Dl) (d : De) : Bool := at' MX (fun x =>
  decide (x.B = P.B ∧ x.c = P.c ∧ x.tn = tn ∧ 0 < d.ks ∧ 0 < d.ku ∧ 0 < tmn ∧ tmn ≤ 65536) && cover d.hi d.runs d.lo && allV (runOK TB P x T tmn first b d) d.runs) d.g
def De.C (d : De) : ℕ := mul (nrm d.runs.length ♮0) d.V
def Mat.dl (m : Mat) : ℕ → Dl | 0 => m.P | 1 => m.Q | _ => m.R
def fit (m : Mat) (tn T tmn : ℕ) (first : Bool) (P : Dl) (d : De) : Bool := let Q := m.dl d.who
  d.tn = tn ∧ d.T = T ∧ d.tmn = tmn ∧ d.first = first ∧ Q.M = P.M ∧ Q.r = P.r ∧ Q.B = P.B ∧ Q.c = P.c
/-- Weights add up to cap at most, so that a bound may grow by lam for each one less. -/
def turnOK (m : Mat) (S : ℕ) (b : Bo) (c : Ce) (P Q R : Dl × De) : Bool := fy (c.p0 * c.p1 * c.p2) fun tn => fy (c.p0 * 2 ^ 32) fun T0 => fy (c.p0 * c.p1 * 2 ^ 16) fun T2 =>
  decide (0 < c.p0 ∧ c.p0 ≤ 65536 ∧ 2 ^ 20 ≤ c.lam) && fit m tn T0 65536 true P.1 P.2 && fit m tn T0 c.p1 false Q.1 Q.2 && fit m tn T2 c.p2 false R.1 R.2 &&
  leN (mul (mul (mul (mul P.2.C (mul Q.2.C (mul R.2.C (nrm tn ♮48)))) (ends S ♮2 (upk (P.2.ks * Q.2.ks * R.2.ks) (c.p0 * c.lam * 2 ^ 24) ♮128) b.s0 b.s1))
    (ends S ♮2 (upk (P.2.ku * Q.2.ku * R.2.ku) (c.p0 * c.lam * 2 ^ 24) ♮128) b.u0 b.u1)) (pw (nrm c.lam 20) b.cap)) c.um ♮208
def deAt (ds : List De) (i : ℕ) : De := ds.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, false, []⟩
def cellOK (m : Mat) (b : Bo) (ds : List De) (c : Ce) : Bool := let t := turnOK m m.S b c; let P := (m.P, deAt ds c.i0); let Q := (m.Q, deAt ds c.i1); let R := (m.R, deAt ds c.i2)
  decide (c.i0 < ds.length ∧ c.i1 < ds.length ∧ c.i2 < ds.length) &&
  match c.o with | 0 => t P Q R | 1 => t P R Q | 2 => t Q P R | 3 => t Q R P | 4 => t R P Q | _ => t R Q P
/-- **A box of weights.** -/
def boxOK (TB : List Tab) (MX : List Mx) (m : Mat) (b : Bo) (T : Tr) (ds : List De) (cs : List Ce) : Bool :=
  decide (b.s1 ≤ m.S ∧ b.u1 ≤ m.S ∧ (cs.map (·.um)).sum ≤ b.um) &&
  tile (fun _ x _ y _ z => decide (x + y + z = 0 ∧ (1 ≤ b.s0 ∧ b.s1 ≤ 7 ∨ 1 ≤ b.u0 ∧ b.u1 ≤ 7)))
    (fun i x x' y y' z z' => at' cs (fun c => decide ((deAt ds c.i0).lo ≤ x ∧ x' ≤ (deAt ds c.i0).hi ∧ (deAt ds c.i1).lo ≤ y ∧ y' ≤ (deAt ds c.i1).hi ∧ (deAt ds c.i2).lo ≤ z ∧ z' ≤ (deAt ds c.i2).hi)) i)
    T 0 (m.P.most b.cap) 0 (m.Q.most b.cap) 0 (m.R.most b.cap) && allV (cellOK m b ds) cs && allV (fun d => dealOK TB MX b d.tn d.T d.tmn d.first (m.dl d.who) d) ds
/-- **The boxes cover all weights**, and add up to 2^-e. -/
def rowOK (m : Mat) (d e : ℕ) (T : Tr) (bs : List Bo) : Bool :=
  decide ((bs.map fun b => (b.s1 + 1 - b.s0) * (b.u1 + 1 - b.u0) * b.um).sum * 2 ^ e ≤ 2 ^ 208) &&
  tile (fun s s' u _ _ _ => decide (s' < u ∨ d < max s u + u)) (fun i s s' u u' _ _ => at' bs (fun b =>
    decide (b.s0 ≤ max s u ∧ min s' (d - u) ≤ b.s1 ∧ b.u0 ≤ u ∧ min u' (min s' (d - max s u)) ≤ b.u1 ∧ min d (b.s1 + b.u1) ≤ b.cap)) i) T 1 d 0 (if m.two then d else 0) 0 0

/-! ## Soundness -/
attribute [local irreducible] Cube2.Ck.V.val serH smallV mul nrm upk inv2 V.big leN

theorem at_mem {α : Type} {l : List α} {k : α → Bool} : ∀ {i}, at' l k i = true → ∃ a ∈ l, k a = true := fun h =>
  let ⟨a, e, h⟩ := (Option.any_eq_true ..).1 h; ⟨a, List.mem_of_getElem? e, h⟩
theorem all_mem {α : Type} {l : List α} {k : α → Bool} (h : allV k l = true) : ∀ a ∈ l, k a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : cond (k a) (allV k l) false = true := h
    cases e : k a <;> rw [e] at h
    · cases h
    · simpa [e] using ih h
theorem tile_all {no yes} (Φ : ℕ → ℕ → ℕ → Prop) (h0 : ∀ a b c d e f, no a b c d e f = true → ∀ x y z, a ≤ x → x ≤ b → c ≤ y → y ≤ d → e ≤ z → z ≤ f → Φ x y z)
    (h1 : ∀ i a b c d e f, yes i a b c d e f = true → ∀ x y z, a ≤ x → x ≤ b → c ≤ y → y ≤ d → e ≤ z → z ≤ f → Φ x y z) (T : Tr) :
    ∀ a b c d e f, tile no yes T a b c d e f = true → ∀ x y z, a ≤ x → x ≤ b → c ≤ y → y ≤ d → e ≤ z → z ≤ f → Φ x y z := by
  induction T with
  | x => exact h0
  | l i => exact h1 i
  | n ax m l r il ir =>
    intro a b c d e f h x y z p1 p2 p3 p4 p5 p6
    have h : cond (Nat.beq ax 0) (tile no yes l a m c d e f && tile no yes r (m + 1) b c d e f) (cond (Nat.beq ax 1)
      (tile no yes l a b c m e f && tile no yes r a b (m + 1) d e f) (tile no yes l a b c d e m && tile no yes r a b c d (m + 1) f)) = true := h
    cases e0 : Nat.beq ax 0 <;> cases e1 : Nat.beq ax 1 <;> simp only [e0, e1, cond_true, cond_false, Bool.and_eq_true] at h <;>
      exact by_contra fun hn => by
        have := fun q1 q2 q3 q4 q5 q6 => hn (il _ _ _ _ _ _ h.1 x y z q1 q2 q3 q4 q5 q6)
        have := fun q1 q2 q3 q4 q5 q6 => hn (ir _ _ _ _ _ _ h.2 x y z q1 q2 q3 q4 q5 q6)
        grind
theorem sum_getD {α : Type} (l : List α) (d : α) (f : α → ℕ) : ∑ i ∈ range l.length, f (l.getD i d) = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; rfl
theorem getD_of_mem {α : Type} {l : List α} {a : α} (d : α) (h : a ∈ l) : ∃ i < l.length, l.getD i d = a :=
  let ⟨i, hi, e⟩ := List.getElem_of_mem h; ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi, e]⟩
theorem getD_mem {α : Type} {l : List α} (d : α) {i : ℕ} (h : i < l.length) : l.getD i d ∈ l := by simp [List.getD_eq_getElem?_getD, h]
theorem cover_all {hi : ℕ} {l : List Rn} : ∀ {n}, cover hi l n = true → ∀ m ∈ Icc n hi, ∃ r ∈ l, m ∈ Icc r.a r.b := by
  induction l with
  | nil => intro n h m hm; simp [cover] at h hm; omega
  | cons r l ih =>
    intro n h m hm
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq, mem_Icc] at h hm
    by_cases e : m ≤ r.b
    · exact ⟨r, by simp, mem_Icc.2 ⟨by omega, e⟩⟩
    · obtain ⟨r', h1, h2⟩ := ih h.2 m (mem_Icc.2 ⟨by omega, hm.2⟩)
      exact ⟨r', by simp [h1], h2⟩
theorem ends_ge {N g per a b s : ℕ} {σ : ℝ} (h0 : 0 < σ) (hσ : σ ≤ val per) (hb : b ≤ N) (h1 : a ≤ s) (h2 : s ≤ b) : σ ^ s * (1 / (N.choose s : ℝ)) ^ g ≤ val (ends N g per a b) := by
  have hE : ∀ e, e ≤ N → σ ^ e * (1 / (N.choose e : ℝ)) ^ g ≤ val (mul (pw per e) (pw (inv2 N e) g)) := fun e he =>
    mul_le (by positivity) (pw_le h0.le hσ e) (pw_le (by positivity) (inv2_ge he) g)
  rw [ends, fy_eq']
  exact (ends_le h0 hb h1 h2).trans (max_le ((hE a (by omega)).trans (le_big_left _ _)) ((hE b hb).trans (le_big_right _ _)))
theorem side_ge {t : Tab} {M Y κ s0 s1 s : ℕ} (h0 : 0 < t.tmn) (hκ : 0 < κ) (hY : Y = 0 → s0 = s1 ∧ s1 ≤ t.vl.length)
    (h1 : s0 ≤ s) (h2 : s ≤ s1) : (2 ^ (t.r + 1)) ^ s * coef M s t.w ≤ val (side t M Y κ s0 s1) * ((κ : ℝ) / 2 ^ 20) ^ s := by
  have k0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  rw [side, fy_eq', tab_eq, ← div_le_iff₀ (by positivity), mul_div_right_comm, ← div_pow, mul_comm]
  rcases Nat.eq_zero_or_pos Y with rfl | y0
  · obtain rfl : s0 = s := by have := hY rfl; omega
    rw [show Nat.beq 0 ♮0 = true from (rfl), cond_true, fy_eq']
    refine mul_le (by positivity) ((coef_le_smallV (by positivity) (by positivity) (by have := hY rfl; omega)).trans (nrm_ge _ _))
      (pw_le (by positivity) (le_trans (le_of_eq ?_) (upk_ge _ _ hκ)) _)
    rw [sh1, show t.r +. ♮21 = t.r + 1 + 20 from rfl, pow_add (2 : ℝ) (t.r + 1) 20]; field_simp
  · have y1 : (0 : ℝ) < Y := by exact_mod_cast y0
    rw [show Nat.beq Y ♮0 = false from Bool.eq_false_iff.2 fun e => y0.ne' (Nat.eq_of_beq_eq_true e), cond_false, fy_eq', fy_eq']
    refine (mul_le_mul_of_nonneg_right (coef_le_serH (r := t.r + 1) (base := t.base) y0 h0) (by positivity)).trans ?_
    rw [div_mul_comm, ← div_pow, mul_comm]
    have hp : (2 : ℝ) ^ (t.r + 1) / (κ / 2 ^ 20) / (Y / 2 ^ 40) ≤ V.val (upk (♮1 <<. (t.r +. ♮61)) (Y *. κ) ♮128) := by
      refine le_trans (le_of_eq ?_) (upk_ge _ _ (Nat.mul_pos y0 hκ))
      rw [sh1, show t.r +. ♮61 = t.r + 1 + 60 from rfl, pow_add (2 : ℝ) (t.r + 1) 60, mu, Nat.cast_mul]; field_simp
    refine mul_le (by positivity) (pw_le (by positivity) (nrm_ge _ _) _) ?_
    rcases le_total 1 ((2 : ℝ) ^ (t.r + 1) / (κ / 2 ^ 20) / (Y / 2 ^ 40)) with h | h
    · exact (pow_le_pow_right₀ h h2).trans ((pw_le (by positivity) hp _).trans (le_big_right _ _))
    · exact (pow_le_pow_of_le_one (by positivity) h h1).trans ((pw_le (by positivity) hp _).trans (le_big_left _ _))

variable {TB : List Tab} {MX : List Mx} {v kap : ℕ} {rho : List ℕ} (hTB : ∀ t ∈ TB, t.ok = true) (hMX : ∀ x ∈ MX, x.ok v kap rho = true)
  {b : Bo} {S s u : ℕ} (hs : s ∈ Icc b.s0 b.s1) (hu : u ∈ Icc b.u0 b.u1)
/-- What a dealing's bound has besides its number. -/
def De.f (d : De) (S s u : ℕ) : ℝ := ((d.ks : ℝ) / 2 ^ 20) ^ s / S.choose s * (((d.ku : ℝ) / 2 ^ 20) ^ u / S.choose u)
include hTB hMX hs hu
theorem deal_ok {tn T tmn : ℕ} {first : Bool} {P : Dl} {d : De} {td tm : ℝ} (h : dealOK TB MX b tn T tmn first P d = true) (hT : td = T / 2 ^ 48) (htm : tm = tmn / 2 ^ 16) :
    (Antitone (hRH v kap rho tn) ∧ 0 < d.ks ∧ 0 < d.ku) ∧ Dealt true S P (hRH v kap rho tn) s u td tm first (d.lo, d.hi) (val d.C * d.f S s u) := by
  obtain ⟨x, hx, h⟩ := at_mem h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨e1, e2, rfl, k1, k2, m0, m1⟩, hc⟩, hr⟩ := h
  obtain ⟨ha, hE⟩ := Mx.sound (hMX x hx)
  have f0 : 0 ≤ d.f S s u := by unfold De.f; positivity
  rw [mem_Icc] at hs hu
  refine ⟨⟨ha, k1, k2⟩, by rw [htm]; positivity, by rw [htm, div_le_one (by positivity)]; exact_mod_cast m1, mul_nonneg (val_pos _).le f0, d.runs.length,
    fun i => (d.runs.getD i ⟨0, 0, 0, 0, 0, 0, 0⟩).a, fun i => (d.runs.getD i ⟨0, 0, 0, 0, 0, 0, 0⟩).b, fun _ => val d.V * d.f S s u, fun m hm => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨r, hr, hm⟩ := cover_all hc m hm
    obtain ⟨i, hi, e⟩ := getD_of_mem ⟨0, 0, 0, 0, 0, 0, 0⟩ hr
    exact ⟨i, hi, by simpa only [e] using hm⟩
  · have h := all_mem hr _ (getD_mem ⟨0, 0, 0, 0, 0, 0, 0⟩ hi)
    beta_reduce
    generalize d.runs.getD i _ = r at h ⊢
    obtain ⟨t, ht, h⟩ := at_mem h
    obtain ⟨t', ht', h⟩ := at_mem h
    simp only [Bool.and_eq_true, decide_eq_true_eq, sideOK, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨a1, a2, a3, a4, a5, -⟩, b1, b2, b3, b4, b5, -⟩, c1, c2, c3, c4⟩, hV⟩ := h
    obtain ⟨-, u1, w1⟩ := Tab.weigh (hTB t ht)
    obtain ⟨-, u2, w2⟩ := Tab.weigh (hTB t' ht')
    have s1 := side_ge (M := P.M) (a3 ▸ m0) k1 a5 hs.1 hs.2
    have s2 := side_ge (M := P.M) (b3 ▸ m0) k2 b5 hu.1 hu.2
    rw [a1, a2, a3, a4, ← hT, ← htm] at w1
    rw [b1, b2, b3, b4, ← hT, ← htm] at w2
    have N0 : (0 : ℝ) < (P.B * P.c : ℕ) := by exact_mod_cast c2
    refine ⟨_, _, val (gain x t.U r), _, _, by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast u2, by rw [div_le_one (by positivity)]; exact_mod_cast u1,
      ?_, (val_pos _).le, fun n hn => ?_, w1, w2, ?_⟩
    · have := (Nat.cast_le (α := ℝ)).2 c1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul t.U, Nat.cast_mul t'.U, Nat.cast_sub u1] at this
      generalize ((P.B * P.c : ℕ) : ℝ) = N at *
      rw [← mul_div_assoc, div_add' _ _ _ N0.ne', div_le_iff₀ N0]
      push_cast at this; linarith
    · rw [mem_Icc] at hn
      rcases Nat.eq_zero_or_pos r.b with e | e
      · obtain rfl : n = 0 := by omega
        exact ⟨1, one_pos, by rw [mix, if_pos rfl, gain, e, pow_zero, mul_one, show Nat.beq 0 ♮0 = true from (rfl), cond_true]; exact_mod_cast nrm_zero 1⟩
      obtain ⟨d1, d2, d3, d4⟩ := c4 e.ne'
      have U0 : (0 : ℝ) < t.U := by exact_mod_cast d2
      have Z0 : (0 : ℝ) < nth x.Z r.z := by exact_mod_cast d4
      refine ⟨nth x.Z r.z / 2 ^ 40, by positivity, ?_⟩
      rw [mix, if_neg (by omega), gain, show Nat.beq r.b ♮0 = false from Bool.eq_false_iff.2 fun e' => e.ne' (Nat.eq_of_beq_eq_true e'), cond_false, ← div_le_iff₀ (by positivity), ← e1, ← e2]
      refine le_trans (le_of_eq ?_) (mul_le (by positivity) (hE _ d3) (ends_ge (σ := ((nth x.Z r.z : ℝ) / 2 ^ 40)⁻¹ / (t.U / 2 ^ 48)) (by positivity)
        (le_trans (le_of_eq ?_) (upk_ge _ _ (Nat.mul_pos d2 d4))) (by rw [e1, e2]; exact c3) hn.1 hn.2))
      · rw [div_pow _ (_ / _ : ℝ), show ∀ a : ℝ, a ^ ♮1 = a from pow_one, mu]
        generalize ((nth x.Z r.z : ℝ) / 2 ^ 40)⁻¹ ^ n = a, ((t.U : ℝ) / 2 ^ 48) ^ n = b, (1 + serQ _ _ _) ^ x.B = c
        ring
      · rw [sh1, mu, Nat.cast_mul, show (2 : ℝ) ^ ♮88 = 2 ^ 40 * 2 ^ 48 from pow_add 2 40 48]; field_simp
    · have c0 : 0 ≤ coef P.M u t'.w := div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => w2.nonneg _) (by positivity)
      have v1 := val_pos (side t P.M r.Y d.ks b.s0 b.s1)
      have v2 := val_pos (side t' P.M r.Y' d.ku b.u0 b.u1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le (by positivity) le_rfl (mul_le v2.le le_rfl le_rfl)).trans (val_mono hV)) f0)
      rw [a1] at s1; rw [b1] at s2
      rw [mul_assoc, De.f, mul_mul_mul_comm, ← mul_div_assoc, ← mul_div_assoc, cf, cf]
      have := val_pos (gain x t.U r)
      gcongr
  · rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, De.C]
    exact mul_le_mul_of_nonneg_right (mul_le (val_pos _).le (nrm_zero _) le_rfl) f0

omit hTB hMX hs hu in
theorem turn_alg {a v0 v1 v2 θ θ' x y z x' y' z' C C' : ℝ} (h : C ≠ 0) (h' : C' ≠ 0) (e : θ = θ') :
    a ^ (s + u) * (v0 * (x ^ s / C * (x' ^ u / C')) * (v1 * (y ^ s / C * (y' ^ u / C')) * (v2 * (z ^ s / C * (z' ^ u / C')) * θ))) * (C * C') =
      v0 * (v1 * (v2 * θ')) * ((a * x * y * z) ^ s * (1 / C) ^ 2) * ((a * x' * y' * z') ^ u * (1 / C') ^ 2) := by
  simp only [mul_pow, pow_add a, e]
  generalize a ^ s = a1, a ^ u = a2, x ^ s = x, y ^ s = y, z ^ s = z, x' ^ u = x', y' ^ u = y', z' ^ u = z'
  calc _ = v0 * (v1 * (v2 * θ')) * (a1 * x * y * z * (1 / C) ^ 2) * (a2 * x' * y' * z' * (1 / C') ^ 2) * (C / C) * (C' / C') := by ring
    _ = _ := by rw [div_self h, div_self h', mul_one, mul_one]
omit hTB hMX hs hu in
theorem tilt {v x y a b l : ℝ} (h : l ≠ 0) : v * (x ^ s * a) * (y ^ u * b) = v * ((x / l) ^ s * a) * ((y / l) ^ u * b) * l ^ (s + u) := by
  simp only [div_pow, pow_add]; field_simp
attribute [local irreducible] dealOK ends De.C
variable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hκ : q ^ 2 ≤ (kap : ℝ) / 2 ^ 48 * (1 - q))
include hq0 hq1 hκ
theorem turn_ok (hS : b.s1 ≤ S) (hS' : b.u1 ≤ S) (hc : s + u ≤ b.cap) {m : Mat} {c : Ce} {P Q R : Dl × De} (h : turnOK m S b c P Q R = true)
    (hd : ∀ d ∈ [P.2, Q.2, R.2], dealOK TB MX b d.tn d.T d.tmn d.first (m.dl d.who) d = true) :
    Turn v true S q (rhoF 200 256 rho) s u (c.um / 2 ^ 208 / (S.choose s * S.choose u)) (P.1, P.2.lo, P.2.hi) (Q.1, Q.2.lo, Q.2.hi) (R.1, R.2.lo, R.2.hi) := by
  simp only [turnOK, fy_eq', Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨p0, p1, p2⟩, h0⟩, h1⟩, h2⟩, h⟩ := h
  have f {tn T tmn first} {X : Dl} {d} (h : fit m tn T tmn first X d = true) (g : d ∈ [P.2, Q.2, R.2]) : dealOK TB MX b tn T tmn first X d = true := by
    have := hd d g
    simp only [fit, decide_eq_true_eq] at h
    generalize m.dl d.who = Y at *
    cases X; cases Y; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; exact this
  replace h0 := f h0 (by simp); replace h1 := f h1 (by simp); replace h2 := f h2 (by simp)
  have l1 : (1 : ℝ) ≤ c.lam / 2 ^ 20 := by rw [one_le_div (by positivity)]; exact_mod_cast p2
  have l0 : 0 < c.lam := by omega
  obtain ⟨⟨ha, a1, a2⟩, d0⟩ := deal_ok (S := S) hTB hMX hs hu h0 (td := 1 * (c.p0 / 2 ^ 16)) (tm := 1) (by push_cast; ring) (by norm_num)
  obtain ⟨⟨-, b1, b2⟩, d1⟩ := deal_ok (S := S) hTB hMX hs hu h1 (td := 1 * (c.p0 / 2 ^ 16) * 1) (by push_cast; ring) rfl
  obtain ⟨⟨-, c1, c2⟩, d2⟩ := deal_ok (S := S) hTB hMX hs hu h2 (td := 1 * (c.p0 / 2 ^ 16) * 1 * (c.p1 / 2 ^ 16)) (by push_cast; ring) rfl
  rw [mem_Icc] at hs hu
  have q0 : (0 : ℝ) < c.p0 := by exact_mod_cast p0
  have C1 : (0 : ℝ) < S.choose s := by exact_mod_cast Nat.choose_pos (by omega)
  have C2 : (0 : ℝ) < S.choose u := by exact_mod_cast Nat.choose_pos (by omega)
  refine ⟨c.p0 / 2 ^ 16, c.p1 / 2 ^ 16, c.p2 / 2 ^ 16, _, _, _, _, paysH hq0 hq1 hκ (by push_cast; ring), hRH_nonneg _ _ _ _, ha, by positivity,
    by rw [div_le_one (by positivity)]; exact_mod_cast p1, d0, d1, d2, ?_⟩
  have e : ∀ x y z : ℕ, (c.p0 / 2 ^ 16 : ℝ)⁻¹ * (x / 2 ^ 20) * (y / 2 ^ 20) * (z / 2 ^ 20) / (c.lam / 2 ^ 20) ≤ V.val (upk (x * y * z) (c.p0 * c.lam * 2 ^ 24) ♮128) := fun x y z =>
    le_trans (le_of_eq (by push_cast; field_simp; ring)) (upk_ge _ _ (by positivity))
  have v1 := val_pos Q.2.C
  have v2 := val_pos R.2.C
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) ((mul_le (by positivity) (mul_le (by positivity) (mul_le (by positivity) (mul_le (by positivity) le_rfl (mul_le (by positivity) le_rfl
    (mul_le (by positivity) le_rfl (nrm_ge _ _)))) (ends_ge (by positivity) (e _ _ _) hS hs.1 hs.2)) (ends_ge (by positivity) (e _ _ _) hS' hu.1 hu.2))
    ((pow_le_pow_right₀ l1 hc).trans (pw_le (by positivity) (nrm_ge _ _) _))).trans (leN_sound h))
  refine (turn_alg C1.ne' C2.ne' (θ' := (c.p0 * c.p1 * c.p2 : ℕ) / 2 ^ ♮48) (by rw [show (♮48 : ℕ) = 48 from rfl]; push_cast; ring)).trans (tilt (by positivity))
theorem box_ok {m : Mat} {T : Tr} {ds} {cs : List Ce} (hc : s + u ≤ b.cap) (h : boxOK TB MX m b T ds cs = true) : Pt v true m.S q (rhoF 200 256 rho) m.P m.Q m.R s u (b.um / 2 ^ 208) := by
  simp only [boxOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2, h3⟩, ht⟩, h⟩, hd⟩ := h
  let g := fun i => cs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hs' := mem_Icc.1 hs
  have hu' := mem_Icc.1 hu
  refine ⟨cs.length, fun i => ((deAt ds (g i).i0).lo, (deAt ds (g i).i0).hi), fun i => ((deAt ds (g i).i1).lo, (deAt ds (g i).i1).hi), fun i => ((deAt ds (g i).i2).lo, (deAt ds (g i).i2).hi),
    fun i => (g i).um / 2 ^ 208 / (m.S.choose s * m.S.choose u), fun x hx y hy w hw => ?_, fun i hi => ?_, ?_⟩
  · refine tile_all (fun x y w => ¬ (x + y + w = 0 ∧ (s ∈ Icc 1 7 ∨ u ∈ Icc 1 7)) → ∃ i < cs.length, x ∈ Icc (deAt ds (g i).i0).lo (deAt ds (g i).i0).hi ∧ y ∈ Icc (deAt ds (g i).i1).lo (deAt ds (g i).i1).hi ∧
      w ∈ Icc (deAt ds (g i).i2).lo (deAt ds (g i).i2).hi) ?_ ?_ T _ _ _ _ _ _ ht x y w x.zero_le (hx.trans (min_le_min (Nat.mul_le_mul_left _ (by omega)) le_rfl)) y.zero_le
      (hy.trans (min_le_min (Nat.mul_le_mul_left _ (by omega)) le_rfl)) w.zero_le (hw.trans (min_le_min (Nat.mul_le_mul_left _ (by omega)) le_rfl))
    · intro _ _ _ _ _ _ h x y w _ _ _ _ _ _ hn
      simp only [decide_eq_true_eq, mem_Icc] at h hn; omega
    · intro _ _ _ _ _ _ _ h x y w _ _ _ _ _ _ _
      obtain ⟨c, hc, h⟩ := at_mem h
      obtain ⟨i, hi, e⟩ := getD_of_mem ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ hc
      refine ⟨i, hi, ?_⟩
      simp only [decide_eq_true_eq, mem_Icc, g, e] at h ⊢; omega
  · have h : cellOK m b ds (g i) = true := all_mem h _ (getD_mem _ hi)
    unfold cellOK at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨i0, i1, i2⟩, h⟩ := h
    have a {j} (hj : j < ds.length) := all_mem hd (deAt ds j) (getD_mem _ hj)
    split at h <;> have := turn_ok hTB hMX hs hu hq0 hq1 hκ h1 h2 hc h (by simp only [List.forall_mem_cons, a i0, a i1, a i2]; simp)
    exacts [.inl this, .inr (.inl this), .inr (.inr (.inl this)), .inr (.inr (.inr (.inl this))), .inr (.inr (.inr (.inr (.inl this)))), .inr (.inr (.inr (.inr (.inr this))))]
  · have C1 : (0 : ℝ) < m.S.choose s := by exact_mod_cast Nat.choose_pos (by omega)
    have C2 : (0 : ℝ) < m.S.choose u := by exact_mod_cast Nat.choose_pos (by omega)
    rw [← sum_div, ← sum_div, ← mul_assoc, mul_div_cancel₀ _ (by positivity), ← Nat.cast_sum, sum_getD cs _ (·.um)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)
omit hs hu in
/-- **The checker is sound.** -/
theorem ladder_of {m : Mat} {d e : ℕ} {T : Tr} {bs : List Bo} (h : rowOK m d e T bs = true) (hb : ∀ b ∈ bs, ∃ T ds cs, boxOK TB MX m b T ds cs = true) :
    m.Ladder v true q (rhoF 200 256 rho) d (1 / 2 ^ e) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  let g := fun i => bs.getD i ⟨0, 0, 0, 0, 0, 0⟩
  refine ⟨fun y => ∑ i ∈ range bs.length, if y ∈ Icc (g i).s0 (g i).s1 ×ˢ Icc (g i).u0 (g i).u1 then ((g i).um : ℝ) / 2 ^ 208 else 0, fun y hy => ?_, ?_⟩
  · simp only [Mat.pairs, mem_filter] at hy
    obtain ⟨b, hm, h1, h2, h3⟩ := tile_all (fun s u _ => s + u ≤ d → u ≤ s → ∃ b ∈ bs, s ∈ Icc b.s0 b.s1 ∧ u ∈ Icc b.u0 b.u1 ∧ s + u ≤ b.cap)
      (fun _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => by simp only [decide_eq_true_eq] at h; omega)
      (fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => let ⟨b, hm, h⟩ := at_mem h; ⟨b, hm, by simp only [decide_eq_true_eq, mem_Icc] at h ⊢; omega⟩)
      T _ _ _ _ _ _ h.2 y.1 y.2 0 hy.2.1 (by omega) y.2.zero_le (by cases e : m.two <;> simp [e] at hy ⊢ <;> omega) le_rfl le_rfl hy.2.2.1 hy.2.2.2.1
    obtain ⟨T, ds, cs, hc⟩ := hb b hm
    obtain ⟨n, a, a', c, V, p1, p2, p3⟩ := box_ok hTB hMX h1 h2 hq0 hq1 hκ h3 hc
    obtain ⟨i, hi, e⟩ := getD_of_mem ⟨0, 0, 0, 0, 0, 0⟩ hm
    refine ⟨n, a, a', c, V, p1, p2, p3.trans (le_trans (le_of_eq ?_) (single_le_sum (fun i _ => by split_ifs <;> positivity) (mem_range.2 hi)))⟩
    rw [show g i = b from e, if_pos (mem_product.2 ⟨h1, h2⟩)]
  · rw [sum_comm]
    refine (sum_le_sum (g := fun i => ((((g i).s1 + 1 - (g i).s0) * ((g i).u1 + 1 - (g i).u0) * (g i).um : ℕ) : ℝ) / 2 ^ 208) fun i _ => ?_).trans ?_
    · rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun y hy => (mem_filter.1 hy).2).trans (by simp))) (by positivity)
    · rw [← sum_div, ← Nat.cast_sum, sum_getD bs _ fun b => (b.s1 + 1 - b.s0) * (b.u1 + 1 - b.u0) * b.um, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast h.1
end
end KL.Dist
