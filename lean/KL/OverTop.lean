-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OverTop.lean: the premise on overflow for the matrix of MATRIX.md, from numbers alone. -/
import KL.OverDeal
import KL.Tail
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option synthInstance.maxSize 2000
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat
open scoped ENNReal
theorem chernoff {X : Type} [Fintype X] {m : ℕ} (Y : X → Fin m → ℤ) {θ V : Fin m → ℝ} {ε : ℝ} {L : ℕ} {lo hi : ℤ} (hθ : ∀ t, 0 ≤ θ t) (h1 : L ≤ hi + 1) (h2 : lo ≤ 1 - L)
    (h : ∀ t, (avg fun x => Real.exp (θ t * Y x t)) ≤ V t ∧ (avg fun x => Real.exp (-θ t * Y x t)) ≤ V t) (hε : ∀ t, 2 * V t * Real.exp (-(θ t * L)) ≤ ε) :
    share (fun x => ¬ ∀ t, lo ≤ Y x t ∧ Y x t ≤ hi) ≤ m * ε := by
  refine (share_mono (E' := fun x => ∃ t ∈ univ, ¬ (lo ≤ Y x t ∧ Y x t ≤ hi)) fun x hx => by simpa using hx).trans ((share_exists _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ ε fun t _ => le_trans ?_ (hε t)).trans_eq (by simp)
  have hθ := hθ t
  have h := h t
  generalize θ t = θ at *
  refine (avg_mono (g := fun x => (Real.exp (θ * Y x t) + Real.exp (-θ * Y x t)) * Real.exp (-(θ * L))) fun x => ?_).trans ?_
  · have a := Real.exp_pos (θ * Y x t + -(θ * L))
    have b := Real.exp_pos (-θ * Y x t + -(θ * L))
    rw [add_mul, ← Real.exp_add, ← Real.exp_add]
    by_cases g : lo ≤ Y x t ∧ Y x t ≤ hi
    · rw [if_neg (not_not.2 g)]; positivity
    · rw [if_pos g]
      rcases (show (L : ℤ) ≤ Y x t ∨ (L : ℤ) ≤ -Y x t by omega) with g | g
      · have : (L : ℝ) ≤ Y x t := by exact_mod_cast g
        have := Real.one_le_exp (x := θ * Y x t + -(θ * L)) (by nlinarith)
        linarith
      · have : (L : ℝ) ≤ -Y x t := by exact_mod_cast g
        have := Real.one_le_exp (x := -θ * Y x t + -(θ * L)) (by nlinarith)
        linarith
  · rw [← avg_mul_right, avg_add]
    exact mul_le_mul_of_nonneg_right (by linarith [h.1, h.2]) (Real.exp_pos _).le
section
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β] [Nonempty γ]
theorem pr1 (f : α → ℝ) : (avg fun z : α × β × γ => f z.1) = avg f := by rw [avg_prod]; exact avg_congr fun z => avg_const (f z)
theorem pr2 (f : β → ℝ) : (avg fun z : α × β × γ => f z.2.1) = avg f := by
  rw [avg_prod, ← avg_const (α := α) (avg f)]; refine avg_congr fun _ => ?_; rw [avg_prod]; exact avg_congr fun z => avg_const (f z)
theorem pr3 (f : γ → ℝ) : (avg fun z : α × β × γ => f z.2.2) = avg f := by
  rw [avg_prod, ← avg_const (α := α) (avg f)]; refine avg_congr fun _ => ?_; rw [avg_prod]; exact avg_const (avg f)
end
namespace Mat
variable (m : Mat)
/-- d of one side: the sums of dealings 0, 1, 2 in turn. -/
def d (z : m.T) : Fin m.sums → ℤ := Fin.addCases (fun t => m.off z.1 (finProdFinEquiv.symm t))
  (Fin.addCases (fun t => m.off z.2.1 (finProdFinEquiv.symm t)) fun t => m.off z.2.2 (finProdFinEquiv.symm t))
def Y (u : Fin m.S → Bool) (z : m.T) (t : Fin m.sums) : ℤ := m.d z t + ∑ x, (if u x then 1 else 0) * m.K z x t
/-- The numbers of a dealing. -/
def Over1 (P : Dl) (θ V : ℝ) : Prop := 0 < P.r ∧ ∃ ξ p : ℝ, 0 < ξ ∧ (∀ l, cubeP P.r (om ξ) (m.vl l) (wgt θ P.r) ≤ p) ∧
  (1 + ξ) ^ (P.B * P.c - P.M * (P.r + 2)) * p ^ P.M ≤ V * (ξ ^ P.c * (P.B * P.c).choose P.c)
variable {m} {θ V : ℝ}
theorem Over1.neg {P : Dl} (h : m.Over1 P θ V) : m.Over1 P (-θ) V := by
  have : wgt (-θ) P.r = wgt θ P.r := funext fun _ => by simp [wgt]
  rwa [Over1, this]
theorem Over1.mean {P : Dl} (h : m.Over1 P θ V) (hP : m.S = P.M * 2 ^ (P.r + 1)) (π : _ → _) (u o) :
    (avg fun z : Dr (Fin m.S) (Fin (2 ^ 16)) P => Real.exp (θ * m.sum1 u (P := P) ((π z.1.1, z.1.2), z.2) o)) ≤ V := by
  obtain ⟨hr, ξ, p, hξ, hp, hV⟩ := h
  have : Nonempty (Fin m.S ≃ Fin P.M × Lab (P.r + 1)) := ⟨slotE hP⟩
  rw [avg_prod, avg_prod, ← avg_const (α := Fin m.S ≃ Fin P.M × Lab (P.r + 1)) V]
  exact avg_mono fun e => m.deal_mean hr u θ hξ (π e) o (hp _) hV
theorem tries (hm : m.sane = true) (g : m.T → ℝ) (hg : ∀ z, 0 ≤ g z) : (avg fun ω => g (m.drawn ω)) ≤ 1005 / 1000 * avg fun z => g (m.fix z) := by
  have he := m.try_le hm Quad fun τ z => (quad_re τ z).1
  simp only [sane, decide_eq_true_eq] at hm
  obtain ⟨⟨h0, hn⟩, h1, h2, h3, h4, h5, -⟩ := hm
  have hb : (avg fun y => g (m.tryOf y)) ≤ _ := (((dom_parse m.hP h1 h2).prodMap ((dom_parse m.hQ h1 h3).prodMap (dom_parse m.hR h1 h4) (by norm_num)) (by norm_num)).mono
    (C' := 1004 / 1000) (by norm_num)) (fun z => g (m.fix z)) fun _ => hg _
  have p1 : 0 < m.P.M := Nat.pos_of_mul_pos_right (m.hP ▸ h0)
  have p2 : 0 < m.Q.M := Nat.pos_of_mul_pos_right (m.hQ ▸ h0)
  have p3 : 0 < m.R.M := Nat.pos_of_mul_pos_right (m.hR ▸ h0)
  have hq : share (Quad : m.T → Prop) ≤ 1 / (24 * 2 ^ 17) := by
    refine (quad_le ⟨slotE m.hP⟩ ⟨slotE m.hQ⟩ ⟨slotE m.hR⟩ p1 p2 p3).trans ?_
    have h6 : (m.S : ℝ) ^ 4 * 2 ^ 17 ≤ m.P.M ^ 3 * (m.Q.M ^ 3 * m.R.M ^ 3) := by exact_mod_cast h5
    have h7 := Nat.choose_le_pow_div (α := ℝ) 4 m.S
    rw [Fintype.card_fin, one_div_mul_one_div, one_div_mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num [Nat.factorial] at h7 h6 ⊢; linarith
  have nn : ∀ y, 0 ≤ (if Quad (m.tryOf y) then (1 : ℝ) else 0) := fun y => by split_ifs <;> norm_num
  refine (avg_mono (g := fun ω => g (m.tryOf (ω 0)) + ∑ i : Fin m.n, (if Quad (m.tryOf (ω 0)) then (1 : ℝ) else 0) * g (m.tryOf (ω i.succ))) fun ω => ?_).trans ?_
  · have s0 : 0 ≤ ∑ i : Fin m.n, (if Quad (m.tryOf (ω 0)) then (1 : ℝ) else 0) * g (m.tryOf (ω i.succ)) := sum_nonneg fun _ _ => mul_nonneg (nn _) (hg _)
    rw [drawn]
    by_cases hz : m.pick ω = 0
    · rw [hz]; linarith
    · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hz
      have hQ : Quad (m.tryOf (ω 0)) := by_contra fun hn => hz (by
        have h0 : (0 : Fin (m.n + 1)) ∈ univ.filter fun i => ¬ Quad (m.tryOf (ω i)) := mem_filter.2 ⟨mem_univ _, hn⟩
        rw [pick, dif_pos ⟨0, h0⟩]; exact le_antisymm (min'_le _ _ h0) (Fin.zero_le _))
      simp only [if_pos hQ, one_mul, ← hj]
      exact le_add_of_nonneg_of_le (hg _) (single_le_sum (f := fun i : Fin m.n => g (m.tryOf (ω i.succ))) (fun _ _ => hg _) (mem_univ j))
  · rw [avg_add, avg_sum, eval1 0 fun y => g (m.tryOf y), sum_congr rfl fun i _ => eval2 (Fin.succ_ne_zero i).symm (fun y => if Quad (m.tryOf y) then (1 : ℝ) else 0) fun y => g (m.tryOf y),
      sum_const, card_fin, nsmul_eq_mul, hn]
    have a0 : 0 ≤ avg fun y => g (m.tryOf y) := avg_nonneg fun _ => hg _
    have a1 : 0 ≤ avg fun z => g (m.fix z) := avg_nonneg fun _ => hg _
    have : share (fun y => Quad (m.tryOf y)) * (avg fun y => g (m.tryOf y)) ≤ 1 / 2 ^ 21 * avg fun y => g (m.tryOf y) :=
      mul_le_mul_of_nonneg_right (by norm_num at hq he ⊢; linarith) a0
    unfold share at this
    push_cast; linarith
/-- A check sum's θ and V are its dealing's. -/
def sel {α : Type} (m : Mat) (a b c : α) : Fin m.sums → α := Fin.addCases (fun _ => a) (Fin.addCases (fun _ => b) fun _ => c)
theorem side_mean (hm : m.sane = true) {a b c U V W : ℝ} (hP : m.Over1 m.P a U) (hQ : m.Over1 m.Q b V) (hR : m.Over1 m.R c W) (u t) :
    (avg fun ω => Real.exp (m.sel a b c t * m.Y u (m.drawn ω) t)) ≤ 1005 / 1000 * m.sel U V W t := by
  refine (tries hm (fun z => Real.exp (m.sel a b c t * m.Y u z t)) fun _ => (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  obtain ⟨z1, z2, z3⟩ : m.T := m.tryOf (Classical.arbitrary _)
  have := Nonempty.intro z1; have := Nonempty.intro z2; have := Nonempty.intro z3
  refine Fin.addCases (fun t => ?_) (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) t <;> simp only [sel, Y, d, K, Fin.addCases_left, Fin.addCases_right]
  · exact (pr1 fun z : Dr (Fin m.S) (Fin (2 ^ 16)) m.P => Real.exp (a * m.sum1 u (P := m.P) ((slotE m.hP, z.1.2), z.2) (finProdFinEquiv.symm t))).trans_le
      (hP.mean m.hP (fun _ => slotE m.hP) u _)
  · exact (pr2 fun z : Dr (Fin m.S) (Fin (2 ^ 16)) m.Q => Real.exp (b * m.sum1 u z (finProdFinEquiv.symm t))).trans_le (hQ.mean m.hQ id u _)
  · exact (pr3 fun z : Dr (Fin m.S) (Fin (2 ^ 16)) m.R => Real.exp (c * m.sum1 u z (finProdFinEquiv.symm t))).trans_le (hR.mean m.hR id u _)
theorem d_le (hA : 0 < m.A) (hP : 0 < m.P.r) (hQ : 0 < m.Q.r) (hR : 0 < m.R.r) (z : m.T) (t) : (m.d z t).natAbs ≤ max (m.wide m.P) (max (m.wide m.Q) (m.wide m.R)) := by
  have k : ∀ {P : Dl} (_ : 0 < P.r) (z : Dr (Fin m.S) (Fin (2 ^ 16)) P) o, (m.off z o).natAbs ≤ m.wide P := fun hr z o => by
    have := m.off_eq hr z o
    have := (Int.natAbs_sum_le univ fun x => m.part z x o).trans (m.part_le hA z o)
    omega
  refine Fin.addCases (fun t => ?_) (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) t <;> simp only [d, Fin.addCases_left, Fin.addCases_right] <;>
    refine (k ‹_› _ _).trans (by omega)
end Mat

variable {p : ℕ} [Big p]
theorem val_leaf {N m n B kind : ℕ} {gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p} {x : ℕ → ℕ} (K : Fin N → Fin m → ℤ) (hg : gen kind x = leafOf p K)
    (hn : n ≤ N) (h0 : 0 < n) (hB : ∀ t, ∑ i, (K i t).natAbs ≤ B) (j : Fin N) (t : Fin m) (hj : j < n) : (Made.matrix kind [n - 1, m - 1] B).val gen x [j, t] = K j t := by
  have ht := t.2
  have hs : sizes (gen kind x) (n - 1 + 1) [t] ≤ B := by
    refine le_trans ?_ (hB t)
    rw [sizes, Nat.sub_add_cancel h0, hg]
    refine (sum_le_sum_of_subset (range_mono hn)).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => (leafOf p K [i, t]).valMinAbs.natAbs)]
    exact sum_le_sum fun i _ => by simpa [leafOf] using natAbs_le (K i t)
  simp only [Made.val, clip, Made.shape, List.headD_cons, List.tail_cons]
  rw [if_pos (by simp; omega), if_pos hs, hg]
  simp [leafOf]
/-- Places past the row hold 0 bits. -/
def pad {n : ℕ} (N : ℕ) (u : Fin n → Bool) (j : Fin N) : Bool := if h : (j : ℕ) < n then u ⟨j, h⟩ else false
theorem tail_of {X : Type} [Fintype X] {bits N : ℕ} (a : Lay X bits) (c : TailCert) (K : X → Fin N → Fin c.m → ℤ) (d : X → Fin c.m → ℤ) {gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p}
    (hg : ∀ x, gen c.kind x = leafOf p (K (a.read x))) (hg' : ∀ x, gen c.kind' x = leafOf p fun _ : Fin 1 => d (a.read x)) (hc : bits ≤ 256 * c.count) (hn : c.n ≤ N) (h0 : 0 < c.n)
    (hm : 0 < c.m) (hB : ∀ z t, ∑ i, (K z i t).natAbs ≤ c.bound) (hB' : ∀ z t, (d z t).natAbs ≤ c.bound') (u : Fin c.n → Bool)
    (h : share (fun z => ¬ ∀ t, c.lo ≤ d z t + ∑ i, (if pad N u i then 1 else 0) * K z i t ∧ d z t + ∑ i, (if pad N u i then 1 else 0) * K z i t ≤ c.hi) ≤ (c.err : ℝ)) :
    Pr [c.count] (fun raw => c.leaves (c.K.val gen (raw 0)) (c.D.val gen (raw 0)) u) ≤ up c.err := by
  refine (Pr_mono fun raw hr hD => hr fun l hl => ?_).trans (a.law hc _ h)
  obtain ⟨t, rfl, ht⟩ : ∃ t, l = [t] ∧ t ≤ c.m - 1 := by
    cases hl with
    | cons h1 h2 => cases h2; exact ⟨_, rfl, h1⟩
  refine ⟨_, (hD ⟨t, by omega⟩).1, (hD ⟨t, by omega⟩).2, ?_⟩
  push_cast
  congr 1
  · exact val_leaf (n := 1) _ (hg' _) le_rfl one_pos (fun t => by simpa using hB' _ t) 0 ⟨t, by omega⟩ one_pos
  · refine Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _ (fun j hj => ?_) fun i => ?_
    · rw [pad, dif_neg fun g => hj ⟨⟨j, g⟩, rfl⟩]; simp
    · rw [← val_leaf _ (hg _) hn h0 (hB _) (Fin.castLE hn i) ⟨t, by omega⟩ i.2]
      simp [pad, TailCert.K]

/-- A check sum of this dealing leaves ±L with chance at most 2^-e. -/
def Mat.Over (m : Mat) (T : ℕ) (P : Dl) (L e : ℕ) : Prop := ∃ θ V : ℝ, 0 ≤ θ ∧ m.Over1 P θ V ∧ 2 * (1005 / 1000 * V) ^ T * Real.exp (-(θ * L)) ≤ 1 / 2 ^ e

/-- **The tails for MATRIX.md**, from a row's numbers. -/
theorem Mat.rare {m : Mat} {T L e : ℕ} {lo hi : ℤ} (hm : m.sane = true) (hP : m.Over T m.P L e) (hQ : m.Over T m.Q L e) (hR : m.Over T m.R L e) (h6 : L ≤ hi + 1) (h7 : lo ≤ 1 - L)
    (u : Fin T → Fin m.S → Bool) : share (fun ω : m.X T => ¬ ∀ t, lo ≤ ∑ s, m.Y (u s) (m.drawn (ω s)) t ∧ ∑ s, m.Y (u s) (m.drawn (ω s)) t ≤ hi) ≤ m.sums * (1 / 2 ^ e) := by
  obtain ⟨a1, V1, p1, o1, e1⟩ := hP; obtain ⟨a2, V2, p2, o2, e2⟩ := hQ; obtain ⟨a3, V3, p3, o3, e3⟩ := hR
  have hθ : ∀ t, 0 ≤ m.sel a1 a2 a3 t := fun t => by
    refine Fin.addCases (fun t => ?_) (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) t <;> simpa [Mat.sel]
  have hε : ∀ t, 2 * (1005 / 1000 * m.sel V1 V2 V3 t) ^ T * Real.exp (-(m.sel a1 a2 a3 t * L)) ≤ 1 / 2 ^ e := fun t => by
    refine Fin.addCases (fun t => ?_) (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) t <;> simp only [Mat.sel, Fin.addCases_left, Fin.addCases_right] <;> assumption
  have s2 : ∀ u t, (avg fun ω => Real.exp (-m.sel a1 a2 a3 t * m.Y u (m.drawn ω) t)) ≤ 1005 / 1000 * m.sel V1 V2 V3 t := fun u t => by
    refine le_trans (le_of_eq ?_) (Mat.side_mean hm o1.neg o2.neg o3.neg u t)
    refine Fin.addCases (fun t => ?_) (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) t <;> simp only [Mat.sel, Fin.addCases_left, Fin.addCases_right]
  have many : ∀ (θ V : ℝ) (t), (∀ u, (avg fun ω => Real.exp (θ * m.Y u (m.drawn ω) t)) ≤ V) →
      (avg fun ω : m.X T => Real.exp (θ * (∑ s, m.Y (u s) (m.drawn (ω s)) t : ℤ))) ≤ V ^ T := fun θ V t h => by
    simp only [Int.cast_sum, mul_sum, Real.exp_sum]
    exact (avg_pi _ fun s ω => Real.exp (θ * m.Y (u s) (m.drawn ω) t)).trans_le
      ((prod_le_prod (fun _ _ => avg_nonneg fun _ => (Real.exp_pos _).le) fun s _ => h _).trans_eq (by simp))
  exact chernoff _ hθ h6 h7 (fun t => ⟨many _ _ t (Mat.side_mean hm o1 o2 o3 · t), many _ _ t (s2 · t)⟩) hε
end KL.Dist
