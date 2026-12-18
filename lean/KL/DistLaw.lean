-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistLaw.lean: the law of the letters (u mod A) - (A div 2), and of their sums. -/
import KL.DistCk
import KL.DistPara
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat
open Cube2.Ck Cube2.Ck.V Counting.Cert.Dk
noncomputable section

def partials (P : Array ℕ) : Array ℕ := P.size.fold (fun i _ c => c.push (c.getD i 0 + P.getD i 0)) #[0]
/-- The law of a sum of letters, in units of 2^-46, from that of one letter less. -/
def lawStep (A : ℕ) (P : Array ℕ) : Array ℕ := let C := partials P; let w (n v : ℕ) := C.getD (min (v + 1) P.size) 0 - C.getD (min (v + 1 - n) P.size) 0
  .ofFn (n := P.size + A - 1) fun v => (65536 / A * w A v + w (65536 % A) v) / 65536 + 1
def squares (P : Array ℕ) : ℕ := P.size.fold (fun i _ s => s + P.getD i 0 * P.getD i 0) 0
def rhos (A : ℕ) : ℕ → Array ℕ → List ℕ
  | 0, _ => []
  | n + 1, P => let P := lawStep A P; squares P * 2 ^ 108 :: rhos A n P
/-- Bounds on the chance that two sums of h letters are equal, over 2^200. -/
def rhoOf (A : ℕ) : List ℕ := (65536 / A + 1) * 2 ^ 184 :: rhos A 128 #[2 ^ 46]
def kapOf (A : ℕ) : ℕ := (65536 / A + 1) * (65536 / A + 1) * 2 ^ 32 / (65535 - 65536 / A) + 1

theorem sum_mod {A : ℕ} (g : ℕ → ℕ) (q : ℕ) {t : ℕ} (ht : t ≤ A) : ∑ r ∈ range (q * A + t), g (r % A) = q * ∑ a ∈ range A, g a + ∑ a ∈ range t, g a := by
  have e : ∀ q t, t ≤ A → ∑ r ∈ range t, g ((q * A + r) % A) = ∑ a ∈ range t, g a := fun q t ht =>
    sum_congr rfl fun r hr => by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by have := mem_range.1 hr; omega)]
  rw [sum_range_add, e q t ht]
  congr 1
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, sum_range_add, ih, e q A le_rfl]; ring
theorem partials_eq (P : Array ℕ) {v} (hv : v ≤ P.size) : (partials P).getD v 0 = ∑ u ∈ range v, P.getD u 0 := by
  have (n : ℕ) : let c := n.fold (fun i _ c => c.push (c.getD i 0 + P.getD i 0)) #[0]; c.size = n + 1 ∧ ∀ v ≤ n, c.getD v 0 = ∑ u ∈ range v, P.getD u 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.fold_succ, Array.size_push, ih.1, true_and, Array.getD_eq_getD_getElem? (xs := Array.push ..), Array.getElem?_push]
      intro v hv
      split
      · subst v; rw [ih.2 n le_rfl, sum_range_succ]; rfl
      · rw [← Array.getD_eq_getD_getElem?, ih.2 v (by omega)]
  exact (this _).2 v hv
theorem window (P : Array ℕ) (v n : ℕ) : (partials P).getD (min (v + 1) P.size) 0 - (partials P).getD (min (v + 1 - n) P.size) 0 = ∑ a ∈ range n, if a ≤ v then P.getD (v - a) 0 else 0 := by
  have e (v) : (partials P).getD (min v P.size) 0 = ∑ u ∈ range v, P.getD u 0 := (partials_eq P (min_le_right ..)).trans
    (sum_subset (range_mono (min_le_left ..)) fun u a b => by simp only [mem_range] at a b; simp [show P.size ≤ u by omega])
  rw [e, e]
  refine Nat.sub_eq_of_eq_add ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ _ n]
    split
    · rw [show v + 1 - n = v - n + 1 by omega, sum_range_succ, Nat.add_sub_add_right]; ring
    · rw [show v + 1 - n = v + 1 - (n + 1) by omega]; rfl
def Under (A h : ℕ) (P : Array ℕ) : Prop := ∀ v, share (fun l : Fin h → Fin (2 ^ 16) => ∑ i, (l i : ℕ) % A = v) * 2 ^ 46 ≤ P.getD v 0
theorem Under.step {A h P} (hA : 0 < A) (H : Under A h P) : Under A (h + 1) (lawStep A P) := fun v => by
  have : share (fun l : Fin (h + 1) → Fin (2 ^ 16) => ∑ i, (l i : ℕ) % A = v) * 2 ^ 46 ≤ (∑ u ∈ range 65536, if u % A ≤ v then P.getD (v - u % A) 0 else 0 : ℕ) / (65536 : ℕ) := by
    rw [← share_equiv (Fin.consEquiv _), share, avg_prod, avg_mul_right, sum_range, Nat.cast_sum]
    refine (avg_mono fun u => ?_).trans_eq (by rw [avg, Fintype.card_fin]; rfl)
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    split
    · exact le_trans (le_of_eq (congrArg (· * _) (avg_congr fun l => @if_congr _ _ _ (_) (_) _ _ _ _ (by omega) rfl rfl))) (H _)
    · rw [avg_congr fun l => if_neg (by omega), avg_zero]; simp
  refine this.trans ?_
  rw [show range 65536 = range (65536 / A * A + 65536 % A) by rw [Nat.div_add_mod'], sum_mod (fun a => if a ≤ v then P.getD (v - a) 0 else 0) _ (Nat.mod_lt _ hA).le]
  simp only [lawStep, Array.getD_eq_getD_getElem? (xs := Array.ofFn _), Array.getElem?_ofFn, window]
  split
  · exact div_succ_ge _ (by norm_num)
  · have z (n) (hn : n ≤ A) : (∑ a ∈ range n, if a ≤ v then P.getD (v - a) 0 else 0) = 0 := sum_eq_zero fun a ha => by have := mem_range.1 ha; simp [show P.size ≤ v - a by omega]
    simp [z _ le_rfl, z _ (Nat.mod_lt _ hA).le, -Array.getD_eq_getD_getElem?]
theorem Under.rho (m : Mat) {h P} (H : Under m.A h P) : rhoE m.letter h ≤ (squares P * 2 ^ 108 : ℕ) / 2 ^ 200 := by
  have e : squares P = ∑ v ∈ range P.size, P.getD v 0 * P.getD v 0 := by
    unfold squares; generalize P.size = n; induction n with | zero => rfl | succ n ih => rw [Nat.fold_succ, ih, sum_range_succ]
  rw [rhoE, share, avg_prod]
  refine (avg_mono (g := fun l => ∑ v ∈ range P.size, (if ∑ i, (l i : ℕ) % m.A = v then 1 else 0) * (P.getD v 0 / 2 ^ 46 : ℝ)) fun l => ?_).trans ?_
  · refine le_trans (le_of_eq (avg_congr fun l' => @if_congr _ _ _ (_) (_) _ _ _ _ ?_ rfl rfl)) (((le_div_iff₀ (by positivity)).2 (H (∑ i, (l i : ℕ) % m.A))).trans ?_)
    · simp only [Mat.letter, sum_sub_distrib, sub_left_inj, ← Nat.cast_sum, Nat.cast_inj, eq_comm]
    · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]
      split; rfl; simp [*]
  · rw [avg_sum, e, Nat.cast_mul, Nat.cast_sum, sum_mul, sum_div]
    refine sum_le_sum fun v _ => ?_
    rw [← avg_mul_right]
    refine (mul_le_mul_of_nonneg_right (le_trans (le_of_eq (avg_congr fun _ => @if_congr _ _ _ (_) (_) _ _ _ _ .rfl rfl rfl)) ((le_div_iff₀ (by positivity)).2 (H v))) (by positivity)).trans_eq ?_
    push_cast; ring
theorem rhos_ge (m : Mat) (hA : 0 < m.A) : ∀ n h P, Under m.A h P → ∀ i < n, rhoE m.letter (h + 1 + i) ≤ ((rhos m.A n P).getD i 0 : ℕ) / 2 ^ 200
  | _ + 1, _, _, H, 0, _ => (H.step hA).rho
  | n + 1, h, _, H, i + 1, g => by rw [add_comm i, ← add_assoc, add_comm 1 i]; exact rhos_ge m hA n _ _ (H.step hA) i (by omega)

theorem law_ok {F : Type} [Field F] [Fintype F] (hF : BigP F) (m : Mat) (a1 : 2 ≤ m.A) (a2 : m.A ≤ 256) :
    ∃ q : ℝ, q ≤ 1 ∧ q ^ 2 ≤ (kapOf m.A : ℝ) / 2 ^ 48 * (1 - q) ∧ m.Law F q (rhoF 200 256 (rhoOf m.A)) := by
  have a3 : (65536 / m.A + 1) * 2 ^ 184 ≤ (rhoOf m.A).getD 0 0 := le_rfl
  have a4 : (65536 / m.A + 1) * (65536 / m.A + 1) * 2 ^ 32 ≤ kapOf m.A * (65535 - 65536 / m.A) :=
    (Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt ((Nat.div_le_div_left a1 (by norm_num)).trans_lt (by norm_num)))).le.trans_eq (mul_comm ..)
  have key : ∀ i < 128, rhoE m.letter (0 + 1 + i) ≤ ((rhoOf m.A).getD (i + 1) 0 : ℕ) / 2 ^ 200 := by
    simp only [rhoOf, List.getD_cons_succ]
    refine rhos_ge m (by omega) _ _ _ fun v => ?_
    rcases v with _ | v
    · simp [share, avg_const]; norm_num
    · simp [share, avg_zero]
  generalize kapOf m.A = kap, rhoOf m.A = rho at *
  have hw : ∀ l, |m.letter l| ≤ (128 : ℕ) := fun l => by have := Nat.mod_lt l (show 0 < m.A by omega); unfold Mat.letter; rw [abs_le]; omega
  have hQ : 65536 / m.A ≤ 65535 := (Nat.div_le_div_left a1 (by norm_num)).trans (by norm_num)
  have hc : ∀ a : F, #{l | (m.letter l : F) = a} ≤ 65536 / m.A + 1 := fun a => by
    rcases eq_empty_or_nonempty ({l | (m.letter l : F) = a} : Finset _) with e | ⟨l0, h0⟩
    · rw [e]; exact Nat.zero_le _
    refine le_trans (card_le_card_of_injOn Fin.val (fun l hl => mem_filter.2 ⟨mem_range.2 l.2, ?_⟩) fun _ _ _ _ e => Fin.ext e) (fiber_le 65536 m.A (l0 % m.A))
    have := (cast_eq_iff (F := F) (h := 1) hw (fun n h0 hn => hF n h0 (by omega)) (fun _ => l, fun _ => l0)).1 (by
      simpa using (mem_filter.1 hl).2.trans (mem_filter.1 h0).2.symm)
    simp only [Mat.letter, Fin.sum_univ_one] at this; omega
  generalize 65536 / m.A = Q at *
  have hQ' : (Q : ℝ) ≤ 65535 := by exact_mod_cast hQ
  have hφ : ∀ a : F, (#{l | (m.letter l : F) = a} : ℝ) ≤ (Q + 1) / 65536 * Fintype.card (Fin (2 ^ 16)) := fun a => by
    rw [Fintype.card_fin]; have := (Nat.cast_le (α := ℝ)).2 (hc a); push_cast at this ⊢; linarith
  refine ⟨(Q + 1) / 65536, by linarith, ?_, by positivity, hφ, fun j hj z hz a => ?_⟩
  · have := (Nat.cast_le (α := ℝ)).2 a4
    rw [Nat.cast_mul kap, Nat.cast_sub hQ] at this
    push_cast at this; nlinarith
  rcases hj.eq_or_lt with rfl | hj
  · rw [← share_equiv (Equiv.funUnique (Fin 1) _).symm, share_iff (E' := fun l => (m.letter l : F) = a / z 0) fun l => by simp [eq_div_iff (hz 0)], share_eq,
      div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (by congr!)) ((hφ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    have := (Nat.cast_le (α := ℝ)).2 a3
    rw [rhoF, le_div_iff₀ (by positivity)]
    push_cast at this; norm_num at this ⊢; linarith
  · have g3 := key (min j 256 / 2 - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at g3
    exact (share_le_rho hw (fun n h0 hn => hF n h0 (by omega)) (by omega) (by omega) z hz a).trans g3

end
end KL.Dist
