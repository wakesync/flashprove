-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistBits.lean: a label's strings as bits laid end to end, and from a share of draws to the premise on distance. -/
import KL.Law
import KL.Kernel
import Theory.Cube2.Geo
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

/-- N bits read as an X. -/
abbrev Lay (X : Type) (N : ℕ) := (Fin N → Bool) ≃ X
noncomputable def Lay.word (w : ℕ) : Lay (Fin (2 ^ w)) w := Law.digits w
/-- First an X, then a Y. -/
def Lay.pair {X Y : Type} {N N' : ℕ} (a : Lay X N) (b : Lay Y N') : Lay (X × Y) (N + N') :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans (a.prodCongr b))
/-- n of them in turn. -/
def Lay.many {X : Type} {N : ℕ} (n : ℕ) (a : Lay X N) : Lay (Fin n → X) (n * N) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) a))
/-- What the strings x say. -/
def Lay.read {X : Type} {N : ℕ} (a : Lay X N) (x : ℕ → ℕ) : X := a fun i => (x (i / 256)).testBit (i % 256)

theorem Lay.law {X : Type} [Fintype X] {N count : ℕ} (a : Lay X N) (hN : N ≤ 256 * count) (E : X → Prop) {q : ℚ≥0} (h : share E ≤ (q : ℝ)) :
    Pr [count] (fun raw => E (a.read (raw 0))) ≤ up q := by
  refine (law_bits (counts := [count]) (fun i : Fin N => (0, (i : ℕ))) (fun i j e => Fin.ext (congrArg Prod.snd e))
    (fun i => lt_of_lt_of_le i.2 hN) (fun b => E (a b))).trans_le (up_mono ?_)
  have e : share (fun b => E (a b)) = share E := avg_equiv a fun x => if E x then (1 : ℝ) else 0
  rw [← e, share_eq, Fintype.card_fun, Fintype.card_bool] at h
  rw [← NNRat.cast_le (K := ℝ)]
  push_cast at h ⊢
  refine le_trans (le_of_eq ?_) h
  congr!

variable {p : ℕ} [Big p]
theorem bigP : BigP (ZMod p) := fun n h0 hn e => by
  have := Big.low (p := p)
  have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n p).1 e)
  omega
/-- A matrix of integers as a leaf. -/
def leafOf (p : ℕ) {N m : ℕ} (K : Fin N → Fin m → ℤ) (l : List ℕ) : ZMod p :=
  if h : l.headD 0 < N ∧ l.getD 1 0 < m then K ⟨_, h.1⟩ ⟨_, h.2⟩ else 0

theorem natAbs_le (z : ℤ) : ((z : ZMod p).valMinAbs).natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two p _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)

/-- The first v of every 16 columns. -/
abbrev Low (n v : ℕ) := {t : Fin n // t.1 % 16 < v}
/-- The first n places of a matrix whose columns keep the bound have its distance. -/
theorem partF_of {N m n v d B kind : ℕ} {gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p} {x : ℕ → ℕ} (K : Fin N → Fin m → ℤ) (hg : gen kind x = leafOf p K)
    (hn : n ≤ N) (h0 : 0 < n) (hB : ∀ t, ∑ i, (K i t).natAbs ≤ B) (hD : Dist (fun i (t : Low m v) => (K i t : ZMod p)) (d + 1)) :
    partF ((Made.matrix kind [n - 1, m - 1] B).val gen x) n m v d := by
  intro z S hS hz hoff i hi
  have hK : ∀ (j : Fin N) (t : Fin m), j < n → (Made.matrix kind [n - 1, m - 1] B).val gen x [j, t] = K j t := fun j t hj => by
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
  by_contra hzi
  have := hD (fun j => if (j : ℕ) < n then z j else 0) (fun e => hzi (by simpa [hi] using congrFun e ⟨i, by omega⟩)) (funext fun ⟨t, low⟩ => by
    have e : ∀ j : Fin N, (K j t : ZMod p) • (if (j : ℕ) < n then z j else 0) =
        (fun j : ℕ => if j < n then z j * (Made.matrix kind [n - 1, m - 1] B).val gen x [j, t] else 0) j := fun j => by
      by_cases hj : (j : ℕ) < n
      · simp only [if_pos hj, hK j t hj, smul_eq_mul, mul_comm]
      · simp [hj]
    refine (sum_congr rfl fun j _ => e j).trans ((Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < n then z j * (Made.matrix kind [n - 1, m - 1] B).val gen x [j, t] else 0) N).trans ?_)
    rw [← sum_filter, Pi.zero_apply, ← hz t t.2 low]
    exact sum_congr (by ext j; simp; omega) fun _ _ => rfl)
  refine absurd (this.trans (card_le_card_of_injOn (t := S) (fun j => (j : ℕ)) (fun j hj => ?_) fun _ _ _ _ e => Fin.ext e)) (by omega)
  by_contra hS'
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
  split_ifs at hj with h
  · exact hj (hoff j h hS')
  · exact hj rfl

/-- **From draws to the premise.** -/
theorem cert_of {X : Type} [Fintype X] {bits N : ℕ} (a : Lay X bits) (c : Cert) (K : X → Fin N → Fin c.m → ℤ) {gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p}
    (hg : ∀ x, gen c.kind x = leafOf p (K (a.read x))) (hc : bits ≤ 256 * c.count) (hn : c.n ≤ N) (h0 : 0 < c.n)
    (hB : ∀ z t, ∑ i, (K z i t).natAbs ≤ c.bound) (h : share (fun z => ¬ Dist (fun i (t : Low c.m c.hashed) => (K z i t : ZMod p)) (c.d + 1)) ≤ (c.err : ℝ)) :
    Pr [c.count] (fun raw => ¬ partF ((Made.matrix c.kind [c.n - 1, c.m - 1] c.bound).val gen (raw 0)) c.n c.m c.hashed c.d) ≤ up c.err :=
  (Pr_mono fun _ hr hD => hr (partF_of _ (hg _) hn h0 (hB _) hD)).trans (a.law hc _ h)
end KL.Dist
